// Command pbt runs the properties of go/pbt against the planted bugs of
// go/demo, the Go counterpart of demo/examples/pbt.rs: for each property and
// generator, how many of `runs` independent runs of up to `cases` cases find
// a failure, the median number of cases to the first one, and the kinds of
// failure seen. Two drivers:
//
//   - rapid, with a fresh seed per run; each run is a child process, since
//     a call that loops forever is left spinning in its goroutine;
//
//   - Go's coverage-guided fuzzer (fuzz_test.go), with an empty cache per
//     run; it has no seed, so the runs differ by chance.
//
//     go run ./demo/pbt        (from go/; or make go-pbt-demo)
package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/nikicat/formal-verification-eval/go/demo"
	buggy "github.com/nikicat/formal-verification-eval/go/demo/intervalset"
	"github.com/nikicat/formal-verification-eval/go/intervalset"
	"github.com/nikicat/formal-verification-eval/go/pbt"
	"pgregory.net/rapid"
)

const (
	runs  = 20
	cases = 10_000
)

var sut = pbt.SUT{
	Isqrt:       demo.Isqrt,
	LowerBound:  demo.LowerBound,
	InsertRange: buggy.InsertRange,
	Contains:    intervalset.Contains,
}

func check(name string) pbt.Check {
	i := slices.IndexFunc(pbt.Checks(), func(c pbt.Check) bool { return c.String() == name })
	if i < 0 {
		panic("no check " + name)
	}
	return pbt.Checks()[i]
}

// result is what one run reports to main.
type result struct {
	FirstFailure int
	Kinds        []string
	Shrunk       string
}

func main() {
	testing.Init() // rapid reads testing's flags, such as -test.short
	child := flag.String("check", "", "run one rapid check (a child process)")
	seed := flag.Uint64("seed", 0, "its seed")
	flag.Parse()
	if *child != "" {
		runRapid(*child, *seed)
		return
	}
	fuzzBin, err := buildFuzz()
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	fmt.Println("| Function | Generator | Driver | Runs that fail | Median cases to failure | Shrunk counterexample | Kinds of failure seen | Time |")
	fmt.Println("|---|---|---|---|---|---|---|---|")
	for _, c := range pbt.Checks() {
		for _, driver := range []string{"rapid", "fuzz"} {
			start := time.Now()
			var rs []result
			for i := range runs {
				var r result
				if driver == "rapid" {
					r, err = rapidChild(c.String(), uint64(i+1)*0x9E3779B97F4A7C15)
				} else {
					r, err = fuzzRun(fuzzBin, c, i)
				}
				if err != nil {
					fmt.Fprintln(os.Stderr, c, driver, err)
					os.Exit(1)
				}
				rs = append(rs, r)
			}
			printRow(c, driver, rs, time.Since(start))
		}
	}
}

func printRow(c pbt.Check, driver string, rs []result, dt time.Duration) {
	var firsts []int
	kinds := map[string]bool{}
	shrunk := "–"
	for _, r := range rs {
		if r.FirstFailure > 0 {
			firsts = append(firsts, r.FirstFailure)
		}
		for _, k := range r.Kinds {
			kinds[k] = true
		}
		// Prefer a shrunk counterexample to a loop, which is not shrunk.
		if r.Shrunk != "" && (shrunk == "–" || strings.HasSuffix(shrunk, notShrunk) && !strings.HasSuffix(r.Shrunk, notShrunk)) {
			shrunk = r.Shrunk
		}
	}
	slices.Sort(firsts)
	median := "–"
	if len(firsts) > 0 {
		median = strconv.Itoa(firsts[len(firsts)/2])
	}
	var ks []string
	for _, k := range slices.Sorted(maps.Keys(kinds)) {
		ks = append(ks, "`"+k+"`")
	}
	fmt.Printf("| %s | %s | %s | %d/%d | %s | `%s` | %s | %.1fs |\n", c.Function, c.Generator, driver,
		len(firsts), len(rs), median, strings.ReplaceAll(shrunk, "|", `\|`), strings.Join(ks, ", "), dt.Seconds())
}

// ---- rapid ----

func rapidChild(name string, seed uint64) (result, error) {
	out, err := exec.Command(os.Args[0], "-check", name, "-seed", strconv.FormatUint(seed, 10)).Output()
	if err != nil {
		return result{}, err
	}
	var r result
	return r, json.Unmarshal(out, &r)
}

// runRapid runs one check, prints its result as JSON and exits, taking any
// call still spinning with it.
func runRapid(name string, seed uint64) {
	for k, v := range map[string]string{
		"rapid.checks": strconv.Itoa(cases), "rapid.seed": strconv.FormatUint(seed, 10),
		"rapid.nofailfile": "true", "rapid.shrinktime": "10s",
	} {
		if err := flag.Set(k, v); err != nil {
			panic(err)
		}
	}
	var run pbt.Run
	report := func(shrunk string) {
		json.NewEncoder(os.Stdout).Encode(result{run.FirstFailure, slices.Sorted(maps.Keys(run.Kinds)), shrunk})
		os.Exit(0)
	}
	run.OnLoop = func(err error) { report(err.Error() + notShrunk) }
	tb := &recorder{}
	rapid.Check(tb, check(name).Prop(sut, &run))
	if tb.failed {
		report(strings.Join(tb.draws, ", "))
	}
	report("")
}

var hex = regexp.MustCompile(`0x[0-9a-f]+`)

const notShrunk = " (not shrunk)"

// recorder is the rapid.TB that runRapid hands rapid: it keeps the drawn
// values that rapid logs when it replays the shrunk counterexample.
type recorder struct {
	failed bool
	draws  []string
}

func (r *recorder) Helper()      {}
func (r *recorder) Name() string { return "pbt" }
func (r *recorder) Logf(f string, a ...any) {
	if s := fmt.Sprintf(f, a...); strings.HasPrefix(s, "[rapid] draw ") {
		s = hex.ReplaceAllStringFunc(strings.TrimPrefix(s, "[rapid] draw "), func(h string) string {
			n, _ := strconv.ParseUint(h[2:], 16, 64)
			return strconv.FormatUint(n, 10)
		})
		r.draws = append(r.draws, strings.ReplaceAll(s, "[2]uint32", ""))
	}
}
func (r *recorder) Log(a ...any)          { r.Logf("%s", fmt.Sprint(a...)) }
func (r *recorder) Skipf(string, ...any)  {}
func (r *recorder) Skip(...any)           {}
func (r *recorder) SkipNow()              {}
func (r *recorder) Errorf(string, ...any) { r.failed = true }
func (r *recorder) Error(...any)          { r.failed = true }
func (r *recorder) Fatalf(string, ...any) { r.failed = true }
func (r *recorder) Fatal(...any)          { r.failed = true }
func (r *recorder) FailNow()              { r.failed = true }
func (r *recorder) Fail()                 { r.failed = true }
func (r *recorder) Failed() bool          { return r.failed }

// ---- the fuzzer ----

// work holds the fuzz test binary and each run's directory: the fuzzer
// writes its failing input under the working directory.
var work = filepath.Join("..", "target", "go-pbt")

func buildFuzz() (string, error) {
	if err := os.RemoveAll(work); err != nil {
		return "", err
	}
	bin, err := filepath.Abs(filepath.Join(work, "pbt.test"))
	if err != nil {
		return "", err
	}
	// -fuzz instruments the code for coverage; without it the fuzzer
	// mutates blindly.
	cmd := exec.Command("go", "test", "-c", "-fuzz=.", "-o", bin, "./demo/pbt")
	cmd.Stderr = os.Stderr
	return bin, cmd.Run()
}

// fuzzTarget is the fuzz_test.go function for c.
func fuzzTarget(c pbt.Check) string {
	return "Fuzz" + c.Function + strings.ToUpper(c.Generator[:1]) + c.Generator[1:]
}

// The fuzz worker reports into the file named by this variable: the case
// of the first failure, then each new kind of failure.
const outVar = "PBT_OUT"

func fuzzRun(bin string, c pbt.Check, i int) (result, error) {
	dir, err := filepath.Abs(filepath.Join(work, fmt.Sprintf("%s-%d", fuzzTarget(c), i)))
	if err != nil {
		return result{}, err
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return result{}, err
	}
	out := filepath.Join(dir, "out")
	cmd := exec.Command(bin, "-test.run=^$", "-test.fuzz=^"+fuzzTarget(c)+"$",
		"-test.fuzztime="+strconv.Itoa(cases)+"x", "-test.fuzzminimizetime=5s",
		"-test.parallel=1", "-test.fuzzcachedir="+filepath.Join(dir, "cache"))
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), outVar+"="+out)
	cmd.Run() // fails when the fuzzer finds a failure: read the report instead
	var r result
	f, err := os.Open(out)
	if os.IsNotExist(err) {
		return r, nil
	} else if err != nil {
		return r, err
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		kind, arg, _ := strings.Cut(sc.Text(), " ")
		switch kind {
		case "first": // the fuzzing worker's; a minimizing one may add its own
			if r.FirstFailure == 0 {
				r.FirstFailure, _ = strconv.Atoi(arg)
			}
		case "kind":
			r.Kinds = append(r.Kinds, arg)
		}
	}
	return r, sc.Err()
}

// fuzzProp is the property a fuzz target runs, reporting to outVar.
func fuzzProp(name string) func(*rapid.T) {
	var run pbt.Run
	prop := check(name).Prop(sut, &run)
	reported := map[string]bool{}
	report := func() {
		path := os.Getenv(outVar)
		if path == "" || run.FirstFailure == 0 {
			return
		}
		f, err := os.OpenFile(path, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
		if err != nil {
			panic(err)
		}
		defer f.Close()
		if len(reported) == 0 {
			fmt.Fprintf(f, "first %d\n", run.FirstFailure)
		}
		for k := range run.Kinds {
			if !reported[k] {
				reported[k] = true
				fmt.Fprintf(f, "kind %s\n", k)
			}
		}
	}
	// The fuzzer then reports the worker's exit as the failure.
	run.OnLoop = func(error) { report(); os.Exit(1) }
	return func(t *rapid.T) {
		defer report()
		prop(t)
	}
}
