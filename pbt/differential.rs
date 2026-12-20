// Differential testing of `IntervalSet` against the proved Lean model in
// `model/` (the approach of AWS Cedar: prove a model, test the code
// against it). Not a module of its own: included after `properties.rs`,
// whose runner it reuses, by `tests/differential.rs` against the fixed
// crate, where the two must always agree, and by
// `demo/examples/differential.rs` against the buggy one. The including file
// names the crate under test `sut`, and defines `MODEL` (the path of the
// compiled model), `REMOVE` (whether the crate has `remove_range`) and
// `sut_remove_range`.
//
// Two ways to compare, each with the plain and the informed generator:
// - `ranges`: the ranges after every insert and remove, and every
//   `contains`. The model proves that each set has one valid list of
//   ranges (`Model.Valid.ext`), so any difference is a bug: wrong values,
//   or ranges that break an invariant.
// - `contains`: only the answers of `contains`, as a differential test of
//   the observable behaviour alone.

use std::io::{BufRead, BufReader, Write as _};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

#[derive(Clone, Copy, Debug)]
enum Op {
    Insert(u32, u32),
    Remove(u32, u32),
    Contains(u32),
}

/// The compiled Lean model, one process for all cases of a thread: a case
/// is one line in, one line out (see `model/Main.lean`).
struct Model {
    _child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Model {
    fn spawn() -> Model {
        let path = std::env::var("INTERVALSET_MODEL").unwrap_or_else(|_| MODEL.to_string());
        let mut child = Command::new(&path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot run the Lean model {path}: {e}; build it with `make model`"));
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Model { _child: child, stdin, stdout }
    }

    fn run(&mut self, ops: &[Op]) -> Vec<String> {
        let line: Vec<String> = ops.iter().map(|op| match *op {
            Op::Insert(a, b) => format!("i {a} {b}"),
            Op::Remove(a, b) => format!("r {a} {b}"),
            Op::Contains(x) => format!("c {x}"),
        }).collect();
        writeln!(self.stdin, "{}", line.join(";")).unwrap();
        self.stdin.flush().unwrap();
        let mut out = String::new();
        self.stdout.read_line(&mut out).unwrap();
        // An empty case gives an empty line: no results.
        if ops.is_empty() { return vec![]; }
        out.trim_end_matches('\n').split(';').map(str::to_string).collect()
    }
}

thread_local! {
    static THE_MODEL: RefCell<Option<Model>> = const { RefCell::new(None) };
}

fn model_run(ops: &[Op]) -> Vec<String> {
    THE_MODEL.with(|m| m.borrow_mut().get_or_insert_with(Model::spawn).run(ops))
}

/// The Rust code's results, in the model's format.
fn sut_run(ops: &[Op]) -> Vec<String> {
    let mut s = sut::interval_set::IntervalSet::<u32>::new();
    let show = |s: &sut::interval_set::IntervalSet<u32>| {
        s.ranges().iter().map(|r| format!("{}-{}", r.lo, r.hi)).collect::<Vec<_>>().join(" ")
    };
    ops.iter().map(|op| match *op {
        Op::Insert(a, b) => { s.insert_range(a, b); show(&s) }
        Op::Remove(a, b) => { sut_remove_range(&mut s, a, b); show(&s) }
        Op::Contains(x) => s.contains(x).to_string(),
    }).collect()
}

fn agree(ops: Vec<Op>, ranges: bool) -> Outcome {
    let want = model_run(&ops);
    let got = sut_run(&ops);
    for (i, op) in ops.iter().enumerate() {
        if ranges || matches!(op, Op::Contains(_)) {
            prop_assert_eq!(&got[i], &want[i], "after {:?}", op);
        }
    }
    Ok(())
}

fn agree_ranges(ops: Vec<Op>) -> Outcome { agree(ops, true) }
fn agree_contains(ops: Vec<Op>) -> Outcome { agree(ops, false) }

fn ops(values: impl Strategy<Value = u32> + Clone + 'static) -> impl Strategy<Value = Vec<Op>> + Clone {
    let v = values;
    let insert = (v.clone(), v.clone()).prop_map(|(a, b)| Op::Insert(a, b));
    let remove = (v.clone(), v.clone()).prop_map(|(a, b)| if REMOVE { Op::Remove(a, b) } else { Op::Insert(a, b) });
    let contains = v.prop_map(Op::Contains);
    prop::collection::vec(prop_oneof![2 => insert, 1 => remove, 2 => contains], 0..12)
}

/// The differential checks: each comparison, with each generator. The same
/// generators as `interval_set_prop`'s: uniform over `u32`, or values below
/// 32, so that ranges touch.
pub fn differential_checks() -> Vec<Check> {
    vec![
        check("IntervalSet vs model, ranges", "plain", ops(any::<u32>()), agree_ranges),
        check("IntervalSet vs model, ranges", "informed", ops(0..32u32), agree_ranges),
        check("IntervalSet vs model, contains", "plain", ops(any::<u32>()), agree_contains),
        check("IntervalSet vs model, contains", "informed", ops(0..32u32), agree_contains),
    ]
}
