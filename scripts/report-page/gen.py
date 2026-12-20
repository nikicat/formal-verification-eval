#!/usr/bin/env python3
"""Builds the one-page summary of REPORT.md: target/report-page/index.html.

    scripts/report-page/gen.py        # or: make report-page

The tables (the verdict, bug classes, drift, applicability) and the
recommendations are read from REPORT.md, so the page cannot drift from it:
edit REPORT.md, not this file. A cell's rating is its leading mark: ✅
strong, 🟡 with a cost, ❌ weak, n/a cannot apply. The prose around them
is in template.html, and the bar charts' numbers are below (from
REPORT.md, "Maintenance: what a change costs"); keep those two in step by
hand.
"""
import html
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
E = html.escape


def md(t):
    """The inline Markdown REPORT.md uses: code, bold, italics, links."""
    t = E(t)
    t = re.sub(r"`([^`]+)`", r"<code>\1</code>", t)
    t = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", t)
    t = re.sub(r"(?<![*\w])\*([^*]+)\*(?!\*)", r"<i>\1</i>", t)
    t = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", r'<a href="\2">\1</a>', t)
    return t


def sections(text):
    """REPORT.md's `## ` sections, by heading."""
    out, name = {}, None
    for line in text.split("\n"):
        if line.startswith("## "):
            name = line[3:].strip()
            out[name] = []
        elif name:
            out[name].append(line)
    return out


def table(lines):
    """The first Markdown table in `lines`: header and rows of cells."""
    rows = [l for l in lines if l.startswith("|")]
    split = lambda l: [c.strip() for c in l.strip().strip("|").split(" | ")]
    head, body = split(rows[0]), [split(l) for l in rows[2:]]
    assert all(len(r) == len(head) for r in body), head
    return head, body


def section(secs, prefix):
    hit = [v for k, v in secs.items() if k.startswith(prefix)]
    assert len(hit) == 1, prefix
    return hit[0]


# A cell's leading mark: its class, the label shown, and the text after it.
MARKS = [("✅", "s"), ("🟡", "c"), ("❌", "w"), ("n/a", "x")]


def rated(cell, labels):
    for mark, cls in MARKS:
        if cell.startswith(mark):
            rest = cell[len(mark):].lstrip(" :;,")
            return f'<td class="{cls}"><span class="tag">{E(labels[cls])}</span>{md(rest)}</td>'
    return f"<td>{md(cell)}</td>"


def grid(head, rows, caption, labels):
    h = "".join(f"<th>{md(x)}</th>" for x in head)
    b = "".join(
        '<tr><th scope="row">' + md(r[0]) + "</th>" + "".join(rated(c, labels) for c in r[1:]) + "</tr>"
        for r in rows
    )
    return (f'<div class="scroll grid"><table class="stack m"><caption>{E(caption)}</caption>'
            f"<thead><tr>{h}</tr></thead><tbody>{b}</tbody></table></div>")


def plain(head, rows):
    h = "".join(f"<th>{md(x)}</th>" for x in head)
    b = "".join("<tr>" + "".join(f"<td>{md(c)}</td>" for c in r) + "</tr>" for r in rows)
    return f'<div class="scroll"><table class="stack"><thead><tr>{h}</tr></thead><tbody>{b}</tbody></table></div>'


def recommendations(lines):
    """The numbered list: each item's bold lead, then the rest of it."""
    items, cur = [], None
    for line in lines:
        m = re.match(r"\d+\. (.*)", line)
        if m:
            cur = [m.group(1)]
            items.append(cur)
        elif cur is not None and line.strip():
            cur.append(line.strip())
        elif cur is not None and not line.strip() and items and line == "":
            continue
    out = []
    for item in items:
        text = " ".join(item)
        text = re.sub(r"\s*- ", " ", text).replace(": ;", ":")
        out.append(f"<li>{md(text)}</li>")
    return "".join(out)


def bars(title, items, unit, mx):
    rows = "".join(
        f'<div class="bar"><span class="bl">{md(a)}</span><span class="bt"><i class="{c}" style="width:{v / mx * 100:.1f}%"></i></span>'
        f'<span class="bv">{E(str(v))}{E(unit)}</span></div>'
        for a, v, c in items
    )
    return f'<figure class="bars"><figcaption>{md(title)}</figcaption>{rows}</figure>'


# From REPORT.md, "Maintenance: what a change costs".
CHARTS = "".join([
    bars("Repairing the proofs after generalizing a shared helper (`IntervalSet`, Rust)",
         [("Aeneas + Lean", 175, "l"), ("Verus", 130, "v")], " lines", 260),
    bars("New proof for `remove_range`", [("Aeneas + Lean", 240, "l"), ("Verus", 140, "v")], " lines", 260),
    bars("Build rounds for that new proof", [("Aeneas + Lean", 14, "l"), ("Verus", 3, "v")], "", 16),
    bars("Hand-written proof for the same TypeScript file (LemmaScript)",
         [("Lean backend", 265, "l"), ("Dafny backend", 67, "v")], " lines", 300),
])

VERDICT = {"s": "Strong", "c": "With a cost", "w": "Weak", "x": "Cannot apply"}
BUGS = {"s": "Caught", "c": "Sometimes, or with help", "w": "Missed", "x": "Cannot apply"}


def main():
    secs = sections((ROOT / "REPORT.md").read_text())
    v_head, v_rows = table(section(secs, "The verdict in one table"))
    b_head, b_rows = table(section(secs, "Bug classes"))
    d_head, d_rows = table(section(secs, "Drift"))
    a_head, a_rows = table(section(secs, "Applicability"))
    slots = {
        "%V%": grid(v_head, v_rows, "Each approach against each dimension", VERDICT),
        "%B%": grid(b_head, b_rows, "Which approach catches which class of bug", BUGS),
        "%M%": CHARTS,
        "%D%": plain(d_head, d_rows),
        "%A%": plain(a_head, a_rows),
        "%REC%": recommendations(section(secs, "Recommendations")),
    }
    page = (HERE / "template.html").read_text()
    for k, v in slots.items():
        assert page.count(k) == 1, k
        page = page.replace(k, v)
    out = ROOT / "target" / "report-page" / "index.html"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(page)
    print(out)


if __name__ == "__main__":
    main()
