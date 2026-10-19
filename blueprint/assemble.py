#!/usr/bin/env python3
"""Assemble SFBelow-Blueprint.tex from blueprint/src/part*.tex and the Lean sources.

Usage (from any directory):
    python3 blueprint/assemble.py
    pdflatex SFBelow-Blueprint.tex    # run three times for references and the table of contents

The Lean files listed in LEAN_FILES are embedded verbatim in Appendix A (marker %%SKELETON%%).
Every non-ASCII character in them needs a \\DeclareUnicodeCharacter line in part1.tex.
"""
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "blueprint" / "src"
OUT = ROOT / "SFBelow-Blueprint.tex"

LEAN_FILES = [
    "lakefile.toml",
    "SFBelow.lean",
    "SFBelow/Infrastructure.lean",
    "SFBelow/CalderonZygmund.lean",
    "SFBelow/Martingale.lean",
    "SFBelow/WeightedDyadic.lean",
    "SFBelow/Wavelet.lean",
    "SFBelow/Wavelet/Kernel.lean",
    "SFBelow/Wavelet/Projection.lean",
    "SFBelow/Wavelet/Triple.lean",
    "SFBelow/Wavelet/Cubic.lean",
    "SFBelow/Wavelet/LowerBound.lean",
    "SFBelow/Wavelet/Pointwise.lean",
    "SFBelow/Wavelet/Weighted.lean",
    "SFBelow/Heat.lean",
    "SFBelow/Heat/Kernel.lean",
    "SFBelow/Heat/Semigroup.lean",
    "SFBelow/Heat/Mixed.lean",
    "SFBelow/Heat/Limits.lean",
    "SFBelow/Heat/Main.lean",
    "SFBelow/Heat/OneParam.lean",
    "SFBelow/TwoParameter/Basic.lean",
    "SFBelow/TwoParameter/LocalInequality.lean",
    "SFBelow/TwoParameter/Telescope.lean",
    "SFBelow/TwoParameter/Main.lean",
    "SFBelow/TwoParameter/OneParameter.lean",
    "SFBelow/TwoParameter/Determinant.lean",
    "SFBelow/TwoParameter/Trilinear.lean",
    "SFBelow/TwoParameter/Sharpness.lean",
]


def lname(match):
    """Typeset identifier-like \\texttt{...} (containing `.` or `_`) as a breakable \\lname."""
    s = match.group(1)
    if (re.fullmatch(r"[A-Za-z0-9.'\\_]+", s) and ("." in s or "\\_" in s)
            and "\\" not in s.replace("\\_", "")):
        return "\\lname{" + s.replace("\\_", "_") + "}"
    return match.group(0)


def main():
    doc = "".join((SRC / f"part{i}.tex").read_text(encoding="utf-8") for i in range(1, 5))
    head, body = doc.split("\\begin{document}", 1)
    body = re.sub(r"\\texttt\{([^{}]*)\}", lname, body)
    doc = head + "\\begin{document}" + body

    blocks = []
    for f in LEAN_FILES:
        src = (ROOT / f).read_text(encoding="utf-8").rstrip("\n")
        assert "\\end{verbatim}" not in src, f
        blocks.append("\\paragraph{\\normalsize\\texttt{" + f.replace("_", "\\_") + "}}\n"
                      "\\begin{verbatim}\n" + src + "\n\\end{verbatim}\n")
    doc = doc.replace("%%SKELETON%%", "\n".join(blocks))
    OUT.write_text(doc, encoding="utf-8")

    labels = set(re.findall(r"\\label\{([^}]*)\}", doc))
    refs = set(re.findall(r"\\ref\{([^}]*)\}", doc))
    uses = set()
    for m in re.findall(r"\\uses\{([^}]*)\}", doc):
        uses |= {x.strip() for x in m.split(",")}
    missing = sorted((refs | uses) - labels - {"##1"})
    print(f"wrote {OUT.name}: {len(labels)} labels, missing references: {missing}")


if __name__ == "__main__":
    main()
