#!/usr/bin/env python3
"""Write Expose<Id>/README.md for every SGA 4 exposé from manifest.json and
the agents' reports in source/SGA4/state/ (gitignored).

    python3 translation/SGA4/tools/make_readmes.py

Each README gives the French source lines of every fragment, how far it was
checked (translator; first and second independent review, with the number
of meaning-level fixes each made) and the misprints of the French kept as
printed.  Extra hand-written text below the line "<!-- notes -->" in an
existing README is kept.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STATE = ROOT.parents[1] / "source/SGA4/state"
MAN = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from make_wrappers import TITLES  # noqa: E402


def load(cid, kind):
    p = STATE / f"{cid}.{kind}.json"
    if not p.exists():
        return None
    try:
        return json.loads(p.read_text(encoding="utf-8"))
    except json.JSONDecodeError:
        return None


def review_cell(r):
    if r is None:
        return "—"
    n = len(r.get("significant_fixes", []))
    v = r.get("verdict", "?")
    return {"clean": "clean", "fixed": f"{n} fixed", "needs_more": f"{n} fixed, doubts left"}.get(v, v)


def main():
    for e in MAN["exposes"]:
        eid = e["id"]
        title, authors = TITLES[eid]
        d = ROOT / f"Expose{eid}"
        rows, misprints, concerns, compile_fixes = [], [], [], []
        verified = all((STATE / f"{eid}-{c['k']:02d}.final.json").exists() for c in e["chunks"])
        for c in e["chunks"]:
            cid = f"{eid}-{c['k']:02d}"
            tr, rv, rv2 = load(cid, "translate"), load(cid, "review"), load(cid, "review2")
            exists = (d / f"en-{c['k']:02d}.tex").exists()
            rows.append(f"| `en-{c['k']:02d}.tex` | {c['lines'][0]}–{c['lines'][1]} | "
                        f"{'yes' if exists and tr else ('file only' if exists else 'no')} | "
                        f"{review_cell(rv)} | {review_cell(rv2) if rv2 else '—'} |")
            fin = load(cid, "final")
            if fin is not None:
                # verified list: confirmed and plausible claims only
                for m in fin.get("misprints", []):
                    if m.get("verdict") in ("confirmed", "plausible"):
                        tag = "" if m["verdict"] == "confirmed" else " (probable)"
                        misprints.append(f"- `en-{c['k']:02d}.tex`, {m['where']}: {m['what']}{tag}")
            else:
                # the latest review restates and extends the translator's list
                src = rv2 or rv or tr
                seen = set()
                for m in (src or {}).get("misprints", []):
                    key = (m.get("where", ""), m.get("what", ""))
                    if key[1] and key not in seen:
                        seen.add(key)
                        misprints.append(f"- `en-{c['k']:02d}.tex`, {m['where']}: {m['what']}")
            last = rv2 or rv
            for x in (last or {}).get("remaining_concerns", []):
                concerns.append(f"- `en-{c['k']:02d}.tex`: {x}")
            for x in (tr or {}).get("compile_fixes", []):
                compile_fixes.append(f"- `en-{c['k']:02d}.tex`: {x}")
        old = (d / "README.md").read_text(encoding="utf-8") if (d / "README.md").exists() else ""
        keep = old.split("<!-- notes -->", 1)[1] if "<!-- notes -->" in old else "\n"
        lines = [
            f"# SGA 4, {eid}",
            "",
            f"{title}. By {authors}.",
            "",
            f"French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/{e['file']}`, "
            f"body lines {e['body_lines'][0]}–{e['body_lines'][1]} "
            f"(heading lines {e['heading_lines'][0]}–{e['heading_lines'][1]}), Orgogozo's recomposition at commit `71766d9`.",
            "",
            f"Build: `make -C translation/SGA4/Expose{eid}` → `SGA4-{eid}.pdf`.",
            "",
            "| Fragment | French lines | Translated and checked | Review 1 | Review 2 |",
            "| --- | --- | --- | --- | --- |",
            *rows,
            "",
            "\"Translated and checked\": the translator ran the structural checker "
            "(`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the "
            "French sentence by sentence; the count is the number of meaning-level problems "
            "(omissions, mistranslations, altered formulas, wrong `\\sisi` branch) found and fixed. "
            "Scholarly proofreading remains outstanding.",
            "",
            "## Misprints of the French kept as printed",
            "",
            ("Places where the corrected French reading is itself wrong. The English keeps the "
             "printed text and marks the line with a `% source misprint:` comment. "
             + ("Each claim was checked against the French by a further agent; \"probable\" marks "
                "a misprint for which a defensible reading of the printed text remains."
                if verified else
                "The list is the reviewer's, who compared the English with the French; it has not "
                "been verified further, and some entries may be misreadings.")),
            "",
            *(misprints or ["None recorded."]),
            "",
        ]
        if compile_fixes:
            lines += ["## Changes made only so that the TeX compiles", "", *compile_fixes, ""]
        if concerns:
            lines += ["## Open doubts left by the reviewers", "", *concerns, ""]
        lines += ["<!-- notes -->" + keep.rstrip("\n"), ""]
        (d / "README.md").write_text("\n".join(lines), encoding="utf-8")
    print("README.md written for", len(MAN["exposes"]), "exposés")


if __name__ == "__main__":
    main()
