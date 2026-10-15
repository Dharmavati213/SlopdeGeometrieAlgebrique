#!/usr/bin/env python3
"""Whole-volume check of the English SGA 4.

    python3 translation/SGA4/tools/check_coverage.py               # inventory only
    python3 translation/SGA4/tools/check_coverage.py --source      # + chunk checks
    python3 translation/SGA4/tools/check_coverage.py --expose IX --source --require-pdf

Inventory (needs no French): every fragment named in manifest.json exists,
each wrapper and SGA4-English.tex input exactly the manifest's fragments in
order, no fragment contains \\sisi, no \\etiquette/\\label key is defined
twice in the English, every exposé has a README.

--source (needs the French chunks in source/SGA4/chunks/): runs the chunk
checker on every fragment and prints errors, warnings and word counts per
exposé.  --require-pdf: each exposé PDF exists and is newer than its
fragments.  Exit status 1 on any failure.

These are structural checks; they do not certify the translation.
"""
import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
MAN = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
# Keys that the French itself defines twice; the English keeps them as printed.
FRENCH_DUPLICATES = {"Vbis.subsec2.3", "XVII.eq7.1.4.1.3"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--expose")
    ap.add_argument("--source", action="store_true")
    ap.add_argument("--require-pdf", action="store_true")
    ap.add_argument("--quiet", action="store_true", help="print only failures and the totals")
    a = ap.parse_args()
    fails = []
    keys = Counter()
    book = (ROOT / "SGA4-English.tex").read_text(encoding="utf-8") if (ROOT / "SGA4-English.tex").exists() else ""
    book_inputs = re.findall(r"\\input\{(Expose[^/]+/en-\d+)\.tex\}", book)
    expected_book = []
    totals = Counter()
    for e in MAN["exposes"]:
        eid = e["id"]
        d = ROOT / f"Expose{eid}"
        frags = [f"en-{c['k']:02d}" for c in e["chunks"]]
        expected_book += [f"Expose{eid}/{f}" for f in frags]
        if a.expose and a.expose != eid:
            continue
        wrapper = d / f"SGA4-{eid}.tex"
        if not wrapper.exists():
            fails.append(f"{eid}: missing wrapper {wrapper.name}")
        else:
            ins = re.findall(r"\\input\{(en-\d+)\.tex\}", wrapper.read_text(encoding="utf-8"))
            if ins != frags:
                fails.append(f"{eid}: wrapper inputs {ins} != manifest {frags}")
        if not (d / "README.md").exists():
            fails.append(f"{eid}: missing README.md")
        present = 0
        stats = Counter()
        for c in e["chunks"]:
            p = d / f"en-{c['k']:02d}.tex"
            if not p.exists():
                fails.append(f"{eid}: missing {p.name}")
                continue
            present += 1
            t = p.read_text(encoding="utf-8")
            body = re.sub(r"(?<!\\)%.*", "", t)
            if re.search(r"\\sisi\b", body):
                fails.append(f"{eid}/{p.name}: contains \\sisi")
            for k in re.findall(r"\\etiquette\[[^\]]*\]\{([^}]*)\}|\\label\{([^}]*)\}", body):
                keys[k[0] or k[1]] += 1
            if a.source:
                import check_chunk
                fr = ROOT.parents[1] / "source/SGA4/chunks" / f"{eid}-{c['k']:02d}.tex"
                if not fr.exists():
                    fails.append(f"{eid}: French chunk {fr.name} not found (run tools/split_chunks.py)")
                    continue
                res = check_chunk.analyse(fr.read_text(encoding="utf-8"), t)
                for x in res["errors"]:
                    fails.append(f"{eid}/{p.name}: {x}")
                stats["warnings"] += len(res["warnings"])
                stats["fr_words"] += res["stats"]["french_words"]
                stats["en_words"] += res["stats"]["english_words"]
                stats["fr_formulas"] += res["stats"]["french_formulas"]
                stats["unmatched"] += res["stats"]["unmatched_french_formulas"]
            if a.require_pdf:
                pdf = d / f"SGA4-{eid}.pdf"
                if not pdf.exists() or pdf.stat().st_mtime < p.stat().st_mtime:
                    fails.append(f"{eid}: SGA4-{eid}.pdf missing or older than {p.name}")
        totals.update(stats)
        totals["fragments"] += present
        totals["expected"] += len(frags)
        if not a.quiet:
            line = f"{eid:6s} {present:2d}/{len(frags):2d} fragments"
            if a.source and stats["fr_words"]:
                line += (f"  words FR {stats['fr_words']} EN {stats['en_words']}"
                         f" ({stats['en_words'] / stats['fr_words']:.2f})"
                         f"  formulas {stats['fr_formulas']} unmatched {stats['unmatched']}"
                         f"  warnings {stats['warnings']}")
            print(line)
    if not a.expose and book and book_inputs != expected_book:
        fails.append("SGA4-English.tex inputs differ from manifest order")
    dup = [k for k, v in keys.items() if v > 1 and k not in FRENCH_DUPLICATES]
    if dup:
        fails.append(f"labels defined more than once in the English: {', '.join(sorted(dup)[:20])}"
                     + (" ..." if len(dup) > 20 else ""))
    for f in fails:
        print("FAIL", f)
    print(f"{totals['fragments']}/{totals['expected']} fragments present; {len(fails)} failures")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
