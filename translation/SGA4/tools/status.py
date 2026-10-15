#!/usr/bin/env python3
"""Per-chunk state of the SGA 4 translation.

    python3 translation/SGA4/tools/status.py            # table
    python3 translation/SGA4/tools/status.py --pending  # JSON list for the workflow

A chunk is translated when Expose<Id>/en-<k>.tex exists and
source/SGA4/state/<Id>-<k>.translate.json was written by the translator;
reviewed when <Id>-<k>.review.json exists.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STATE = ROOT.parents[1] / "source/SGA4/state"
man = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
rows = []
for e in man["exposes"]:
    for c in e["chunks"]:
        cid = f"{e['id']}-{c['k']:02d}"
        en = ROOT / f"Expose{e['id']}" / f"en-{c['k']:02d}.tex"
        tr = (STATE / f"{cid}.translate.json").exists() and en.exists()
        rv = (STATE / f"{cid}.review.json").exists()
        rv2 = (STATE / f"{cid}.review2.json").exists()
        rows.append({"id": cid, "n": len(e["chunks"]), "bytes": c["bytes"],
                     "translated": tr, "reviewed": rv, "reviewed2": rv2})
if "--pending" in sys.argv:
    out = [{"id": r["id"], "start": "translate" if not r["translated"] else "review"}
           for r in rows if not r["reviewed"]]
    print(json.dumps(out))
else:
    for r in rows:
        print(f"{r['id']:9s} {r['bytes']//1000:3d}kB  translated={'y' if r['translated'] else '-'}"
              f"  reviewed={'y' if r['reviewed'] else '-'}{' +2' if r['reviewed2'] else ''}")
    print(f"{sum(r['translated'] for r in rows)}/{len(rows)} translated, "
          f"{sum(r['reviewed'] for r in rows)} reviewed")
