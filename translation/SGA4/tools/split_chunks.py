#!/usr/bin/env python3
"""Cut the French SGA 4 TeX into translation chunks.

The French is Orgogozo's recomposition (git commit 71766d9), fetched by
fetch_source.sh into source/SGA4/SGA4_orig/ (gitignored).  Each exposé file
has a standalone preamble, a book-mode chapter heading (the ``\\else`` branch
of ``\\ifx\\danslelivre\\undefined``) and a body.  Chunk 1 of an exposé starts
with the chapter heading; every chunk ends where the next one starts.

Cuts fall only on lines that start a \\section or \\subsection (or a
thebibliography) at brace depth 0 outside any environment, falling back to
a blank line at depth 0 when a section is too long.

    python3 translation/SGA4/tools/split_chunks.py            # write manifest + chunks
    python3 translation/SGA4/tools/split_chunks.py --dry-run  # print the table only

Writes translation/SGA4/manifest.json (line ranges, no French text) and
source/SGA4/chunks/<Id>-<k>.tex (the French pieces, gitignored).
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
SRC = REPO / "source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9"
CHUNKS = REPO / "source/SGA4/chunks"
MANIFEST = REPO / "translation/SGA4/manifest.json"

EXPOSES = [
    ("I", "01"), ("II", "02"), ("III", "03"), ("IV", "04"), ("V", "05"),
    ("Vbis", "05bis"), ("VI", "06"), ("VII", "07"), ("VIII", "08"),
    ("IX", "09"), ("X", "10"), ("XI", "11"), ("XII", "12"), ("XIII", "13"),
    ("XIV", "14"), ("XV", "15"), ("XVI", "16"), ("XVII", "17"),
    ("XVIII", "18"), ("XIX", "19"),
]

TARGET = 30_000   # bytes of French per chunk
MAXSIZE = 44_000
MINSIZE = 9_000

CUT_RE = re.compile(r"^\\(section|subsection)\b|^\\begin\{thebibliography\}")
BEGIN_RE = re.compile(r"\\begin\{([^}]*)\}")
END_RE = re.compile(r"\\end\{([^}]*)\}")


def strip_comment(line):
    out = []
    i = 0
    while i < len(line):
        c = line[i]
        if c == "\\" and i + 1 < len(line):
            out.append(line[i:i + 2])
            i += 2
            continue
        if c == "%":
            break
        out.append(c)
        i += 1
    return "".join(out)


def depth_profile(lines):
    """Brace depth and environment depth *before* each line."""
    brace = 0
    envs = []
    prof = []
    for line in lines:
        prof.append((brace, len(envs)))
        s = strip_comment(line)
        i = 0
        while i < len(s):
            c = s[i]
            if c == "\\":
                i += 2          # control symbol: \{ \} \\ \% ...
                continue
            if c == "{":
                brace += 1
            elif c == "}":
                brace -= 1
            i += 1
        for m in re.finditer(r"\\(begin|end)\{([^}]*)\}", s):
            kind, name = m.groups()
            if name == "document":
                continue
            if kind == "begin":
                envs.append(name)
            elif envs and envs[-1] == name:
                envs.pop()
            elif name in envs:
                while envs and envs.pop() != name:
                    pass
    return prof


def locate(path):
    lines = path.read_text(encoding="utf-8").split("\n")
    else_ = next(i for i, l in enumerate(lines) if l.startswith("\\else"))
    fi = next(i for i in range(else_ + 1, len(lines)) if lines[i].startswith("\\fi"))
    # final \ifx\danslelivre\undefined ... \end{document} ... \fi
    tail = max(i for i, l in enumerate(lines) if l.startswith("\\ifx\\danslelivre\\undefined"))
    head = (else_ + 2, fi)          # 1-based inclusive range of heading lines
    body = (fi + 2, tail)           # 1-based inclusive range of body lines
    return lines, head, body


def plan(lines, body):
    b0, b1 = body
    seg = lines[b0 - 1:b1]
    prof = depth_profile(seg)
    sizes = [len(l.encode("utf-8")) + 1 for l in seg]
    strong = [i for i, l in enumerate(seg)
              if CUT_RE.match(l) and prof[i] == (0, 0)]
    weak = [i for i, l in enumerate(seg)
            if l.strip() == "" and prof[i] == (0, 0)
            and i + 1 < len(seg) and seg[i + 1].strip() != ""]
    cuts = [0]
    cum = [0]
    for s in sizes:
        cum.append(cum[-1] + s)
    total = cum[-1]

    def size(a, b):
        return cum[b] - cum[a]

    start = 0
    while total - cum[start] > MAXSIZE:
        # best strong cut within [MINSIZE, MAXSIZE], closest to TARGET
        cands = [c for c in strong if c > start and MINSIZE <= size(start, c) <= MAXSIZE]
        if not cands:
            cands = [c + 1 for c in weak if c + 1 > start and MINSIZE <= size(start, c + 1) <= MAXSIZE]
        if not cands:
            raise SystemExit(f"no cut point after body line {b0 + start}")
        # avoid leaving a tiny tail
        cands = [c for c in cands if total - cum[c] >= MINSIZE] or cands
        c = min(cands, key=lambda c: abs(size(start, c) - TARGET))
        cuts.append(c)
        start = c
    ranges = []
    bounds = cuts + [len(seg)]
    for a, b in zip(bounds, bounds[1:]):
        ranges.append((b0 + a, b0 + b - 1))
    return ranges


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    manifest = {
        "source": "Orgogozo, SGA 4 reissue, git commit 71766d9 (2024-07-30)",
        "source_url": "http://www.normalesup.org/phare/gitweb?p=forgogozo/SGA4/.git",
        "target_bytes": TARGET,
        "exposes": [],
    }
    if not args.dry_run:
        CHUNKS.mkdir(parents=True, exist_ok=True)
    grand = 0
    for eid, num in EXPOSES:
        path = SRC / num / f"{num}.tex"
        raw = path.read_bytes()
        lines, head, body = locate(path)
        ranges = plan(lines, body)
        entry = {
            "id": eid,
            "file": f"{num}/{num}.tex",
            "sha256": hashlib.sha256(raw).hexdigest(),
            "heading_lines": list(head),
            "body_lines": list(body),
            "chunks": [],
        }
        for k, (a, b) in enumerate(ranges, 1):
            text = lines[a - 1:b]
            if k == 1:
                text = lines[head[0] - 1:head[1]] + [""] + text
            blob = "\n".join(text) + "\n"
            nbytes = len(blob.encode("utf-8"))
            grand += nbytes
            entry["chunks"].append({"k": k, "lines": [a, b], "bytes": nbytes})
            if not args.dry_run:
                (CHUNKS / f"{eid}-{k:02d}.tex").write_text(blob, encoding="utf-8")
        manifest["exposes"].append(entry)
        print(f"{eid:6s} {len(ranges):3d} chunks  " +
              " ".join(str(c['bytes'] // 1000) for c in entry["chunks"]))
    n = sum(len(e["chunks"]) for e in manifest["exposes"])
    print(f"total {n} chunks, {grand // 1000} kB")
    if not args.dry_run:
        MANIFEST.write_text(json.dumps(manifest, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
