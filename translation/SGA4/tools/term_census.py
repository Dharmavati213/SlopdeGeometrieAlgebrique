#!/usr/bin/env python3
"""Count competing English renderings across the SGA 4 fragments.

    python3 translation/SGA4/tools/term_census.py            # all variant groups
    python3 translation/SGA4/tools/term_census.py --where fibre   # list the hits of one variant

Each group lists the form CONVENTIONS.md asks for first, then the forms it
replaces.  Prose only: mathematics, comments, bibliographies, \\cite and
\\hyperref targets are removed before counting, so French titles and
notation do not count.
"""
import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_chunk import strip_comments, math_segments  # noqa: E402

# (preferred, [variants]) -- regexes, case-insensitive, word-bounded
GROUPS = [
    ("topoi", [r"toposes", r"topos's", r"topos'"]),
    ("fiber", [r"fibre", r"fibres", r"stalk", r"stalks"]),
    ("fibered", [r"fibred", r"fibrated"]),
    ("fiber functor", [r"stalk functor", r"fibre functor"]),
    ("sieve", [r"crible", r"cribles"]),
    ("filtered", [r"filtering", r"filtrant"]),
    ("inductive limit", [r"direct limit", r"colimit", r"colimits", r"direct limits"]),
    ("projective limit", [r"inverse limit", r"inverse limits"]),
    ("prescheme", [r"pre-scheme", r"pre-schemes", r"préschéma"]),
    ("presheaf", [r"pre-sheaf", r"pre-sheaves"]),
    ("flasque", [r"flabby"]),
    ("henselization", [r"henselisation", r"hensel?ization of"]),
    ("neighborhood", [r"neighbourhood", r"neighbourhoods"]),
    ("hypercovering", [r"hypercover", r"hypercovers", r"hyper-covering"]),
    ("covering family", [r"cover family", r"covering-family"]),
    ("proper supports", [r"compact supports?", r"proper support(?! of)"]),
    ("Q.E.D.", [r"C\.Q\.F\.D\.?", r"cqfd"]),
    ("no.", [r"n°", r"nᵒ", r"number (?=\d)"]),
    ("dualizing", [r"dualising"]),
    ("generalize", [r"(?:generali|characteri|locali|reali|normali)s(?:e|ed|es|ing|ation|ations)"]),
    ("behavior", [r"behaviour"]),
    ("equivalence of categories", [r"categorical equivalence"]),
    ("universe", [r"univers\b"]),
    ("left exact", [r"left-exact"]),
    ("fully faithful", [r"fully-faithful", r"full and faithful"]),
    ("cospecialization", [r"co-specialization"]),
    ("Čech", [r"\bCech\b"]),
    ("étale", [r"\betale\b"]),
    ("sheafification / associated sheaf", [r"sheafified"]),
    ("final object", [r"terminal object", r"terminal objects"]),
    ("geometric morphism", [r"geometrical morphism"]),
    ("disjoint sum", [r"disjoint union"]),
    ("amalgamated sum", [r"pushout", r"push-out"]),
    ("fibered product", [r"fiber product", r"fibre product", r"pullback", r"pull-back"]),
    ("ringed topos", [r"annulated topos"]),
    ("strictly local", [r"strict local\b"]),
]


def prose(text):
    t = strip_comments(text)
    t = re.sub(r"\\begin\{thebibliography\}.*?\\end\{thebibliography\}", " ", t, flags=re.S)
    t = re.sub(r"\\(cite|hyperref|etiquette|eqhyperref|ref|label)(\[[^\]]*\])*\{[^}]*\}", " ", t)
    _, t = math_segments(t)
    return re.sub(r"\\[A-Za-z@]+", " ", t)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--where", help="regex of one variant: print file:line hits")
    a = ap.parse_args()
    files = sorted(ROOT.glob("Expose*/en-*.tex"))
    texts = {f: prose(f.read_text(encoding="utf-8")) for f in files}
    if a.where:
        rx = re.compile(r"\b" + a.where + r"\b", re.I)
        for f, t in texts.items():
            for i, line in enumerate(t.split("\n"), 1):
                if rx.search(line):
                    print(f"{f.relative_to(ROOT)}:{i}: {line.strip()[:140]}")
        return
    print(f"{len(files)} fragments")
    for pref, variants in GROUPS:
        cnt_pref = sum(len(re.findall(r"\b" + re.escape(pref.split(' /')[0]) + r"\b", t, re.I)) for t in texts.values())
        hits = []
        for v in variants:
            n = sum(len(re.findall(r"\b" + v + r"\b", t, re.I)) for t in texts.values())
            if n:
                nf = sum(1 for t in texts.values() if re.search(r"\b" + v + r"\b", t, re.I))
                hits.append(f"{v} {n} (in {nf} files)")
        if hits:
            print(f"{pref} [{cnt_pref}]: " + "; ".join(hits))


if __name__ == "__main__":
    main()
