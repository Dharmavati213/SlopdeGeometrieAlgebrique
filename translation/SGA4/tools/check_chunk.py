#!/usr/bin/env python3
"""Compare a French SGA 4 chunk with its English fragment, structurally.

    python3 translation/SGA4/tools/check_chunk.py FRENCH.tex ENGLISH.tex
    python3 translation/SGA4/tools/check_chunk.py --id IX-02     # by chunk id
    python3 translation/SGA4/tools/check_chunk.py --id IX-02 --json

The French is first reduced to its corrected branch (\\sisi{orig}{corr} and
\\ifthenelse{\\boolean{original}}{orig}{corr} keep corr).  Then:

errors (exit status 1)
  \\etiquette / \\label keys, \\hyperref targets and other cross-reference
  keys, \\cite and \\bibitem keys, equation tags, footnotes and editor's
  notes, \\pageoriginale and \\setcounter, sectioning commands, environments,
  enonce* statement numbers, and any \\sisi or \\ifthenelse left in the
  English;
warnings
  math formulas present on one side only (after removing \\text-like
  arguments), statement names that do not match the expected English,
  a word-count ratio outside [0.75, 1.45], French words in the English.

It does not certify the translation: a second reader still compares the
two sentence by sentence.
"""
import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
CHUNKS = REPO / "source/SGA4/chunks"
TRANS = REPO / "translation/SGA4"

# French statement names -> English (checked case-insensitively; the English
# keeps the French capitalization style, e.g. COROLLAIRE -> COROLLARY).
NAMES = {
    "théorème": "theorem", "proposition": "proposition", "corollaire": "corollary",
    "corollaires": "corollaries", "lemme": "lemma", "définition": "definition",
    "définitions": "definitions", "remarque": "remark", "remarques": "remarks",
    "exemple": "example", "exemples": "examples", "exercice": "exercise",
    "exercices": "exercises", "preuve": "proof", "démonstration": "proof",
    "construction": "construction", "variante": "variant", "variantes": "variants",
    "notation": "notation", "notations": "notations", "scholie": "scholium",
    "problème": "problem", "problèmes": "problems", "formulaire": "formulary",
    "énoncé": "statement", "compléments": "complements", "complément": "complement",
    "contre-exemple": "counterexample", "contre-exemples": "counterexamples",
    "lemme fondamental": "fundamental lemma", "théorie de kummer": "kummer theory",
    "conjecture": "conjecture", "rappel": "recollection", "rappels": "recollections",
    "sorite": "sorites", "addendum": "addendum", "appendice": "appendix",
    "avertissement": "warning", "terminologie": "terminology",
    "théorème principal": "main theorem", "cas particulier": "special case",
}

FRENCH_WORDS = [
    "le", "la", "les", "des", "du", "une", "est", "sont", "que", "qui", "dans",
    "pour", "avec", "sur", "par", "soit", "soient", "alors", "donc", "où",
    "il", "on", "et", "ou", "mais", "comme", "si", "car", "cette", "ces",
    "faisceau", "faisceaux", "catégorie", "catégories", "foncteur", "foncteurs",
    "morphisme", "morphismes", "théorème", "lemme", "corollaire", "démonstration",
    "remarque", "définition", "ensemble", "ensembles", "groupe", "groupes",
    "schéma", "schémas", "préschéma", "préschémas", "fibre", "fibres", "crible",
    "cribles", "préfaisceau", "préfaisceaux", "topologie", "pleinement", "fidèle",
    "c'est-à-dire", "d'après", "l'on", "qu'il", "n'est", "d'un", "d'une",
]


def strip_comments(text):
    out = []
    for line in text.split("\n"):
        res = []
        i = 0
        while i < len(line):
            c = line[i]
            if c == "\\" and i + 1 < len(line):
                res.append(line[i:i + 2])
                i += 2
                continue
            if c == "%":
                break
            res.append(c)
            i += 1
        out.append("".join(res))
    return "\n".join(out)


def group_end(text, i):
    """text[i] == '{'; return index just after the matching '}'."""
    depth = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c == "\\":
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return n


def skip_ws(text, i):
    while i < len(text) and text[i] in " \t\n":
        i += 1
    return i


def resolve_sisi(text):
    """Keep the corrected branch of \\sisi{A}{B} and
    \\ifthenelse{\\boolean{original}}{A}{B}."""
    pat = re.compile(r"\\sisi\s*(?=\{)|\\ifthenelse\s*\{\\boolean\{original\}\}\s*(?=\{)")
    while True:
        m = pat.search(text)
        if not m:
            return text
        i = m.end()
        a_end = group_end(text, i)
        j = skip_ws(text, a_end)
        if j >= len(text) or text[j] != "{":
            # malformed: drop the command name only
            text = text[:m.start()] + text[m.end():]
            continue
        b_end = group_end(text, j)
        corr = text[j + 1:b_end - 1]
        text = text[:m.start()] + corr + text[b_end:]


def remove_cmd_args(text, names):
    """Remove \\name{...} (whole group) for each name, in place of argument."""
    pat = re.compile(r"\\(%s)\*?\s*(?=\{)" % "|".join(names))
    while True:
        m = pat.search(text)
        if not m:
            return text
        e = group_end(text, m.end())
        text = text[:m.start()] + " " + text[e:]


def keys(rx, text, split=False):
    out = []
    for m in re.finditer(rx, text):
        v = m.group(m.lastindex)
        if split:
            out.extend(k.strip() for k in v.split(",") if k.strip())
        else:
            out.append(v.strip())
    return Counter(out)


def tags(text):
    """Numbering tags of \\tag{...} and \\leqno(...); word tags such as
    \\tag*{si} (translated) are not numbering and are ignored."""
    out = []
    for m in re.finditer(r"\\tag\*?\s*\{([^}]*)\}|\\leqno\s*(\{[^}]*\}|\([^)]*\)|\S+)", text):
        v = (m.group(1) if m.group(1) is not None else m.group(2)).strip()
        v = v.strip("{}").strip()
        v = re.sub(r"^\$|\$$", "", v).strip()
        core = v.strip("()").strip()
        if re.search(r"\d", core) or re.fullmatch(r"[ivxlIVXL]{1,6}|[a-zA-Z]|[*'’]+", core):
            out.append(core)
    return Counter(out)


def enonce_headings(text):
    res = []
    for m in re.finditer(r"\\begin\{enonce\*?\}\s*(\[[^\]]*\])?\s*\{", text):
        e = group_end(text, m.end() - 1)
        res.append(((m.group(1) or "").strip("[]"), text[m.end():e - 1].strip()))
    return res


def split_heading(h):
    m = re.match(r"^(.*?)\s*([0-9][0-9A-Za-z.\-' ]*)?\s*$", h, re.S)
    name, num = (m.group(1) or "").strip(), (m.group(2) or "").strip()
    return name, num


MATH_ENVS = ["equation", "equation*", "align", "align*", "gather", "gather*",
             "alignat", "alignat*", "multline", "multline*", "displaymath",
             "eqnarray", "eqnarray*", "xalignat*"]


def math_segments(text):
    segs = []
    t = text
    # display environments
    for env in MATH_ENVS:
        e = re.escape(env)
        for m in re.finditer(r"\\begin\{%s\}(.*?)\\end\{%s\}" % (e, e), t, re.S):
            segs.append(m.group(1))
        t = re.sub(r"\\begin\{%s\}.*?\\end\{%s\}" % (e, e), " ", t, flags=re.S)
    for m in re.finditer(r"\$\$(.*?)\$\$", t, re.S):
        segs.append(m.group(1))
    t = re.sub(r"\$\$.*?\$\$", " ", t, flags=re.S)
    for m in re.finditer(r"\\\[(.*?)\\\]", t, re.S):
        segs.append(m.group(1))
    t = re.sub(r"\\\[.*?\\\]", " ", t, flags=re.S)
    for m in re.finditer(r"\\\((.*?)\\\)", t, re.S):
        segs.append(m.group(1))
    t = re.sub(r"\\\(.*?\\\)", " ", t, flags=re.S)
    for m in re.finditer(r"(?<!\\)\$(.+?)(?<!\\)\$", t, re.S):
        segs.append(m.group(1))
    t = re.sub(r"(?<!\\)\$(.+?)(?<!\\)\$", " ", t, flags=re.S)
    return segs, t


TEXTLIKE = ["text", "mbox", "textrm", "hbox", "txt", "textup", "textit", "emph",
            "textsc", "textbf", "rm", "mathrm", "operatorname"]


def norm_math(s):
    s = re.sub(r"\\(pageoriginale|pageoriginaled|quoi|nonumber|notag)\b", "", s)
    s = remove_cmd_args(s, ["text", "mbox", "textrm", "hbox", "txt", "textup",
                            "textit", "emph", "textsc", "intertext", "nde",
                            "footnote", "etiquette\\[[^\\]]*\\]", "label",
                            "tag", "hyperref\\[[^\\]]*\\]"])
    s = re.sub(r"\\leqno\s*\{?\(?[^$}]*\)?\}?", "", s)
    s = re.sub(r"\\(qquad|quad|,|;|!|:| )", "", s)
    s = re.sub(r"[\s~]+", "", s)
    s = s.rstrip(".,;:")
    return s


def words(t):
    t = re.sub(r"\\[a-zA-Z@]+\*?", " ", t)
    t = re.sub(r"[{}\[\]$&#^_~\\]", " ", t)
    return re.findall(r"[A-Za-zÀ-ÿ'’\-]+", t)


def prose(text):
    """Text outside math, bibliography and command keys, for word counts."""
    t = re.sub(r"\\begin\{thebibliography\}.*?\\end\{thebibliography\}", " ", text, flags=re.S)
    t = re.sub(r"\\(etiquette|hyperref|eqhyperref|pagehyperref)\[[^\]]*\]", " ", t)
    t = re.sub(r"\\(hyperrefext|eqhyperrefext|neweqhyperrefext)\[[^\]]*\]\[[^\]]*\]", " ", t)
    t = re.sub(r"\\(label|ref|eqref|pageref|cite|begin|end|setcounter|addtocounter|"
               r"renewcommand|refnoexpose|neweqref|nderef|externaldocument)\*?(\[[^\]]*\])?\{[^}]*\}",
               " ", t)
    _, t = math_segments(t)
    t = re.sub(r"\\xymatrix[^{]*\{", " {", t)
    return t


def analyse(fr_raw, en_raw):
    errors, warnings = [], []
    fr = resolve_sisi(strip_comments(fr_raw))
    en_nc = strip_comments(en_raw)
    if re.search(r"\\sisi\b|\\ifthenelse\s*\{\\boolean\{original\}\}", en_nc):
        errors.append("English still contains \\sisi or \\ifthenelse{\\boolean{original}}")
    en = resolve_sisi(en_nc)

    def cmp(label, a, b):
        if a != b:
            miss = a - b
            extra = b - a
            msg = label
            if miss:
                msg += " missing in English: " + ", ".join(f"{k}×{v}" if v > 1 else k for k, v in sorted(miss.items()))
            if extra:
                msg += (";" if miss else "") + " extra in English: " + ", ".join(f"{k}×{v}" if v > 1 else k for k, v in sorted(extra.items()))
            errors.append(msg)

    cmp("\\etiquette keys", keys(r"\\etiquette\[[^\]]*\]\{([^}]*)\}", fr), keys(r"\\etiquette\[[^\]]*\]\{([^}]*)\}", en))
    cmp("\\etiquette displays", keys(r"\\etiquette\[([^\]]*)\]", fr), keys(r"\\etiquette\[([^\]]*)\]", en))
    cmp("\\label keys", keys(r"\\label\{([^}]*)\}", fr), keys(r"\\label\{([^}]*)\}", en))
    hx = r"\\(?:hyperref|eqhyperref|pagehyperref)\[([^\]]*)\]"
    hx2 = r"\\(?:hyperrefext|eqhyperrefext|neweqhyperrefext)\[[^\]]*\]\[([^\]]*)\]"
    cmp("\\hyperref targets", keys(hx, fr) + keys(hx2, fr), keys(hx, en) + keys(hx2, en))
    rx = r"\\(?:ref|eqref|pageref|refnoexpose|neweqref|nderef)\{([^}]*)\}"
    cmp("\\ref keys", keys(rx, fr), keys(rx, en))
    cmp("\\refvb keys", keys(r"\\refvb(?:\[[^\]]*\])?\{([^}]*)\}", fr), keys(r"\\refvb(?:\[[^\]]*\])?\{([^}]*)\}", en))
    cmp("\\cite keys", keys(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", fr, True), keys(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", en, True))
    cmp("\\bibitem keys", keys(r"\\bibitem(?:\[[^\]]*\])?\{([^}]*)\}", fr), keys(r"\\bibitem(?:\[[^\]]*\])?\{([^}]*)\}", en))
    cmp("equation tags", tags(fr), tags(en))
    cmp("\\setcounter/\\addtocounter", keys(r"\\((?:setcounter|addtocounter)\{[^}]*\}\{[^}]*\})", fr),
        keys(r"\\((?:setcounter|addtocounter)\{[^}]*\}\{[^}]*\})", en))

    def cnt(rx, t):
        return len(re.findall(rx, t))

    for name, rx in [
        ("\\pageoriginale", r"\\pageoriginaled?(?![A-Za-z])"),
        ("\\footnote", r"\\footnote(?![A-Za-z])"),
        ("\\footnotetext", r"\\footnotetext(?![A-Za-z])"),
        ("\\footnotemark", r"\\footnotemark(?![A-Za-z])"),
        ("\\nde", r"\\nde(?![A-Za-z])"),
        ("\\ndemark", r"\\ndemark(?![A-Za-z])"),
        ("\\ndetext", r"\\ndetext(?![A-Za-z])"),
        ("\\chapter", r"\\chapter(?![A-Za-z])"),
        ("\\section", r"\\section(?![A-Za-z*])"),
        ("\\section*", r"\\section\*"),
        ("\\subsection", r"\\subsection(?![A-Za-z*])"),
        ("\\subsection*", r"\\subsection\*"),
        ("\\subsubsection", r"\\subsubsection(?![A-Za-z])"),
        ("\\paragraph", r"\\paragraph(?![A-Za-z])"),
        ("\\item", r"\\item(?![A-Za-z])"),
        ("\\xymatrix", r"\\xymatrix(?![A-Za-z])"),
        ("\\[ display", r"\\\["),
        ("$$ display", r"\$\$"),
        ("\\displaylines", r"\\displaylines(?![A-Za-z])"),
    ]:
        a, b = cnt(rx, fr), cnt(rx, en)
        if a != b:
            errors.append(f"{name}: French {a}, English {b}")

    envs_fr = Counter(re.findall(r"\\begin\{([^}]*)\}", fr))
    envs_en = Counter(re.findall(r"\\begin\{([^}]*)\}", en))
    cmp("environments", envs_fr, envs_en)
    ends_en = Counter(re.findall(r"\\end\{([^}]*)\}", en))
    if ends_en != envs_en:
        errors.append(f"English \\begin/\\end unbalanced: {dict(envs_en - ends_en)} / {dict(ends_en - envs_en)}")

    hf, he = enonce_headings(fr), enonce_headings(en)
    if len(hf) != len(he):
        errors.append(f"enonce* count: French {len(hf)}, English {len(he)}")
    for (sf, f), (se, e) in zip(hf, he):
        nf, numf = split_heading(f)
        ne, nume = split_heading(e)
        if sf != se:
            errors.append(f"enonce* style differs: [{sf}]{{{f}}} vs [{se}]{{{e}}}")
        if numf != nume:
            errors.append(f"enonce* number differs: {{{f}}} vs {{{e}}}")
        exp = NAMES.get(nf.lower())
        if exp is not None and ne.lower() != exp:
            warnings.append(f"statement name: {{{f}}} rendered {{{e}}}, expected {exp!r} (case as in French)")
        if exp is not None and nf.isupper() and not ne.isupper():
            warnings.append(f"statement name case: {{{f}}} rendered {{{e}}}")

    # math content
    mf, pf = math_segments(fr)
    me, pe = math_segments(en)
    cf = Counter(x for x in (norm_math(s) for s in mf) if x)
    ce = Counter(x for x in (norm_math(s) for s in me) if x)
    miss, extra = cf - ce, ce - cf
    nmiss, nextra = sum(miss.values()), sum(extra.values())
    if nmiss or nextra:
        warnings.append(f"math: {sum(cf.values())} French formulas, {nmiss} without an identical English "
                        f"counterpart, {nextra} English formulas without a French one")
    # word ratio
    wf = words(prose(fr))
    we = words(prose(en))
    ratio = len(we) / max(1, len(wf))
    if len(wf) > 80 and not (0.75 <= ratio <= 1.45):
        warnings.append(f"word count: French {len(wf)}, English {len(we)} (ratio {ratio:.2f})")
    # French leftovers
    fw = set(FRENCH_WORDS)
    en_prose = prose(re.sub(r"\\begin\{thebibliography\}.*?\\end\{thebibliography\}", " ", en, flags=re.S))
    hits = []
    for ln, line in enumerate(en_prose.split("\n"), 1):
        ws = [w.lower() for w in words(line)]
        bad = [w for w in ws if w in fw and w not in ("on", "if", "par", "car", "est", "la", "le", "et")]
        strong = [w for w in ws if w in ("les", "des", "une", "dans", "pour", "avec", "soit", "soient",
                                        "donc", "où", "cette", "ces", "faisceau", "faisceaux",
                                        "catégorie", "foncteur", "morphisme", "théorème", "lemme",
                                        "démonstration", "remarque", "préfaisceau", "crible", "schéma",
                                        "c'est-à-dire", "d'après", "qu'il", "n'est", "d'un", "d'une")]
        if len(strong) >= 1 or len(bad) >= 3:
            hits.append(line.strip()[:100])
    if hits:
        warnings.append(f"possible French in English prose ({len(hits)} lines), e.g.: " + " | ".join(hits[:4]))
    return {
        "errors": errors,
        "warnings": warnings,
        "stats": {
            "french_words": len(wf), "english_words": len(we),
            "french_formulas": sum(cf.values()), "unmatched_french_formulas": nmiss,
            "unmatched_english_formulas": nextra,
            "math_missing_sample": [k[:80] for k in list(miss.elements())[:8]],
            "math_extra_sample": [k[:80] for k in list(extra.elements())[:8]],
        },
    }


def paths_for(cid):
    eid, k = cid.rsplit("-", 1)
    return CHUNKS / f"{eid}-{int(k):02d}.tex", TRANS / f"Expose{eid}" / f"en-{int(k):02d}.tex"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("french", nargs="?")
    ap.add_argument("english", nargs="?")
    ap.add_argument("--id", help="chunk id such as IX-02")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--verbose", "-v", action="store_true", help="print unmatched formulas")
    a = ap.parse_args()
    if a.id:
        f, e = paths_for(a.id)
    else:
        f, e = Path(a.french), Path(a.english)
    if not e.exists():
        print(f"missing English fragment {e}")
        sys.exit(2)
    res = analyse(f.read_text(encoding="utf-8"), e.read_text(encoding="utf-8"))
    if a.json:
        print(json.dumps(res, ensure_ascii=False, indent=1))
    else:
        for x in res["errors"]:
            print("ERROR  ", x)
        for x in res["warnings"]:
            print("WARNING", x)
        s = res["stats"]
        print(f"words FR {s['french_words']} EN {s['english_words']}; formulas FR {s['french_formulas']}, "
              f"unmatched FR {s['unmatched_french_formulas']} EN {s['unmatched_english_formulas']}")
        if a.verbose:
            for m in s["math_missing_sample"]:
                print("  FR-only math:", m)
            for m in s["math_extra_sample"]:
                print("  EN-only math:", m)
        print("OK" if not res["errors"] else "FAIL")
    sys.exit(1 if res["errors"] else 0)


if __name__ == "__main__":
    main()
