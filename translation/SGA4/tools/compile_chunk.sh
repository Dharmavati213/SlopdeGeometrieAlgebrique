#!/usr/bin/env bash
# Compile one English SGA 4 fragment on its own with LuaLaTeX.
#
#   translation/SGA4/tools/compile_chunk.sh IX 2        # translation/SGA4/ExposeIX/en-02.tex
#   translation/SGA4/tools/compile_chunk.sh Vbis 3
#   translation/SGA4/tools/compile_chunk.sh --french IX 2   # the French chunk, same harness
#
# Prints the TeX errors (with the fragment line when known), undefined
# control sequences, missing glyphs and the page count, and leaves the PDF in
# source/SGA4/build/<Id>-<k>/ (gitignored) for `pdftotext`.  Undefined
# references are expected in isolation and are not reported.
# Exit status: 0 if no TeX error, 1 otherwise.
set -u
REPO="$(cd "$(dirname "$0")/../../.." && pwd)"
LANGUAGE=en
if [ "${1:-}" = "--french" ]; then LANGUAGE=fr; shift; fi
ID="${1:?exposé id, e.g. IX}"
K="$(printf '%02d' "$((10#${2:?chunk number}))")"

case "$ID" in
  I) N=1;; II) N=2;; III) N=3;; IV) N=4;; V) N=5;; Vbis) N=5;; VI) N=6;;
  VII) N=7;; VIII) N=8;; IX) N=9;; X) N=10;; XI) N=11;; XII) N=12;;
  XIII) N=13;; XIV) N=14;; XV) N=15;; XVI) N=16;; XVII) N=17;; XVIII) N=18;;
  XIX) N=19;; *) echo "unknown exposé $ID"; exit 2;;
esac

if [ "$LANGUAGE" = en ]; then
  FRAG="$REPO/translation/SGA4/Expose$ID/en-$K.tex"
  BUILD="$REPO/source/SGA4/build/$ID-$K"
else
  FRAG="$REPO/source/SGA4/chunks/$ID-$K.tex"
  BUILD="$REPO/source/SGA4/build/fr-$ID-$K"
fi
[ -f "$FRAG" ] || { echo "missing $FRAG"; exit 2; }
mkdir -p "$BUILD"

if [ "$ID" = Vbis ]; then
  CHAP="\\setcounter{chapter}{4}\\renewcommand*{\\thechapter}{Vbis}"
else
  CHAP="\\setcounter{chapter}{$((N - 1))}\\def\\thechapter{\\Roman{chapter}}"
fi
# Fragments after the first have no \chapter: step the counter by hand.
if [ "$K" != 01 ]; then CHAP="$CHAP\\refstepcounter{chapter}"; fi

if [ "$LANGUAGE" = en ]; then
  PREAMBLE="\\usepackage{sga4-en}"
  export TEXINPUTS="$REPO/translation/SGA4//:${TEXINPUTS:-}"
else
  # The French build's fonts (Linux Libertine O, XITS Math) are not
  # installed here: copy its configuration with Latin Modern instead.
  CONF="$REPO/source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/fichiers-configuration-latex"
  sed -e 's/\\setmainfont\[Ligatures=TeX\]{Linux Libertine O}/\\setmainfont{Latin Modern Roman}/' \
      -e 's/\\setmathfont{XITS Math}/\\setmathfont{Latin Modern Math}/' \
      -e "s#\.\./fichiers-configuration-latex/smfthm#$CONF/smfthm#" \
      "$CONF/paquets.tex" > "$BUILD/paquets-lm.tex"
  sed 's/\\directlua{git_status()}/?/' "$CONF/macros.tex" > "$BUILD/macros-nogit.tex"
  PREAMBLE="\\input{$BUILD/paquets-lm}\\input{$CONF/numerotation}\\input{$BUILD/macros-nogit}"
fi

cat > "$BUILD/chunk.tex" <<EOF
\\RequirePackage{luatex85}
\\documentclass[11pt]{amsbook}
\\usepackage[a4paper,left=3cm,right=3cm,marginpar=1.2cm,marginparsep=0.5cm,vmargin=2.8cm]{geometry}
$PREAMBLE
\\begin{document}
\\mainmatter
$CHAP
\\input{$FRAG}
\\end{document}
EOF

cd "$BUILD" || exit 2
rm -f chunk.pdf
# Unwrapped log lines, so that "file:line: error" is never split.
export max_print_line=100000 error_line=254 half_error_line=238
timeout 600 lualatex -interaction=nonstopmode -file-line-error chunk.tex > lualatex.out 2>&1
STATUS=$?

python3 - "$BUILD/chunk.log" "$FRAG" <<'PY'
import re, sys
log = open(sys.argv[1], encoding="utf-8", errors="replace").read()
frag = sys.argv[2]
lines = log.split("\n")
errs = []
for i, l in enumerate(lines):
    m = re.match(r"^(.*?):(\d+): (.*)$", l)
    if m and ("chunk.tex" in m.group(1) or m.group(1).endswith(".tex")):
        ctx = " ".join(x.strip() for x in lines[i + 1:i + 3] if x.strip())
        where = "fragment line " + m.group(2) if frag.endswith(m.group(1).split("/")[-1]) else m.group(1).split("/")[-1] + ":" + m.group(2)
        errs.append(f"{where}: {m.group(3)}  [{ctx[:140]}]")
    elif l.startswith("! "):
        ctx = " ".join(x.strip() for x in lines[i + 1:i + 3] if x.strip())
        errs.append(f"{l[2:]}  [{ctx[:140]}]")
seen = []
for e in errs:
    if e not in seen:
        seen.append(e)
for e in seen[:40]:
    print("TeX error:", e)
if len(seen) > 40:
    print(f"... {len(seen) - 40} more errors")
miss = {}
for m in re.finditer(r"Missing character: There is no (\S+) \((U\+[0-9A-F]+)\)", log):
    miss[m.group(1) + " " + m.group(2)] = miss.get(m.group(1) + " " + m.group(2), 0) + 1
for k, v in miss.items():
    print(f"missing glyph: {k} x{v}")
m = re.search(r"Output written on .*?\((\d+) pages?", log)
print(f"pages: {m.group(1) if m else 0}")
print(f"errors: {len(seen)}")
sys.exit(1 if seen else 0)
PY
RC=$?
echo "pdf: $BUILD/chunk.pdf"
exit $RC
