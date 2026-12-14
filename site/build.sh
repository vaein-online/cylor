#!/bin/sh
# Assemble the GitHub Pages site from this repository.
#
#   site/build.sh            # writes _site/ at the repository root
#   site/build.sh /tmp/out   # or anywhere else
#
# Published: the website (site/index.html, served as the home page) with
# its icon, preview image and 404 page, the guide, the PDF, and the
# Markdown documents in DOCS rendered to HTML. The home page's figures
# about the proofs are counted from the proof sources at build time.
# A link to any other repository file points to that file on GitHub, at
# the commit being built. With SITE_URL set to the published address (the
# workflow sets it), the home page also gets the tags that need absolute
# URLs: canonical link, preview URL and preview image. Needs pandoc 3
# and python3.
set -eu

DOCS="docs/cylor-xmss-spec.md docs/cylor-xmss-history.md docs/cylor-xmss-history-review.md docs/cylor-xmss-256.md security/README.md security/ASSURANCE.md security/BOUNDS.md security/DEFAULTS.md"

root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/_site}
repo=${GITHUB_REPOSITORY:-vaein-online/cylor}
rev=${GITHUB_SHA:-$(git -C "$root" rev-parse HEAD)}
src="https://github.com/$repo/blob/$rev"

rm -rf "$out"
mkdir -p "$out"

# Links to published Markdown documents point to their rendered pages.
to_html='s#href="([^":]*)\.md(["#])#href="\1.html\2#g'

# The home page and the design documents keep their URLs at the site root.
sed -E -e "$to_html" -e 's#href="\.\./(docs/)?#href="#g' "$root/site/index.html" > "$out/index.html"
sed -E -e "$to_html" "$root/docs/cylor-xmss-guide.html" > "$out/cylor-xmss-guide.html"
# The figures about the proofs come from the files they describe, so the
# published page keeps up with them. Fail if one cannot be found.
python3 - "$root" "$out/index.html" <<'EOF'
import pathlib, re, sys
root, page = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
audit = (root / "security/lean/ProofAudit.lean").read_text()
audit = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", audit, flags=re.S))   # drop comments
required = re.search(r"required : List Name := \[(.*?)\]", audit, re.S)
name = r"`[A-Za-z_][\w.'!?]*"
# Anything in the list but names and commas would make the count unreliable.
if required and re.sub(rf"{name}|[\s,]", "", required.group(1)):
    sys.exit("security/lean/ProofAudit.lean: the required list holds more than names")
proofs = list((root / "security/lean/Cylor").rglob("*.lean"))
corpus = re.search(r"`make -C security verify-corpus` \| ([\d,]+) \|",
                   (root / "security/VERIFY.md").read_text())
if not (required and re.search(name, required.group(1)) and proofs and corpus):
    sys.exit("Proof figures not found: the required list in security/lean/ProofAudit.lean, "
             "the modules in security/lean/Cylor or the verify-corpus row in security/VERIFY.md")
lines = sum(len(p.read_text().splitlines()) for p in proofs)
facts = {"required": len(re.findall(name, required.group(1))),
         "modules": len(proofs), "lines": round(lines, -3),
         "corpus": int(corpus.group(1).replace(",", ""))}
html = page.read_text()
for name, value in facts.items():
    html, n = re.subn(rf'(<span data-fact="{name}">)[^<]*(</span>)', rf"\g<1>{value:,}\g<2>", html)
    if not n:
        sys.exit(f"site/index.html shows no {name} figure")
page.write_text(html)
EOF
cp "$root/docs/cylor-xmss-two-documents.pdf" "$root/site/doc.css" "$root/site/icon.svg" \
   "$root/site/social.png" "$root/site/404.html" "$out/"

if [ -n "${SITE_URL:-}" ]; then
  url=${SITE_URL%/}
  tags="<link rel=\"canonical\" href=\"$url/\">\n<meta property=\"og:url\" content=\"$url/\">\n<meta property=\"og:image\" content=\"$url/social.png\">\n<meta property=\"og:image:width\" content=\"1200\">\n<meta property=\"og:image:height\" content=\"630\">\n"
  sed -i "s|</head>|$tags</head>|" "$out/index.html"
  # The 404 page is served at any missing path, so its links are absolute.
  sed -i -E "s#(href=\")(index\.html|icon\.svg)#\1$url/\2#g; s#$url/index\.html#$url/#" "$out/404.html"
fi

for md in $DOCS; do
  page=${md#docs/}
  dir=$(dirname "$page")
  up=$(printf '%s' "$dir" | sed -E 's#[^/.]+#..#g; s#^\.$##; s#([^/])$#\1/#')
  mkdir -p "$out/$dir"
  printf '<link rel="icon" type="image/svg+xml" href="%sicon.svg">\n<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Marcellus&family=Source+Code+Pro&family=Source+Sans+3:ital,wght@0,400..700;1,400&display=swap">\n' "$up" > "$out/.head"
  printf '<nav class="top"><a href="%sindex.html">Cylor</a><a href="%s/%s">Source</a></nav>\n' "$up" "$src" "$md" > "$out/.nav"
  pandoc "$root/$md" -f gfm -t html5 -s \
    --lua-filter "$root/site/links.lua" \
    -M sourcedir="$(dirname "$md")" -M src="$src" -M published="$DOCS" \
    -M pagetitle="$(sed -n '1s/^# //p' "$root/$md")" -M lang=en \
    --css "${up}doc.css" --include-in-header "$out/.head" --include-before-body "$out/.nav" \
    -o "$out/${page%.md}.html"
done
rm -f "$out/.head" "$out/.nav"

# Fail if any local link or asset in the published pages has no file.
python3 - "$out" <<'EOF'
import pathlib, re, sys
from urllib.parse import unquote
out = pathlib.Path(sys.argv[1]).resolve()
bad = []
anchors = {p: set(re.findall(r'\bid="([^"]+)"', p.read_text())) for p in out.rglob("*.html")}
for page in out.rglob("*.html"):
    for ref in re.findall(r'(?:href|src)="([^"]*)"', page.read_text()):
        path, _, fragment = ref.partition("#")
        if re.match(r"^[a-z][a-z0-9+.-]*:", path):
            continue
        target = (page.parent / unquote(path)).resolve() if path else page
        if not target.exists() or (fragment and target in anchors and unquote(fragment) not in anchors[target]):
            bad.append(f"{page.relative_to(out)}: {ref}")
if bad:
    sys.exit("Broken local links:\n" + "\n".join(bad))
print(f"Built {sum(1 for _ in out.rglob('*') if _.is_file())} files in {out}")
EOF
