#!/bin/sh
# Assemble the GitHub Pages site from this repository.
#
#   site/build.sh            # writes _site/ at the repository root
#   site/build.sh /tmp/out   # use an empty directory or a previous build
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
dest=${1:-$root/_site}
repo=${GITHUB_REPOSITORY:-}
if [ -z "$repo" ]; then
  # Local previews should link to the checkout that supplied these documents.
  repo=$(git -C "$root" remote get-url origin 2>/dev/null |
    sed -nE 's#^.*github\.com[:/]([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)/?$#\1#p')
  repo=${repo%.git}
  repo=${repo:-vaein-online/cylor}
fi
rev=${GITHUB_SHA:-$(git -C "$root" rev-parse HEAD)}
src="https://github.com/$repo/blob/$rev"

# Build and validate in isolation. Only the temporary directory is disposable.
if [ -L "$dest" ]; then
  echo "Refusing a symbolic link as the output directory: $dest" >&2
  exit 1
fi
mkdir -p -- "$dest"
out=$(mktemp -d -- "$dest/.cylor-build.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT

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

# Check local pages and source links against the checkout at the built commit.
python3 - "$out" "$root" "$src" <<'EOF'
import pathlib, re, sys
from urllib.parse import unquote
out = pathlib.Path(sys.argv[1]).resolve()
root, src = pathlib.Path(sys.argv[2]).resolve(), sys.argv[3] + "/"
bad = []
anchors = {p: set(re.findall(r'\bid="([^"]+)"', p.read_text())) for p in out.rglob("*.html")}
for page in out.rglob("*.html"):
    original = html = page.read_text()
    for ref in re.findall(r'(?:href|src)="([^"]*)"', original):
        path, _, fragment = ref.partition("#")
        if path.startswith(src):
            target = (root / unquote(path[len(src):])).resolve()
            if not target.is_relative_to(root) or not target.exists():
                bad.append(f"{page.relative_to(out)}: {ref}")
            elif target.is_dir():
                # GitHub uses tree URLs for directories and blob URLs for files.
                html = html.replace('href="' + ref + '"', 'href="' + ref.replace("/blob/", "/tree/", 1) + '"')
            continue
        if re.match(r"^[a-z][a-z0-9+.-]*:", path):
            continue
        target = (page.parent / unquote(path)).resolve() if path else page
        if (not target.is_relative_to(out) or not target.exists()
                or (fragment and target in anchors and unquote(fragment) not in anchors[target])):
            bad.append(f"{page.relative_to(out)}: {ref}")
    if html != original:
        page.write_text(html)
if bad:
    sys.exit("Broken local links:\n" + "\n".join(bad))

# Refuse unrelated contents before replacing any file. Never follow a
# destination symlink or empty the directory named by the caller.
dest = out.parent
files = [p.relative_to(out) for p in out.rglob("*") if p.is_file()]
def check_destination(directory):
    for entry in directory.iterdir():
        if entry == out:
            continue
        source = out / entry.relative_to(dest)
        if (entry.is_symlink() or not source.exists()
                or entry.is_dir() != source.is_dir() or entry.is_file() != source.is_file()):
            sys.exit(f"Refusing to overwrite unrelated output: {entry}")
        if entry.is_dir():
            check_destination(entry)

check_destination(dest)
if any(p != out for p in dest.iterdir()):
    index = dest / "index.html"
    if not index.is_file() or b"<title>Cylor</title>" not in index.read_bytes():
        sys.exit(f"Use an empty directory or a previous Cylor build: {dest}")
for name in files:
    (dest / name).parent.mkdir(exist_ok=True, parents=True)
    (out / name).replace(dest / name)
print(f"Built {len(files)} files in {dest}")
EOF
