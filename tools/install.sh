#!/usr/bin/env bash
# Workspace-local build for Linux x86-64 / Ubuntu 24.04.
set -euo pipefail
kit=$(cd -- "$(dirname -- "$0")/.." && pwd)
root=$(dirname -- "$kit")
localdir=$root/.local
dist=$localdir/dist
mkdir -p "$dist" "$localdir/bin"
source "$kit/env.sh"

fetch() {
  local file=$1 expected=$2 url=$3
  if [[ ! -f $file ]]; then
    curl --fail --location --silent --show-error --retry 3 "$url" -o "$file.part"
    mv "$file.part" "$file"
  fi
  echo "$expected  $file" | sha256sum -c -
}
cd "$root"
if [[ ! -f $INFORMATH_ROOT/autoformalize/scripts/build-informal.py ]]; then
  echo "Place the pinned Informath checkout at $INFORMATH_ROOT. See README.md." >&2
  exit 1
fi
if ! command -v metamath >/dev/null; then
  if [[ ! -d metamath/src && -f metamath.tar.gz ]]; then
    echo '047ce9519aecee5af375f8c04531060fed06e1c6cb58281d41772ab4cebc4d58  metamath.tar.gz' | sha256sum -c -
    tar xzf metamath.tar.gz
  fi
  if [[ ! -d metamath/src ]]; then
    echo "Install the Metamath executable on PATH or place the workspace metamath.tar.gz in $root." >&2
    exit 1
  fi
  gcc -O2 -DINLINE=inline metamath/src/m*.c -o "$localdir/bin/metamath"
fi
fetch "$dist/mmj2.jar" 1c6da0a935e15c63ab5f98e88614dfe7bb85c87835c874c509d0ab6f32e89ca0 https://github.com/digama0/mmj2/releases/download/v2.5.2/mmj2.jar
fetch "$dist/tex-svg-full.js" a4354ff94fd868aea0cc6eaaa79a57fda0588646fc46ee3700a349ee0a11cbe6 https://cdn.jsdelivr.net/npm/mathjax@3.2.2/es5/tex-svg-full.js
fetch "$dist/stack.tgz" b6df9168d471d917d955ee80553562ca2b0b3b1aa61cd1256199406c2d8c4eb4 https://github.com/commercialhaskell/stack/releases/download/v3.7.1/stack-3.7.1-linux-x86_64.tar.gz
tar xzf "$dist/stack.tgz" --strip-components=1 -C "$localdir/bin" --wildcards '*/stack'
fetch "$dist/gf-3.12-ubuntu-24.04.deb" 17aa5452b713f1e00a0755a1bad998a926acbffb96eefde2c3800ca72536b4d8 https://github.com/GrammaticalFramework/gf-core/releases/download/release-3.12/gf-3.12-ubuntu-24.04.deb
fetch "$dist/gf-rgl-20260403.zip" a1a9424e59e3adf73b34647f51c036a03040c9cd002ce77d7d55452006250eeb https://github.com/GrammaticalFramework/gf-rgl/releases/download/20260403/gf-rgl-20260403.zip
mkdir -p "$localdir/gf"
dpkg-deb -x "$dist/gf-3.12-ubuntu-24.04.deb" "$localdir/gf"
unzip -oq "$dist/gf-rgl-20260403.zip" -d "$localdir/gf"
fetch "$localdir/bin/bnfc" c6ae0b3fd8c6d8a710418584afb98f4789e1bc5348dbd3144f9e15d71497b4ed https://github.com/BNFC/bnfc/releases/download/v2.9.6.3/bnfc-2.9.6.3-linux.binary
chmod +x "$localdir/bin/bnfc"
fetch "$dist/alex_3.4.0.1-1_amd64.deb" d5912220a3213583c1be1de3c898e7e501e317e69164fa47eaf6ad576f13630e https://archive.ubuntu.com/ubuntu/pool/universe/a/alex/alex_3.4.0.1-1_amd64.deb
fetch "$dist/happy_1.20.1.1-1_amd64.deb" e8386e8d685428421833120d420debc6b12c76c4aa383f178309025cfa42562d https://archive.ubuntu.com/ubuntu/pool/universe/h/happy/happy_1.20.1.1-1_amd64.deb
for deb in "$dist/alex_3.4.0.1-1_amd64.deb" "$dist/happy_1.20.1.1-1_amd64.deb"; do
  dpkg-deb -x "$deb" "$localdir/parser-tools"
done
fetch "$dist/libtinfo5_6.3-2ubuntu0.3_amd64.deb" 4df4288404108f1a156d014e8764a064e977e34e6d44931ab60451694c03c90d https://archive.ubuntu.com/ubuntu/pool/universe/n/ncurses/libtinfo5_6.3-2ubuntu0.3_amd64.deb
dpkg-deb -x "$dist/libtinfo5_6.3-2ubuntu0.3_amd64.deb" "$localdir/compat"
cd "$INFORMATH_ROOT/src/typetheory"
for lang in Dedukti Agda Lean Rocq; do
  bnfc -m -p "$lang" --haskell-gadt "$lang.bnf"
  alex --template="$localdir/parser-tools/usr/share/alex" "$lang/Lex$lang.x"
  happy --template="$localdir/parser-tools/usr/share/happy" -gca "$lang/Par$lang.y"
done
cd "$INFORMATH_ROOT"
make english_grammar
stack --work-dir .stack-work-optimized --jobs 2 --local-bin-path "$localdir/bin" install --ghc-options=-O2
