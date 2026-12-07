#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
deps=$(cd "${1:?Pass the directory containing the compiled width-46 companion}" && pwd)
work=${2:?Pass an output directory for generated Lean and compiled files}
mkdir -p "$work"
work=$(cd "$work" && pwd)
test -f "$deps/PackingWidth42.olean"
export LEAN_PATH="$work:$deps:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
cp "$here"/{FrontierModel,FrontierCheck,SmallEndpoints,FinalFrontier}.lean "$work/"
cd "$work"
compile() {
  local name=$1
  lean --trust=0 -j1 -o "$name.olean" "$name.lean"
}
compile FrontierModel
compile FrontierCheck
for k in 47 48; do
  python3 "$here/make_data.py" "$k"
  python3 "$here/render.py" "$k"
  for src in W"$k"B[0-9]*.lean; do compile "${src%.lean}"; done
  compile "W${k}Data"
  compile "W${k}Boxes"
done
compile SmallEndpoints
compile FinalFrontier
