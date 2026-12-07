#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
prior=$(cd "${1:?Pass the width-46 companion build directory}" && pwd)
out=${2:?Pass an output directory}
mkdir -p "$out"
out=$(cd "$out" && pwd)
test -f "$prior/OriginalWidth46.olean"
test -f "$prior/PackingFrontierApplications.olean"
bash "$here/certificate/replay.sh" "$prior" "$out/certificate"
export LEAN_PATH="$out:$out/certificate:$prior:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
cd "$out"
for mod in FieldCut FieldGroups FourLanes FourResidues CleanFrontier EndpointBridge ReaderBudget RelationBudget LiftBudget OriginalPacking47 ProjectiveNumerator SmallProfiles EndpointSites EndpointGeometry OriginalPacking48; do
  cp "$here/$mod.lean" .
  lean --trust=0 -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
