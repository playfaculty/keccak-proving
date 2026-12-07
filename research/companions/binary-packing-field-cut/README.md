# Binary product packing at 47, 48 and 64 channels

The minimum input widths for 47 and 48 independent product channels are 81 and 83. For 64 channels, the minimum lies between 111 and 115. Lean checks both exact optima, including their attainment, in the original shared-encoder model from Keccak PR 7. The entry point is `BinaryPackingFrontier.bounds` in [OriginalPacking48.lean](OriginalPacking48.lean).

The proof starts from the exact 46-channel result of sofakingdom82 and its reduction of a hypothetical 64-channel width-110 packing to one of two smaller cases. `FieldCut` constructs a packing in the complementary algebra. `FourLanes` and `FourResidues` exclude critical products of three odd fields and one even field. `CleanFrontier` transfers these bounds to the reader blocks. The arithmetic certificate eliminates every 47-channel profile and leaves two at 48 channels. The projective numerator equivalence in [ProjectiveNumerator.lean](ProjectiveNumerator.lean) includes infinity and repeated factors. [EndpointGeometry.lean](EndpointGeometry.lean) uses it to rule out both survivors. [Width-46 proof and attribution](https://github.com/sofakingdom82/keccak-proving/blob/82d6a328001dde42bffca43488b15ec97df6a4fd/research/companions/packing-width-frontier/width-46.md)

## Replay

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The commands assume the current directory is that Mathlib checkout, with its compiled dependencies available. Set `companion` to the absolute path of this directory. The prior replay verifies the SHA-256 digests of all seven JSON artifacts before elaboration.

```sh
work=$(mktemp -d)
mkdir "$work/inputs"
git init -q "$work/prior"
git -C "$work/prior" fetch -q --depth=1 https://github.com/sofakingdom82/keccak-proving.git 82d6a328001dde42bffca43488b15ec97df6a4fd
git -C "$work/prior" checkout -q --detach FETCH_HEAD
base=https://raw.githubusercontent.com/MuncleUscles/keccak-proving/89b91592fce8023a2c539dee8cb79ec63d610e62/research/artifacts
for name in binary-field-packing-odd-degree-obstruction crt-rmfe-32-53 cubic-reader-capacity-eleven cubic-reader-packing-obstruction linked-polynomial-packing-width-family projective-packing-width-family; do
  curl -fsSL "$base/$name.json" -o "$work/inputs/$name.json"
done
curl -fsSL https://raw.githubusercontent.com/kimpers/keccak-proving/b0b8ab5f0a4dcd381e2453a77ee8b115afef8ce1/research/artifacts/mixed-place-reader-bound.json -o "$work/inputs/mixed-place-reader-bound.json"
prior="$work/prior/research/companions/packing-width-frontier/replay.py"
lake env python3 -I "$prior" --original46 "$work/inputs" "$work/width46"
lake env bash "$companion/replay.sh" "$work/width46" "$work/frontier"
```

The arithmetic generators write candidate certificates. Lean verifies every branch using the public [finite checker](certificate/FrontierCheck.lean). The final `#print axioms` reports `propext`, `Classical.choice` and `Quot.sound`. For a quick independent calculation, `python3 census.py` enumerates the nonunit reader profiles and the 46-channel control.
