# A field cut for shared binary product packing

The maps in `FieldCut.field_cut` encode into a product of an arbitrary binary commutative algebra A and a field K of dimension 2a. If K cannot pack a+1 independent products and the kernel of the encoder projection to A has dimension at least a, the theorem constructs a packing of k−a products in A. `BinaryFieldGroups.collapse` handles three subspaces whose pairwise mixed products fall in the same bounded space.

Use Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run from that Mathlib checkout with the paths pointing to these files.

```sh
lake env lean --trust=0 -DwarningAsError=true /path/to/FieldCut.lean
lake env lean --trust=0 -DwarningAsError=true /path/to/FieldGroups.lean
python3 /path/to/census.py
```

The census exhausts the admissible integer block profiles derived in the accompanying mathematical argument. It checks the older 46-channel control, the 47-channel exclusion and the two surviving 48-channel profiles. The Lean statements cover the general field cut and the subspace lemma.
