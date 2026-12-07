# Arithmetic coverage at 47 and 48 channels

`FrontierCensus.none47` proves that no multiplicity vector satisfies the stated arithmetic conditions at width 80. At width 82, `admissible48_iff` proves the arithmetic conditions hold exactly for multiplicities `(1,4,8,1,0,…)` and `(0,5,9,0,…)`, indexed by the odd weights from 3 through 27. `two48` exposes the forward implication with literal vectors.

`FrontierModel.lean` defines the admissibility hypotheses in the companion's `CountProfiles.Profile 13` representation. They apply shortening, weighted zero counts, pairwise disjoint kernels and the finite-lift hyperplane bound to arbitrary subprofiles. The two global marked-place budgets account for unit blocks. `SmallEndpoints.lean` verifies all conditions for both width-82 rows. Positive relation dimensions on their subprofiles are at most three.

The finite checker combines boxes in the thirteen integer coordinates. Every terminal box either misses a reader/place budget, contains an explicit subprofile contradicting one of the hypotheses, or consists of one specified endpoint. `FrontierCheck.lean` proves the resulting cover is exhaustive. The Python search emits arithmetic witnesses and Lean proof terms. Lean checks each witness inequality, each split, and the pure-class upper bounds used at the root. Width 80 uses 904 different witnesses and 8,675 nodes. Width 82 uses 1,244 and 11,795.

Use Lean 4.36, its pinned mathlib dependency search path, and the compiled width-46 companion. From any directory, run the following with its `PackingWidth42.olean` directory as the first argument and a fresh scratch directory as the second. Compilation uses one Lean worker and `--trust=0`.

    bash replay.sh /path/to/width-46/oleans /tmp/reader-profile-replay

The final module prints the axiom closure of all three conclusions. The source-to-reader and field/jet implications are separate parts of the endpoint argument.
