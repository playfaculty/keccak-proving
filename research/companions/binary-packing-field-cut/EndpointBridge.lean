import OriginalWidth46
import PackingFrontierApplications

/-! Endpoint hypotheses and transfer to the original ordinary-product packing model.
The reduction and attained widths come from the pinned width-46 companion. -/
namespace BinaryPackingEndpoints
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction BoundaryBlocks OriginalTrack.Packing32

private theorem model (k d : ℕ) : PolyRMFE k d ↔ Pack k d :=
  (bundled_iff k d).symm.trans (TrackWidth32.model k d)

private theorem prior (k d : ℕ) (large : 46 ≤ k) (packing : Pack k d) : 7*k ≤ 4*d+9 :=
  OriginalWidth46.rate k d large ((model k d).2 packing)

/-- The old rate supplies minimality at 47, and exactness at 46 supplies the last earlier case. -/
theorem boundary47 : Hyp 47 79 where
  line := by decide
  minimal d p := by have h := prior 47 d (by decide) p; omega
  earlier j d smaller p := by
    by_cases h : j < 46
    · exact Boundary46.boundary.earlier j d h p
    · obtain rfl : j = 46 := by omega
      have h := (OriginalWidth46.exact46 d).1 ((model 46 d).2 p)
      omega

/-- Excluding the width-80 endpoint supplies the last earlier case for 48. -/
theorem boundary48 (absent : ¬Pack 47 80) : Hyp 48 81 where
  line := by decide
  minimal d p := by have h := prior 48 d (by decide) p; omega
  earlier j d smaller p := by
    by_cases h : j < 47
    · exact boundary47.earlier j d h p
    · obtain rfl : j = 47 := by omega
      by_contra! fail
      exact absent (IndependentFrontier.widen p (by omega))

theorem attained (k : ℕ) (lo : 34 ≤ k) (hi : k ≤ 64) : Pack k (2*k-13) := by
  obtain ⟨e,p,ae,ap,deg,prod⟩ := WideFamily.upper k lo hi
  exact ⟨e,p,⟨ae,deg,prod⟩,ap⟩

theorem optimum {k w : ℕ} (absent : ¬Pack k w) (upper : Pack k (w+1)) (d : ℕ) :
    PolyRMFE k d ↔ w+1 ≤ d := by
  rw [model]
  constructor
  · intro p
    by_contra! smaller
    exact absent (IndependentFrontier.widen p (by omega))
  · exact IndependentFrontier.widen upper

/-- The two endpoint obstructions in the companion's model imply both exact widths and
the 64-channel input-width bound in the track's original model. -/
theorem transfer (a47 : ¬Pack 47 80) (a48 : ¬Pack 48 82) :
    (∀ d, PolyRMFE 47 d ↔ 81 ≤ d) ∧ (∀ d, PolyRMFE 48 d ↔ 83 ≤ d) ∧
    (∀ d, PolyRMFE 64 d → 111 ≤ d) ∧ PolyRMFE 64 115 := by
  refine ⟨optimum a47 (attained 47 (by decide) (by decide)),
    optimum a48 (attained 48 (by decide) (by decide)), ?_,
    (model 64 115).2 (attained 64 (by decide) (by decide))⟩
  intro d packing
  by_contra! smaller
  have w := IndependentFrontier.widen ((model 64 d).1 packing) (show d ≤ 110 by omega)
  exact (Width110Reduction.remaining w).elim a47 a48

#print axioms boundary48
#print axioms transfer
end BinaryPackingEndpoints
