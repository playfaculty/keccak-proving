import OriginalPacking47
import EndpointGeometry

/-! Optimal widths at 47 and 48 channels and the induced lower bound at 64. -/
namespace BinaryPackingFrontier
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

/-- No shared encoder for 48 independent product channels fits in 82 coefficients. -/
theorem absent48 : ¬Pack 48 82 := by
  intro pack
  obtain ⟨c,id,a,row⟩ := OriginalPacking47.last48 pack
  exact EndpointGeometry.infeasible (BinaryPackingEndpoints.boundary48 OriginalPacking47.absent) a id row

/-- In the track's original ordinary-product model the minima at 47 and 48 are attained.
At 64 every shared encoder needs at least 111 coefficients, and width 115 is attainable. -/
theorem bounds :
    (∀ d, PolyRMFE 47 d ↔ 81 ≤ d) ∧ (∀ d, PolyRMFE 48 d ↔ 83 ≤ d) ∧
    (∀ d, PolyRMFE 64 d → 111 ≤ d) ∧ PolyRMFE 64 115 :=
  BinaryPackingEndpoints.transfer OriginalPacking47.absent absent48

#print axioms bounds
end BinaryPackingFrontier
