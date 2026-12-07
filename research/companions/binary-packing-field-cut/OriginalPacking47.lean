import EndpointBridge
import LiftBudget
import FinalFrontier

/-! Transfer the arithmetic obstructions back to the ordinary-product encoder and decoder. -/
namespace OriginalPacking47
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles
open FrontierCensus FrontierReaders OriginalTrack.Packing32

/-- A reader assignment on either candidate boundary yields every hypothesis of the integer census. -/
theorem admissible {k n : ℕ} {c : Full k n} (hyp : Hyp k n) (limit : k≤48)
    (eq : FrontierCensus.width k=n+1) (id : c.bits=LinearMap.id) (a : Assignment c) :
    Admissible k (counts a.pool) := by
  have lim : k≤61 := by omega
  have slots := BoundarySlots.limits hyp lim a.pool
  exact ⟨slots.1,slots.2.1,slots.2.2,FrontierReaders.top hyp a.pool,
    marked hyp limit a id,small hyp limit a id,FrontierRelations.cut hyp lim eq a.pool,
    FrontierRelations.weighted hyp lim eq a.pool,FrontierRelations.pair hyp lim eq a.pool,
    FrontierLift.lift hyp lim eq a.pool⟩

theorem absent : ¬Pack 47 80 := by
  intro pack
  have h := BinaryPackingEndpoints.boundary47
  obtain ⟨c,id⟩ := standard (k:=47) (n:=79) pack
  obtain ⟨a⟩ := exists_assignment h (by decide) id
  exact none47 _ (admissible h (by decide) (by decide) id a)

/-- The unrestricted 47-channel coefficient width is exactly 81. -/
theorem optimal (d : ℕ) : PolyRMFE 47 d ↔ 81≤d := BinaryPackingEndpoints.optimum absent (BinaryPackingEndpoints.attained 47 (by decide) (by decide)) d

/-- An encoder at the remaining width-82 candidate forces one of precisely two nonunit profiles. -/
theorem last48 (pack : Pack 48 82) :
    ∃ (c : Full 48 81) (_ : c.bits=LinearMap.id) (a : Assignment c),
      counts a.pool=endpoint false ∨ counts a.pool=endpoint true := by
  have h := BinaryPackingEndpoints.boundary48 absent
  obtain ⟨c,id⟩ := standard (k:=48) (n:=81) pack
  obtain ⟨a⟩ := exists_assignment h (by decide) id
  exact ⟨c,id,a,(admissible48_iff _).mp (admissible h (by decide) (by decide) id a)⟩

#print axioms optimal
#print axioms last48
end OriginalPacking47
