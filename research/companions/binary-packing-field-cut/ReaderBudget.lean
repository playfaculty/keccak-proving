import CleanFrontier
import FrontierModel
import PackingFrontierApplications

/-! Reader and relation bounds for the two candidate endpoint widths.
The assignment, shortening and mirror proofs generalize the width-46 proofs by
sofakingdom82 in PackingWidth46Counts. The clean-modulus bound supplies the new
reader allowance at weights 23, 25 and 27. -/
namespace FrontierReaders
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open FrontierCensus
open NonicFactors (Clear)
variable {k n : ℕ} {c : Full k n}

structure Assignment (c : Full k n) where
  pool : Finset (BoundaryBlocks.Block c)
  readers : BoundaryBlocks.Block c → Finset (Fin k)
  covers : k=∑ b∈pool,(readers b).card
  uses : ∀ b,∀ i∈readers b,Uses c i b

theorem exists_assignment (hyp : Hyp k n) (pos : 0<k) (id : c.bits=LinearMap.id) : Nonempty (Assignment c) := by
  classical
  choose pick use using BoundaryReaders.locate c hyp pos id
  let I := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter fun i => pick i=b
  exact ⟨⟨I,bits,by simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using
    Finset.card_eq_sum_card_image pick Finset.univ,fun b i hi => (Finset.mem_filter.mp hi).2 ▸ use i⟩⟩

def allowance (p : Row) (w : ℕ) : ℕ := ∑ i, if w=weight i then p i else 0

theorem at_weight (p : Row) (i : Fin 13) : allowance p (weight i)=p i := by
  have injective : Function.Injective (weight : Fin 13→ℕ) := fun i j h => by apply Fin.ext; unfold weight at h; omega
  simp [allowance,injective.eq_iff]

@[simp] theorem at_one (p : Row) : allowance p 1=0 := by
  apply Finset.sum_eq_zero
  intro i _
  have ne : 1≠weight (s:=13) i := by unfold weight; omega
  simp [ne]

theorem sum_allowance (I : Finset (BoundaryBlocks.Block c)) (p : Row) :
    (∑ b∈I,allowance p (wt b.val))=total (counts I) p := by
  classical
  unfold allowance total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ b∈I, if wt b.val=weight i then p i else 0)=(classSet c I (weight i)).card*p i
  rw [←Finset.sum_filter]
  simp [classSet]

theorem budget (hyp : Hyp k n) (limit : k≤61) (a : Assignment c) {ι : Type} [Fintype ι] (site : ι→Divisor)
    (pos : ∀ j,0<wt (site j)) (p : Row)
    (localBound : ∀ b∈a.pool, (a.readers b).card≤allowance p (wt b.val)+mark (∃ j,factor (site j) b.val)) :
    k≤total (counts a.pool) p+Fintype.card ι := by
  classical
  let marked := a.pool.filter fun b => ∃ j,factor (site j) b.val
  have cap := BoundarySlots.slots hyp limit marked site pos
    (fun b hb => (Finset.mem_filter.mp hb).2)
  have estimate := Finset.sum_le_sum localBound
  rw [←a.covers,Finset.sum_add_distrib,sum_allowance,mark_sum] at estimate
  change k≤total (counts a.pool) p+marked.card at estimate
  omega

theorem weights (hyp : Hyp k n) (limit : k≤48) (b : BoundaryBlocks.Block c) : wt b.val=1 ∨ ∃ i : Fin 13,wt b.val=weight i := by
  have p := b.property.1.1
  have eq := b.property.1.2.2
  have small := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  by_cases one : wt b.val=1
  · exact Or.inl one
  · refine Or.inr ⟨⟨fee c b.val-2,by omega⟩,?_⟩
    unfold weight; dsimp; omega


/-- A width-47 code has no weight-27 block. -/
theorem top (hyp : Hyp k n) (I : Finset (BoundaryBlocks.Block c)) (eq : k=47) :
    counts (s:=13) I 12=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  have w : wt b.val=27 := (Finset.mem_filter.mp hb).2
  have bound := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  omega

private def price (extra : Bool) (i : Fin 13) := loss i + if extra && i==12 then 1 else 0

private theorem sum_price (x : Row) (extra : Bool) :
    total x (price extra)=total x loss + if extra then x 12 else 0 := by
  classical
  unfold total price
  simp only [Nat.mul_add,Finset.sum_add_distrib]
  cases extra <;> simp

/-- Eleven disjoint small places can supply the excess above the half-degree fee.
A weight-27 block can also use the quadratic when fewer than ten quintics occur. -/
theorem marked (hyp : Hyp k n) (limit : k≤48) (a : Assignment c) (id : c.bits=LinearMap.id) :
    k≤11+total (counts a.pool) loss + (if counts (s:=13) a.pool 1<10 then counts (s:=13) a.pool 12 else 0) := by
  classical
  let x : Row := counts a.pool
  let extra := decide (x 1<10)
  have ten : x 1≤10 := (BoundarySlots.limits hyp (by omega) a.pool).2.1
  have paid := budget hyp (by omega) a place place_positive (price extra) (by
    intro b _
    have max := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    rcases weights hyp limit b with w|⟨i,w⟩
    · have hit := BoundarySlots.lowSlot b.val (Or.inl w)
      rw [w,at_one,show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
      omega
    · rw [w,at_weight]
      have weight_eq : wt b.val=2*i.val+3 := w
      by_cases cl : Clear b.val
      · by_cases exempt : extra && i==12
        · simp [price,loss,exempt]; omega
        · have free (large : wt b.val=27) : ¬Q.p∣b.val.p := by
            have idx : i=(12:Fin 13) := Fin.ext (by omega)
            have eq : x 1=10 := by
              by_contra! ne
              have less : x 1<10 := by omega
              simp [extra,less,idx] at exempt
            exact TenQuintics23.free_quadratic hyp (by omega) a.pool eq b (by omega)
          have capacity := CleanFrontier.block cl (by omega) (by have := i.isLt; omega) free
            (BoundaryReaders.residue c id b cl _ (a.uses b) _ le_rfl)
          simp [price,loss,exempt]; omega
      · have hit : ∃ j,factor (place j) b.val := by unfold Clear at cl; push Not at cl; exact cl
        rw [show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
        unfold price loss; omega)
  simp only [Slot,Fintype.card_sum,Fintype.card_fin,sum_price] at paid
  change k≤11+total x loss+(if x 1<10 then x 12 else 0)
  by_cases h : x 1<10 <;> simpa [extra,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,x] using paid

private theorem charge {k p : ℕ} (cap : k≤p+1) (S : Prop) (need : p<k → S) : k≤p+mark S := by
  classical
  by_cases yes : S
  · simpa [mark,yes] using cap
  · simp [mark,yes]; by_contra! h; exact yes (need h)

theorem seven_marked (a : Assignment c) (id : c.bits=LinearMap.id) {b : BoundaryBlocks.Block c}
    (w : wt b.val=7) (full : 3<(a.readers b).card) : ¬Clear b.val := by
  intro cl
  exact Width53.no_seven w cl (BoundaryReaders.residue c id b cl (a.readers b) (a.uses b) 4 (by omega))


/-- A block earns at most one reader above its small-place allowance, and only if it uses a small place. -/
theorem small_bound (hyp : Hyp k n) (limit : k≤48) (a : Assignment c) (id : c.bits=LinearMap.id)
    (b : BoundaryBlocks.Block c) : (a.readers b).card≤allowance smallCost (wt b.val)+
      mark (∃ j,factor (SmallCharges46.small j) b.val) := by
  have le := BoundaryReaders.price c id b (a.readers b) (a.uses b)
  have fee := b.property.1.2.2
  rcases weights hyp limit b with w|⟨i,w⟩
  · rw [w,at_one]
    apply charge (by omega)
    intro _
    obtain ⟨r,hr⟩ := is_rational b.val w
    exact ⟨Sum.inl r,by change factor (R r) b.val; rw [hr]; exact factor_self _⟩
  · rw [w,at_weight]
    have wi : wt b.val=2*i.val+3 := w
    by_cases cubic : i.val=0
    · have degree : wt b.val=3 := by omega
      simp only [smallCost,CountProfiles.cost,cubic,true_or,ite_true]
      apply charge (by omega)
      intro _
      rcases rational_or_cubic b.val degree with ⟨j,h⟩|⟨j,h⟩
      · exact ⟨Sum.inl j,h⟩
      · exact ⟨Sum.inr (Sum.inr j),by change factor (Cb j) b.val; rw [h]; exact factor_self _⟩
    by_cases septic : i.val=2
    · have degree : wt b.val=7 := by omega
      simp only [smallCost,CountProfiles.cost,septic,or_true,ite_true]
      apply charge (by omega)
      intro full
      rcases (LowSepticPlaces44.seven degree (seven_marked a id degree full)).1 with ⟨j,h⟩|h|⟨j,h⟩
      · exact ⟨Sum.inl j,h⟩
      · exact ⟨Sum.inr (Sum.inl ()),h⟩
      · exact ⟨Sum.inr (Sum.inr j),h⟩
    · simp [smallCost,CountProfiles.cost,cubic,septic]; omega

/-- The three rational places, the quadratic and two cubics pay all cubic, septic
and weight-one reader bonuses. -/
theorem small (hyp : Hyp k n) (limit : k≤48) (a : Assignment c) (id : c.bits=LinearMap.id) :
    k≤6+total (counts a.pool) smallCost := by
  have result := budget hyp (by omega) a SmallCharges46.small (by
    rintro (i|u|j)
    · change 0<wt (R i); simp
    · change 0<wt Q; simp
    · change 0<wt (Cb j); simp) smallCost (fun b _ => small_bound hyp limit a id b)
  simpa only [SmallCharges46.SmallSite,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,
    Nat.add_comm] using result

#print axioms marked
#print axioms small
end
end FrontierReaders
