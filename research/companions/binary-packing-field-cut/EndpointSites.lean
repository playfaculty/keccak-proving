import ReaderBudget

/-! Equality in the six-place reader bound at the width-48 endpoint. -/
namespace EndpointSites
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open FrontierReaders FrontierCensus
open SmallCharges46 (SmallSite small)

variable {c : Full 48 81}

private theorem positive (j : SmallSite) : 0<wt (small j) := by
  rcases j with j|u|j
  · change 0<wt (R j); simp
  · change 0<wt Q; simp
  · change 0<wt (Cb j); simp

private theorem one_owner (hyp : Hyp 48 81) {b d : BoundaryBlocks.Block c} {j : SmallSite}
    (hb : factor (small j) b.val) (hd : factor (small j) d.val) : b=d := by
  by_contra ne
  have sep := separate c hyp (by rw [finrank_fin_fun]) (by decide) b.property d.property
    (fun eq => ne (Subtype.ext eq))
  exact (Nat.ne_of_gt (positive j)) (both_zero sep hb hd)

/-- Both necessary width-48 profiles have exactly six readers above the baseline. -/
theorem baseline {p : Row}
    (h : p = ![1,4,8,1,0,0,0,0,0,0,0,0,0] ∨ p = ![0,5,9,0,0,0,0,0,0,0,0,0,0]) :
    total p smallCost=42 := by
  rcases h with rfl|rfl <;> decide +kernel

/-- Each of the six small places belongs to a distinct block earning a reader bonus.
Uniqueness applies to every boundary block, including blocks outside the chosen assignment. -/
theorem owners (hyp : Hyp 48 81) (a : Assignment c) (id : c.bits=LinearMap.id)
    (eq : total (counts a.pool) smallCost=42) :
    ∃ owner : SmallSite ↪ BoundaryBlocks.Block c, ∀ j,
      (owner j ∈ a.pool ∧ allowance smallCost (wt (owner j).val)<(a.readers (owner j)).card) ∧
      ∀ b, factor (small j) b.val ↔ b=owner j := by
  classical
  let base (b : BoundaryBlocks.Block c) := allowance smallCost (wt b.val)
  let bonus (b : BoundaryBlocks.Block c) := base b<(a.readers b).card
  let S := a.pool.filter bonus
  have localBound (b : BoundaryBlocks.Block c) := small_bound hyp (by decide) a id b
  have need {b : BoundaryBlocks.Block c} (h : bonus b) : ∃ j,factor (small j) b.val := by
    by_contra no
    have cap := localBound b
    simp only [mark,no,ite_false,Nat.add_zero] at cap
    exact h.not_ge cap
  have estimate : 48≤42+S.card := by
    have bound (b : BoundaryBlocks.Block c) (_ : b∈a.pool) :
        (a.readers b).card≤allowance smallCost (wt b.val)+mark (bonus b) := by
      by_cases h : bonus b
      · have cap := localBound b
        rw [show mark (bonus b)=1 by simp [mark,h]]
        exact cap.trans (Nat.add_le_add_left (by unfold mark; split <;> decide) _)
      · simpa only [mark,h,ite_false,Nat.add_zero] using le_of_not_gt h
    have s := Finset.sum_le_sum bound
    rwa [←a.covers,Finset.sum_add_distrib,sum_allowance,eq,mark_sum] at s
  choose f hit using fun b : S => need (Finset.mem_filter.mp b.property).2
  have inj : Function.Injective f := fun b d w => Subtype.ext (one_owner hyp (hit b) (w ▸ hit d))
  have six : Fintype.card SmallSite=6 := by decide
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,six] at le
  let e : S ≃ SmallSite := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨inj, by rw [Fintype.card_coe,six]; omega⟩)
  refine ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
  intro j
  have h : factor (small j) (e.symm j).val.val := by
    have v := hit (e.symm j)
    change factor (small (e (e.symm j))) (e.symm j).val.val at v
    simpa using v
  exact ⟨Finset.mem_filter.mp (e.symm j).property,fun b =>
    ⟨fun hb => one_owner hyp hb h,fun he => he ▸ h⟩⟩

/-- A boundary block can contain at most one distinct small place. Every weight-five
block is one of the six designated quintics and avoids all six small places. -/
theorem restrictions (hyp : Hyp 48 81) (a : Assignment c) (id : c.bits=LinearMap.id)
    (eq : total (counts a.pool) smallCost=42) :
    (∀ (b : BoundaryBlocks.Block c) (i j : SmallSite),
      factor (small i) b.val → factor (small j) b.val → i=j) ∧
    (∀ b : BoundaryBlocks.Block c, wt b.val=5 →
      (∀ j,¬factor (small j) b.val) ∧ ∃ h : Fin 6,b.val=H h) := by
  obtain ⟨owner,law⟩ := owners hyp a id eq
  constructor
  · intro b i j hi hj
    have left := ((law i).2 b).1 hi
    have right := ((law j).2 b).1 hj
    exact owner.injective (left.symm.trans right)
  · intro b w
    have no (j : SmallSite) (h : factor (small j) b.val) : False := by
      have he := ((law j).2 b).1 h
      have cost := (law j).1.2
      rw [←he,w,show 5=weight (1:Fin 13) by decide,at_weight] at cost
      change 3<(a.readers b).card at cost
      have cap := BoundaryReaders.price c id b (a.readers b) (a.uses b)
      have fee := b.property.1.2.2
      omega
    refine ⟨no,?_⟩
    rcases high_cover b.val w with ⟨r,h⟩|⟨_,h,_⟩|good
    · exact (no (Sum.inl r) h).elim
    · exact (no (Sum.inr (Sum.inl ())) h).elim
    · exact good

/-- Every boundary block avoids at least two of the three rational places. -/
theorem two_missing (hyp : Hyp 48 81) (a : Assignment c) (id : c.bits=LinearMap.id)
    (eq : total (counts a.pool) smallCost=42) (b : BoundaryBlocks.Block c) :
    ∃ r s : Fin 3,r≠s ∧ ¬factor (R r) b.val ∧ ¬factor (R s) b.val := by
  have unique (r s : Fin 3) (hr : factor (R r) b.val) (hs : factor (R s) b.val) : r=s :=
    Sum.inl.inj ((restrictions hyp a id eq).1 b (Sum.inl r) (Sum.inl s) hr hs)
  by_cases zero : factor (R 0) b.val
  · exact ⟨1,2,by decide,fun h => (by decide : (0:Fin 3)≠1) (unique _ _ zero h),
      fun h => (by decide : (0:Fin 3)≠2) (unique _ _ zero h)⟩
  by_cases one : factor (R 1) b.val
  · exact ⟨0,2,by decide,zero,fun h => (by decide : (1:Fin 3)≠2) (unique _ _ one h)⟩
  · exact ⟨0,1,by decide,zero,one⟩

#print axioms restrictions
#print axioms two_missing
end
end EndpointSites
