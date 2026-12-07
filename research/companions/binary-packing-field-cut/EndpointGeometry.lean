import SmallProfiles
import EndpointSites
import FrontierCheck

namespace EndpointGeometry
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity BoundaryReaders BoundaryCuts BoundarySlots
open NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelationDrop
open ProjectiveQuinticBound MirrorChecks FrontierReaders FrontierCensus CountProfiles

variable {c : Full 48 81}

private theorem indices (J : Finset (Block c)) (w m : ℕ)
    (card : (classSet c J w).card=m) :
    ∃ e : Fin m ↪ J, ∀i, wt (e i).val.val=w := by
  classical
  let S := classSet c J w
  let equiv : S ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact card)
  let e : S ↪ J := ⟨fun x => ⟨x.val,(Finset.mem_filter.mp x.property).1⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun z : J => z.val) eq)⟩
  exact ⟨equiv.symm.toEmbedding.trans e,fun i => (Finset.mem_filter.mp (equiv.symm i).property).2⟩

/-- Neither of the terminal multiplicity rows permits a reader assignment once its
quintics avoid rational points and its cubic misses at least two of them. -/
theorem excludes (h : Hyp 48 81) (a : Assignment c) (u : Bool) (eq : counts a.pool=endpoint u)
    (five : ∀b∈a.pool,wt b.val=5 → ∀r,¬factor (R r) b.val)
    (three : ∀b∈a.pool,wt b.val=3 → ∃ r s : Fin 3,r≠s ∧ ¬factor (R r) b.val ∧ ¬factor (R s) b.val) :
    False := by
  classical
  obtain ⟨J,subset,jr⟩ := realize a.pool (endpoint u) (fun i => by rw [eq])
  let b (j : J) := j.val.val
  have apart : Pairwise fun i j => Apart (b i) (b j) := fun i j ne =>
    separate c h (by rw [finrank_fin_fun]) (by decide) i.val.property j.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  have small (i : J) : wt (b i)≤81 := i.val.property.1.2.1
  have pos (i : J) : 2≤wt (b i) := by
    obtain ⟨d,_,wd⟩ := jr.covered i.val i.property
    change 2≤wt i.val.val
    rw [wd]; unfold weight; omega
  have weight_eq : (∑ i : J,wt (b i))=88 := by
    change (∑ i : J,wt i.val.val)=_
    rw [Finset.sum_coe_sort J (fun x : Block c => wt x.val),CountProfiles.weight_sum jr]
    cases u <;> decide
  let A (i : J) := localCheck c (b i)
  let H := (range c.enc).dualAnnihilator
  have room : finrank F H+3≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+3≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J,deficit_sum jr]
    cases u <;> decide
  obtain ⟨v,inj,ranks⟩ := SmallRelationPlane.exists_plane b 81 A H
    (fun _ => Submodule.dualAnnihilator_anti le_sup_right) (fun _ => Submodule.dualAnnihilator_anti le_sup_left) room
  have low (i : J) : 2*finrank F (range ((atBlock b i).comp v))+1≤wt (b i) := by
    have cap := ranks i
    have rank : finrank F (A i)=wt (b i)-fee c (b i) := local_rank c _ (small i)
    have fee : 2*fee c (b i) = wt (b i)+1 := by have t:=i.val.property.1.2.2; change 2*fee c i.val.val=wt i.val.val+1; omega
    rw [rank] at cap
    omega
  cases u with
  | true =>
    obtain ⟨q,wq⟩ := indices J 5 5 (jr.numbers 1)
    exact SmallProfileGeometry.five_quintics b apart small pos weight_eq v inj q wq (fun i => by
      have k:=low (q i); have w : wt (b (q i))=5:=wq i; omega) 0 (fun i => five _ (subset (q i).property) (wq i) 0)
  | false =>
    obtain ⟨q,wq⟩ := indices J 5 4 (jr.numbers 1)
    obtain ⟨d,wd⟩ := indices J 3 1 (jr.numbers 0)
    let j := d 0
    have wj : wt (b j)=3 := wd 0
    obtain ⟨r,s,rs,nr,ns⟩ := three _ (subset j.property) wj
    exact SmallProfileGeometry.four_and_cubic b apart small pos weight_eq v inj q wq (fun i => by
      have k:=low (q i); have w : wt (b (q i))=5:=wq i; omega)
      (fun i u => five _ (subset (q i).property) (wq i) u) j wj (by have k:=low j; omega) r s rs nr ns

/-- The six-place budget and relation geometry exclude both terminal count profiles
of the unrestricted 48-channel, width-82 reader assignment. -/
theorem infeasible (h : Hyp 48 81) (a : Assignment c) (id : c.bits=LinearMap.id)
    (row : counts a.pool=endpoint false ∨ counts a.pool=endpoint true) : False := by
  have fee := EndpointSites.baseline row
  have go (u : Bool) (eq : counts a.pool=endpoint u) : False :=
    excludes h a u eq (fun b _ w r => ((EndpointSites.restrictions h a id fee).2 b w).1 (Sum.inl r))
      (fun b _ _ => EndpointSites.two_missing h a id fee b)
  exact row.elim (go false) (go true)

#print axioms excludes
#print axioms infeasible
end
end EndpointGeometry
