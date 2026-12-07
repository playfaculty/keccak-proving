import ReaderBudget
/-! The shortening and mirror inequalities of the width-46 companion hold for arbitrary
boundary parameters. Here they are applied to the integer profile of the candidate endpoints. -/
namespace FrontierRelations
noncomputable section

open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles FrontierCensus
variable {k n : ℕ} {c : Full k n}

private theorem test (c : Full k n) (hyp : Hyp k n) (limit : k≤61) (eq : FrontierCensus.width k=n+1) (I : Finset (BoundaryBlocks.Block c)) :
    let w := ∑ b∈I,wt b.val
    let h := ∑ b∈I,fee c b.val
    Pass k w h := by
  classical
  have dim : finrank F (V k)=k := finrank_fin_fun ..
  have line := hyp.line
  dsimp only
  obtain ⟨p,weight,_,div⟩ := product c hyp dim limit I
  obtain ⟨S,cs,inc⟩ := AwayCounts.family (U:=V k) I (fun b => space c b.val)
  change codim S≤∑ b∈I,fee c b.val at cs
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F (V k) at ds
  have force (x : V k) (hx : x∈S) (nz : (c.enc x:P)≠0) : factor p (lift (c.enc x:P) n nz) :=
    div _ (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
  unfold Pass
  rw [eq]
  constructor
  · intro low
    have wp : wt p≤n := by omega
    have embed : S≤space c p := by
      intro x hx
      by_cases nx : (c.enc x:P)=0
      · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext nx
        rw [x0]; exact Submodule.zero_mem _
      have f := force x hx nx
      apply (mem_space c p wp x).2
      have d := memD.mp (c.enc x).property
      exact ⟨f.1,by have ex := f.2; change p.e≤n-(c.enc x:P).natDegree at ex; omega⟩
    have le := Submodule.finrank_mono embed
    have child := pack_after_cut c p.p p.nz (wt p)
    change Pack (finrank F (space c p)) (n-wt p+1) at child
    have a := input_width child
    have b := slim_rate _ _ child
    have below := Submodule.finrank_le (space c p)
    have drop (positive : 0<wt p) : finrank F (space c p)<k := by
      by_contra! ge
      have eq : finrank F (space c p)=k := by omega
      rw [eq] at child
      have minWidth := hyp.minimal _ child
      omega
    refine ⟨by omega,by omega,?_,?_⟩
    · intro pos
      have best := hyp.earlier _ _ (drop (by omega)) child
      omega
    · intro hfee
      by_cases small : finrank F (space c p)≤33
      · have best := Tight55.previous small child
        omega
      · by_cases positive : 0<wt p
        · have best := hyp.earlier _ _ (drop positive) child
          omega
        · omega
  · intro high
    have van : S=⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply (Submodule.mem_bot F).mpr
      apply c.enc_inj
      rw [map_zero]
      apply Subtype.ext
      by_contra nz
      have lim := factor_wt (force x hx nz)
      rw [wt_lift _ (c.enc x).property] at lim
      omega
    rw [van,finrank_bot] at ds
    rw [van] at cs
    omega

theorem cut (hyp : Hyp k n) (limit : k≤61) (eq : FrontierCensus.width k=n+1)
    (I : Finset (Block c)) (p : Row) (fit : Fits p (counts I)) :
    Pass k (total p weight) (total p CountProfiles.cost) := by
  obtain ⟨J,_,h⟩ := realize I p fit
  simpa only [weight_sum h,cost_sum h] using test c hyp limit eq J

theorem pair (hyp : Hyp k n) (limit : k≤61) (eq : FrontierCensus.width k=n+1)
    (I : Finset (Block c)) (p q : Row) (r : ℕ) (fit : Fits p (counts I)) (inner : Fits q p)
    (dim : Dim k p r) (cap : Compatible k (total p weight) q) : total q (zeros r)<2^r := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have pair (a) (ha : a∈T) (b) (hb : b∈T) (diff : a≠b) :
      (∑ x∈J,wt x.val)≤n+1+wt a.val+wt b.val := by
    obtain ⟨i,pi,wi⟩ := tr.covered a ha
    obtain ⟨j,pj,wj⟩ := tr.covered b hb
    have distinctCount (eq : i=j) : 2≤q i := by
      subst j
      rw [←tr.numbers i]
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,wi⟩,b,Finset.mem_filter.mpr ⟨hb,wj⟩,diff⟩
    rw [weight_sum jr,wi,wj]
    rw [←eq]; exact cap i j pi pj distinctCount
  have size : n+1-k+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact eq ▸ dim.2
  have bound := FullInterpolation.count c hyp (by rw [finrank_fin_fun]) limit r J T sub size pair
  have sum := tr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)) (fun i => 2^(r-(i.val+1))-1) (by
    intro i t _ w
    have twice := t.property.1.2.2
    unfold weight at w
    have dim : wt t.val-fee c t.val=i.val+1 := by omega
    rw [dim])
  rw [sum] at bound
  change total q (fun i => 2^(r-(i.val+1))-1)<2^r
  omega


theorem weighted (hyp : Hyp k n) (limit : k≤61) (eq : FrontierCensus.width k=n+1)
    (I : Finset (Block c)) (p : Row) (r : ℕ) (fit : Fits p (counts I)) (dim : Dim k p r) :
    total p (fun i => weight i*zeros r i)≤(2^r-1)*(total p weight-(FrontierCensus.width k+1)) := by
  obtain ⟨J,_,jr⟩ := realize I p fit
  have size : n+1-k+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact eq ▸ dim.2
  have bound := WeightedPlaceZeros.count c hyp (by rw [finrank_fin_fun]) limit J r size
  have sum := jr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)*wt t.val)
    (fun i => weight i * zeros r i) (by
      intro i b _ wb
      have h := b.property.1.2.2
      have d : wt b.val-fee c b.val=loss i := by unfold loss; unfold weight at wb; omega
      rw [d,wb,Nat.mul_comm]; rfl)
  rw [sum,weight_sum jr] at bound
  simpa only [eq,Nat.add_assoc] using bound

#print axioms cut
#print axioms weighted
#print axioms pair
end
end FrontierRelations
