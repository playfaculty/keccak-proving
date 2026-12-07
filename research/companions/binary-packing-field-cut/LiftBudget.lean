import RelationBudget

/-! Liftable-relation bounds. The plane embedding generalizes the width-46 companion's SmallRelationPlane.exists_plane to arbitrary dimension. -/
namespace FrontierLift
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
open ProjectiveQuinticBound MirrorChecks
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (n : ℕ)
variable (A : ι→Submodule F (Module.Dual F (D n))) (H : Submodule F (Module.Dual F (D n)))
variable (allowed : ∀ i,A i≤Local n (b i)) (ambient : ∀ i,A i≤H)

include allowed ambient in
private theorem plane (r : ℕ) (room : finrank F H+r≤∑ i,finrank F (A i)) :
    ∃ v : (Fin r→F)→ₗ[F] Relations b n,Function.Injective v ∧
      ∀ i,finrank F (range ((atBlock b i).comp v))≤finrank F (A i) := by
  classical
  let L := sumIn A H ambient
  let T := ker L
  let : AddCommGroup T := Submodule.addCommGroup (R:=F) (M:=((i : ι)→A i)) T
  let : FiniteDimensional F T := FiniteDimensional.finiteDimensional_submodule
    (K:=F) (V:=((i : ι)→A i)) T
  let (i : ι) : Module.Free F (A i) := Module.Free.of_divisionRing F (A i)
  have rk := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=((i : ι)→A i)) (V₂:=↥H) L
  have cap := Submodule.finrank_le (range L)
  rw [finrank_pi_fintype] at rk
  have enough : r≤finrank F T := by change r≤finrank F (ker L); omega
  let emb := Fin.castLEEmb enough
  let e := (Module.finBasis F T).equivFun
  let basis := e.symm.toLinearMap.comp (BoundaryReaders.embed emb)
  have inj : Function.Injective basis := by
    intro x y eq
    have h : BoundaryReaders.embed emb x=BoundaryReaders.embed emb y := e.symm.injective eq
    funext i; simpa only [BoundaryReaders.embed_hit] using congrFun h (emb i)
  let small := T.subtype.comp basis
  let big := LinearMap.pi fun i => (Submodule.inclusion (allowed i)).comp ((LinearMap.proj i).comp small)
  let v := big.codRestrict (Relations b n) (by
    intro x
    have sum := (sumIn_val A H ambient (small x)).symm.trans
      (congrArg Subtype.val (show L (small x)=0 from (basis x).property))
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [sum_value]
    change (∑ i,(small x i).val)= (0 : Module.Dual F (D n)) at sum
    change (∑ i,(small x i).val y)=0
    simpa only [LinearMap.sum_apply,LinearMap.zero_apply] using LinearMap.congr_fun sum y)
  refine ⟨v,?_,?_⟩
  · intro x y same
    apply inj
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrArg (fun w : Relations b n => (w.val i).val) same
  · intro i
    have sub : range ((atBlock b i).comp v)≤range (Submodule.inclusion (allowed i)) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨small x i,rfl⟩
    exact (Submodule.finrank_mono sub).trans (le_of_eq (finrank_range_of_inj (Submodule.inclusion_injective (allowed i))))


open BoundaryReaders BoundaryCuts CountProfiles FrontierCensus
private theorem weight_split (p : Row) : total p weight=total p CountProfiles.cost+total p loss := by
  unfold total
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Nat.mul_add]
  congr 1
  unfold weight CountProfiles.cost loss
  omega

/-- The room for a nonzero relation forces the selected blocks past the interpolation threshold. -/
private theorem excess {k r : ℕ} {p : Row} (dim : Dim k p r)
    (shorten : Pass k (total p weight) (total p CountProfiles.cost)) :
    FrontierCensus.width k<total p weight := by
  have w := weight_split p
  obtain ⟨pos,room⟩ := dim
  by_contra! small
  by_cases eq : total p weight=FrontierCensus.width k
  · have h := shorten.2 (by omega); omega
  · have h := (shorten.1 (by omega)).1; omega

variable {k n : ℕ} {c : Full k n}

/-- Eligible finite blocks consume at most half the nonzero relation budget.
One additional block may contain infinity. -/
theorem lift (hyp : Hyp k n) (limit : k≤61) (eq : FrontierCensus.width k=n+1)
    (I : Finset (Block c)) (p q : Row) (r M : ℕ) (fit : Fits p (counts I)) (inner : Fits q p)
    (dim : Dim k p r)
    (eligible : ∀ i,0<q i → total p weight ≤ FrontierCensus.width k+1+weight i ∧ zeros r i≤M) :
    total q (zeros r) ≤ 2^(r-1)+M := by
  classical
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt dim.1)
  obtain ⟨J,_,jr⟩ := realize I p fit
  have fits : Fits q (counts J) := fun i => by
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q fits
  let blk (i : J) := i.val.val
  have apart : Pairwise fun i j => Apart (blk i) (blk j) := fun i j ne =>
    separate c hyp (by rw [finrank_fin_fun]) limit i.val.property j.val.property
      (fun h => ne (Subtype.ext (Subtype.ext h)))
  let A (i : J) := localCheck c (blk i)
  let H := (range c.enc).dualAnnihilator
  have room : finrank F H+(s+1)≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+(s+1)≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J,deficit_sum jr,←eq]
    exact dim.2
  obtain ⟨v,inj,ranks⟩ := plane blk n A H (fun _ => Submodule.dualAnnihilator_anti le_sup_right)
    (fun _ => Submodule.dualAnnihilator_anti le_sup_left) (s+1) room
  have weight_eq : (∑ j : J,wt (blk j))=total p weight := by
    change (∑ j : J,wt j.val.val)=_
    rw [Finset.sum_coe_sort J (fun j : Block c => wt j.val),weight_sum jr]
  have ex : n+1<∑ j : J,wt (blk j) := by
    rw [weight_eq,←eq]; exact excess dim (FrontierRelations.cut hyp limit eq I p fit)
  let inf := T.filter fun j => j.val.e≠0
  let fin := T\inf
  let idx : ↥fin ↪ ↥J := ⟨fun j => ⟨j.val,sub (Finset.mem_sdiff.mp j.property).1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥J => z.val) h)⟩
  let z (j : Block c) := 2^(s+1-(wt j.val-fee c j.val))-1
  have coeff (j : Block c) (i : Fin 13) (w : wt j.val=weight i) : z j=zeros (s+1) i := by
    have h := j.property.1.2.2
    have d : wt j.val-fee c j.val=loss i := by unfold loss; unfold weight at w; omega
    simp only [z,zeros,d]
  have fin0 (i : ↥fin) : (blk (idx i)).e=0 := by
    by_contra nz
    exact (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp i.property).1,nz⟩)
  have cap := ProjectiveLiftBudget.budget blk apart s n (fun i => i.val.property.1.1)
    (fun i => i.val.property.1.2.1) ex idx fin0 (fun j => by
      obtain ⟨i,pi,wi⟩ := tr.covered j.val (Finset.mem_sdiff.mp j.property).1
      change (∑ l : J,wt (blk l))≤n+2+wt j.val.val
      rw [weight_eq,wi]; have h := (eligible i pi).1; omega) v inj
  have ker_le (j : ↥fin) : z j.val≤2^(finrank F (ker ((atBlock blk (idx j)).comp v)))-1 := by
    have bounds := ranks (idx j)
    have d : finrank F (A (idx j))=wt j.val.val-fee c j.val.val := local_rank c _ j.val.property.1.2.1
    have ranksum := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Fin (s+1)→F) (V₂:=↥(Local n (blk (idx j)))) ((atBlock blk (idx j)).comp v)
    rw [finrank_fin_fun] at ranksum
    apply Nat.sub_le_sub_right
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have finite_sum : (∑ j∈fin,z j)≤2^s := by
    rw [←Finset.sum_coe_sort fin z]
    exact (Finset.sum_le_sum (fun j _ => ker_le j)).trans cap
  have one : inf.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have sep := separate c hyp (by rw [finrank_fin_fun]) limit x.property y.property
      (fun e => ne (Subtype.ext e))
    exact sep.2.elim (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have at_inf : (∑ j∈inf,z j)≤M := by
    have bounds (j) (mem : j∈inf) : z j≤M := by
      obtain ⟨i,pos,w⟩ := tr.covered j (Finset.mem_filter.mp mem).1
      rw [coeff j i w]; exact (eligible i pos).2
    have sum := Finset.sum_le_sum bounds
    apply sum.trans
    simpa [Finset.sum_const] using Nat.mul_le_mul_right M one
  have together := Finset.sum_sdiff (s₁:=inf) (s₂:=T) (Finset.filter_subset _ _) (f:=z)
  have total := tr.sum z (zeros (s+1)) (fun i j _ w => coeff j i w)
  change (∑ j∈fin,z j)+(∑ j∈inf,z j)=(∑ j∈T,z j) at together
  rw [←total,←together]
  simpa using Nat.add_le_add finite_sum at_inf

#print axioms lift
end
end FrontierLift
