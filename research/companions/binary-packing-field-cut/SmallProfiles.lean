import ProjectiveNumerator

namespace SmallProfileGeometry
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Module LinearMap Polynomial DivisorAmbient NineQuintics RelativeCuts ExactBlocks
open ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop ProjectiveQuinticBound
private abbrev Plane := Fin 3 → F

variable {I : Type} [Fintype I] (b : I → Divisor)
    (apart : Pairwise fun i j => Apart (b i) (b j)) (small : ∀i,wt (b i)≤81)
    (pos : ∀i,2≤wt (b i)) (total : (∑ i,wt (b i))=88)
    (v : Plane →ₗ[F] Relations b 81) (inj : Function.Injective v)

include apart pos small total inj in
private theorem parametrized :
    ∃ t : Plane →ₗ[F] D 5, Function.Injective t ∧
      ∀ (w : Plane) (nz : (t w:P)≠0) i, (v w).val i=0 ↔ factor (b i) (lift (t w:P) 5 nz) := by
  obtain ⟨T,iff⟩ := ProjectiveNumerator.equivalence (e:=5) b apart small pos total
  exact ⟨T.symm.toLinearMap.comp v,T.symm.injective.comp inj,fun w nz i => by
    simpa using iff (T.symm (v w)) nz i⟩

private theorem nonzero_form {t : Plane →ₗ[F] D 5} (inj : Function.Injective t) {w : Plane} (nz : w≠0) :
    (t w:P)≠0 := fun eq => nz (inj ((Subtype.ext eq).trans t.map_zero.symm))

variable {l : ℕ} (idx : Fin l ↪ I) (five : ∀i,wt (b (idx i))=5)
    (low : ∀i,finrank F (range ((atBlock b (idx i)).comp v))≤2)

include apart five low in
private theorem quintics (t : Plane →ₗ[F] D 5) (ti : Function.Injective t)
    (rule : ∀ (w : Plane) (nz : (t w:P)≠0) i,(v w).val i=0 ↔ factor (b i) (lift (t w:P) 5 nz)) :
    ∃ q : Fin l ↪ Plane, ∀i, ∃ nz : (t (q i):P)≠0, b (idx i)=lift (t (q i):P) 5 nz := by
  have liftable (i : Fin l) : ∃ w : Plane, ∃ nz : (t w:P)≠0, b (idx i)=lift (t w:P) 5 nz := by
    let p := (atBlock b (idx i)).comp v
    let localGroup : AddCommGroup (Local 81 (b (idx i))) := Submodule.addCommGroup (R:=F) (M:=Module.Dual F (D 81)) _
    have dims := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Plane) (V₂:=Local 81 (b (idx i))) p
    rw [finrank_fin_fun] at dims
    have small := low i
    change finrank F (range p)≤2 at small
    let j : Fin (finrank F (ker p)) := ⟨0,by omega⟩
    let a := Module.finBasis F (ker p) j
    have nz : a.val≠0 := fun eq => (Module.finBasis F (ker p)).ne_zero j (Subtype.ext eq)
    have nn := nonzero_form ti nz
    refine ⟨a.val,nn,factor_eq ((rule _ nn _).mp a.property) ?_⟩
    rw [five,wt_lift nn (t a.val).property]
  choose w nz hw using liftable
  refine ⟨⟨w,?_⟩,fun i => ⟨nz i,hw i⟩⟩
  intro i j eq
  by_contra ne
  have same : b (idx i)=b (idx j) := by rw [hw i,hw j]; simp only [lift,eq]
  have z := both_zero (apart (fun e => ne (idx.injective e))) (factor_self (b (idx i)))
    (same ▸ factor_self (b (idx i)))
  rw [five] at z
  contradiction

private def hyperplane (t : Plane →ₗ[F] D 5) (r : Fin 3) := (multiples 5 (R r)).comap t

private theorem outside_bound (t : Plane →ₗ[F] D 5) (r : Fin 3) :
    Nat.card {w : Plane // w∉hyperplane t r}≤4 := by
  classical
  let S := multiples 5 (R r)
  let cut := S.mkQ.comp t
  let J := ker cut
  have eq : hyperplane t r=J := by
    ext w
    change t w∈S ↔ S.mkQ (t w)=0
    exact (Submodule.Quotient.mk_eq_zero S).symm
  rw [eq,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have dims := S.finrank_quotient_add_finrank
  have sr : finrank F S=5 := by rw [rank (R r) (by simp),wR]
  rw [dimD] at dims
  have ranks := cut.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (range cut)
  rw [finrank_fin_fun] at ranks
  have two : 2≤finrank F J := by change 2≤finrank F (ker cut); omega
  have card : Fintype.card J=2^finrank F J := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using
      Fintype.card_congr (Module.finBasis F J).equivFun.toEquiv
  have four := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) two
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,card]
  omega

private theorem outside {t : Plane →ₗ[F] D 5} {r : Fin 3} {w : Plane} {z : Divisor}
    (nz : (t w:P)≠0) (word : z=lift (t w:P) 5 nz) (avoid : ¬factor (R r) z) : w∉hyperplane t r := by
  rw [word] at avoid
  exact fun hx => avoid ((membership (R r) (by simp) (t w) nz).mp hx)

include apart small pos total inj in
/-- Five degree-five blocks avoiding a common binary rational point cannot all have
projection rank at most two in the same three-dimensional relation space. -/
theorem five_quintics (idx : Fin 5 ↪ I) (five : ∀i,wt (b (idx i))=5)
    (low : ∀i,finrank F (range ((atBlock b (idx i)).comp v))≤2)
    (r : Fin 3) (avoid : ∀i,¬factor (R r) (b (idx i))) : False := by
  classical
  obtain ⟨t,ti,rule⟩ := parametrized b apart small pos total v inj
  obtain ⟨q,hq⟩ := quintics b apart v idx five low t ti rule
  let f (i : Fin 5) : {w : Plane // w∉hyperplane t r} :=
    ⟨q i,by obtain ⟨nz,h⟩:=hq i; exact outside nz h (avoid i)⟩
  have lim := outside_bound t r
  have count := Nat.card_le_card_of_injective f (fun _ _ h => q.injective (congrArg Subtype.val h))
  simp only [Nat.card_fin] at count
  omega


private theorem fill {t : Plane →ₗ[F] D 5} (q : Fin 4 ↪ Plane)
    (r : Fin 3) (all : ∀i,q i∉hyperplane t r) (w : Plane) (diff : ∀i,w≠q i) : w∈hyperplane t r := by
  classical
  let S := {x : Plane // x∉hyperplane t r}
  let f (i : Fin 4) : S := ⟨q i,all i⟩
  have fi : Function.Injective f := fun _ _ h => q.injective (congrArg Subtype.val h)
  have lower := Fintype.card_le_of_injective f fi
  have upper := outside_bound t r
  rw [Nat.card_eq_fintype_card] at upper
  change Fintype.card S≤4 at upper
  have eq : Fintype.card (Fin 4)=Fintype.card S := by rw [Fintype.card_fin] at lower ⊢; omega
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,eq⟩).surjective
  by_contra hn
  obtain ⟨i,hi⟩ := surj ⟨w,hn⟩
  exact diff i (congrArg Subtype.val hi).symm

private theorem rational_inj : Function.Injective R := by
  intro x y eq
  have coeff (n : ℕ) : digit (rational x) n = digit (rational y) n := by
    rw [←coeff_val,←coeff_val]
    exact congrArg (fun a : Divisor => a.p.coeff n) eq
  have table : ∀x y : Fin 3, digit (rational x) 0=digit (rational y) 0 →
      digit (rational x) 1=digit (rational y) 1 → x=y := by decide
  exact table x y (coeff 0) (coeff 1)

private theorem separated (r : Fin 3) (z : Divisor) (no : ¬factor (R r) z) : Apart (R r) z := by
  apply apart_of_zero
  have le := meet_left (R r) z
  have bd := factor_wt le
  rw [wR] at bd
  by_contra nz
  have eq := factor_eq le (by rw [wR]; omega)
  exact no (eq ▸ meet_right (R r) z)

include apart small pos total inj in
/-- With four degree-five blocks avoiding the rational points, a degree-three block
of projection rank at most one must contain at least two binary rational points. -/
theorem four_and_cubic (idx : Fin 4 ↪ I) (five : ∀i,wt (b (idx i))=5)
    (low : ∀i,finrank F (range ((atBlock b (idx i)).comp v))≤2)
    (avoid : ∀i r,¬factor (R r) (b (idx i))) (j : I) (three : wt (b j)=3)
    (lowj : finrank F (range ((atBlock b j).comp v))≤1)
    (r s : Fin 3) (rs : r≠s) (nr : ¬factor (R r) (b j)) (ns : ¬factor (R s) (b j)) : False := by
  classical
  obtain ⟨t,ti,rule⟩ := parametrized b apart small pos total v inj
  obtain ⟨q,hq⟩ := quintics b apart v idx five low t ti rule
  have plane (u : Fin 3) (i : Fin 4) : q i∉hyperplane t u := by
    obtain ⟨nz,h⟩:=hq i
    exact outside nz h (avoid i u)
  let p := (atBlock b j).comp v
  let K := ker p
  let localGroup : AddCommGroup (Local 81 (b j)) := Submodule.addCommGroup (R:=F) (M:=Module.Dual F (D 81)) _
  have dims := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Plane) (V₂:=Local 81 (b j)) p
  rw [finrank_fin_fun] at dims
  change finrank F (range p)≤1 at lowj
  have big : 2≤finrank F K := by change 2≤finrank F (ker p); omega
  have apartRS : Apart (R r) (R s) :=
    separated r _ (fun f => rs (rational_inj (factor_eq f (by simp))))
  let z := mulD (b j) (mulD (R r) (R s))
  have wz : wt z=5 := by simp [z,wt_mul,three]
  have inside (w : K) : t w.val∈multiples 5 z := by
    by_cases zero : w.val=0
    · simp [zero]
    have nz := nonzero_form ti zero
    have cubic := (rule w.val nz j).mp w.property
    have diff (i : Fin 4) : w.val≠q i := by
      intro eq
      obtain ⟨qn,qi⟩ := hq i
      have ij : j≠idx i := fun e => by have := five i; rw [←e,three] at this; contradiction
      have cut : factor (b j) (b (idx i)) := by rw [qi]; simpa only [eq] using cubic
      have bad := both_zero (apart ij) (factor_self (b j)) cut
      omega
    have vanish (u : Fin 3) : factor (R u) (lift (t w.val:P) 5 nz) :=
      (membership (R u) (by simp) (t w.val) nz).mp (fill q u (plane u) w.val diff)
    apply (membership z (by omega) _ nz).mpr
    exact NineQuintics.combine (apart_product (apart_flip (separated r _ nr))
      (apart_flip (separated s _ ns))) cubic (NineQuintics.combine apartRS (vanish r) (vanish s))
  let L := (t.comp K.subtype).codRestrict (multiples 5 z) inside
  have li : Function.Injective L := fun x y h => Subtype.ext (ti (congrArg Subtype.val h))
  have lim := LinearMap.finrank_le_finrank_of_injective li
  change finrank F K≤finrank F (multiples 5 z) at lim
  rw [rank z (by omega),wz] at lim
  omega

#print axioms five_quintics
#print axioms four_and_cubic
end
end SmallProfileGeometry
