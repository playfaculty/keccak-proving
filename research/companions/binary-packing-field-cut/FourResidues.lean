import FourLanes

namespace FourResidues
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37
open NonicResidual (Residue)

private theorem cop {g h : P} (ig : Irreducible g) (ih : Irreducible h) (ne : g ≠ h) : IsCoprime g h := by
  apply IsCoprime.symm
  apply ih.coprime_iff_not_dvd.mpr
  intro dv
  exact ne (Polynomial.eq_of_monic_of_associated (monic₂ ig.ne_zero) (monic₂ ih.ne_zero) (ih.associated_of_dvd ig dv).symm)

private theorem odd_even {g z : P} {a b k : ℕ} (ig : Irreducible g) (iz : Irreducible z)
    (dg : g.natDegree=2*a) (dz : z.natDegree=2*b+1) (large : 3≤b)
    (p : Residue k (g*z)) : k≤a+b := by
  let mg := monic₂ ig.ne_zero
  let mz := monic₂ iz.ne_zero
  let : Fact (Irreducible g) := ⟨ig⟩
  let : Fact (Irreducible z) := ⟨iz⟩
  let : FiniteDimensional Apolar.F (AdjoinRoot g) := mg.finite_adjoinRoot
  let : FiniteDimensional Apolar.F (AdjoinRoot z) := mz.finite_adjoinRoot
  have de : finrank Apolar.F (AdjoinRoot g)=2*a := finrank_quotient_span_eq_natDegree.trans dg
  have dodd : finrank Apolar.F (AdjoinRoot z)=2*b+1 := finrank_quotient_span_eq_natDegree.trans dz
  have even : ¬PackA (a+1) (AdjoinRoot g) := by
    intro q; have h := FieldLocalCapacity.elementary q; change 2*(a+1)≤finrank Apolar.F (AdjoinRoot g)+1 at h; omega
  have odd : ¬PackA (b+1) (AdjoinRoot z) := by
    intro q; have h := FieldLocalCapacity.residue_field z mz (by omega : 4≤b+1) q; omega
  have ne : g≠z := fun eq => by have h := congrArg natDegree eq; omega
  obtain ⟨E,D,law⟩ := FieldLocalCapacity.transport g z mg mz (cop ig iz ne) p
  by_contra! many
  apply SplitAtEquality.separate (a:=a) (b:=b) (⊥ : Submodule Apolar.F (AdjoinRoot g)) _ _ (by omega) (by omega)
    even odd (k:=a+b+1) _
  · apply from_subspace (⊤ : Submodule Apolar.F (V k)) (E.comp (⊤ : Submodule Apolar.F (V k)).subtype) D
      (fun x y => law x.val y.val) (by rw [finrank_top,finrank_fin_fun]; omega)
  · intro x hx y _; rw [(Submodule.mem_bot _).mp hx,zero_mul]
  · intro x hx; exact isUnit_iff_ne_zero.mpr (fun eq => hx ((Submodule.mem_bot _).mpr eq))
  · rw [finrank_prod]; change finrank Apolar.F (AdjoinRoot g)+finrank Apolar.F (AdjoinRoot z)+1=2*(a+b+1); omega

private theorem repeated {x z g : P} {r t a k : ℕ}
    (ix : Irreducible x) (iz : Irreducible z) (ig : Irreducible g)
    (dx : x.natDegree=2*r+1) (dz : z.natDegree=2*t+1) (dg : g.natDegree=2*a)
    (large : 3≤t) (p : Residue k (x^2*(g*z))) : k≤2*r+t+a+1 := by
  have child := SquareResidueDescent.descend (monic₂ ix.ne_zero) ((monic₂ ig.ne_zero).mul (monic₂ iz.ne_zero))
    (le_refl (k-x.natDegree)) p
  have bd := odd_even ig iz dg dz large child
  omega

private def four (q : Option (Fin 3)→P) : ((i : Option (Fin 3))→AdjoinRoot (q i)) ≃+*
    (((AdjoinRoot (q (some 0)) × AdjoinRoot (q (some 1))) × AdjoinRoot (q (some 2))) × AdjoinRoot (q none)) where
  toFun x := (((x (some 0),x (some 1)),x (some 2)),x none)
  invFun v i := match i with
    | none => v.2
    | some j => Fin.cons (α:=fun l => AdjoinRoot (q (some l))) v.1.1.1 (Fin.cons v.1.1.2 (Fin.cons v.1.2 (fun i => i.elim0))) j
  left_inv _ := by funext i; cases i with | none => rfl | some j => fin_cases j <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- A product modulus consisting of three odd irreducibles of degrees at least seven
and one even irreducible of degree at most six obeys the four-field bound.
The three odd factors may repeat. -/
theorem bound {x y z g : P} {r s t a k : ℕ}
    (ix : Irreducible x) (iy : Irreducible y) (iz : Irreducible z) (ig : Irreducible g)
    (dx : x.natDegree=2*r+1) (dy : y.natDegree=2*s+1) (dz : z.natDegree=2*t+1) (dg : g.natDegree=2*a)
    (R : 3≤r) (S : 3≤s) (T : 3≤t) (A : a≤3) (p : Residue k (x*y*z*g)) : k≤r+s+t+a+1 := by
  by_cases xy : x=y
  · subst y
    have change : x^2*(g*z)=x*x*z*g := by ring
    have bd := repeated ix iz ig dx dz dg T (change.symm ▸ p); omega
  by_cases xz : x=z
  · subst z
    have change : x^2*(g*y)=x*y*x*g := by ring
    have bd := repeated ix iy ig dx dy dg S (change.symm ▸ p); omega
  by_cases yz : y=z
  · subst z
    have change : y^2*(g*x)=x*y*y*g := by ring
    have bd := repeated iy ix ig dy dx dg R (change.symm ▸ p); omega
  let q : Option (Fin 3) → P := fun i => i.elim g ![x,y,z]
  let b : Fin 3→ℕ := ![r,s,t]
  have odd (i : Fin 3) : (q (some i)).natDegree=2*b i+1 := by fin_cases i <;> first | exact dx | exact dy | exact dz
  have big (i : Fin 3) : 3≤b i := by fin_cases i <;> first | exact R | exact S | exact T
  have irr (i : Option (Fin 3)) : Irreducible (q i) := by
    cases i with | none => exact ig | some j => fin_cases j <;> first | exact ix | exact iy | exact iz
  let (i : Option (Fin 3)) : Fact (Irreducible (q i)) := ⟨irr i⟩
  let (i : Option (Fin 3)) : FiniteDimensional Apolar.F (AdjoinRoot (q i)) := (monic₂ (irr i).ne_zero).finite_adjoinRoot
  have xg : x≠g := fun e => by have h := congrArg natDegree e; omega
  have yg : y≠g := fun e => by have h := congrArg natDegree e; omega
  have zg : z≠g := fun e => by have h := congrArg natDegree e; omega
  have toPair := FieldLocalCapacity.transport (x*y*z) g (((monic₂ ix.ne_zero).mul (monic₂ iy.ne_zero)).mul (monic₂ iz.ne_zero))
    (monic₂ ig.ne_zero) (((cop ix ig xg).mul_left (cop iy ig yg)).mul_left (cop iz ig zg)) p
  let first := (QuadraticSeptic.crt (x*y) z ((cop ix iz xz).mul_left (cop iy iz yz))).trans
    ((QuadraticSeptic.crt x y (cop ix iy xy)).prodCongr (RingEquiv.refl (AdjoinRoot z)))
  let final := (first.prodCongr (RingEquiv.refl (AdjoinRoot g))).trans (four q).symm
  have product := ExceptionalResidues.via_equiv final toPair
  have bd := FourLanes.bound (G:=fun i => AdjoinRoot (q i)) b A
    (fun j => finrank_quotient_span_eq_natDegree.trans (odd j)) (finrank_quotient_span_eq_natDegree.trans dg) big product
  simpa [Fin.sum_univ_three,b] using bd

#print axioms bound
end
end FourResidues
