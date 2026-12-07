import FourResidues

namespace CleanFrontier
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit OddAlgebraRelations
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors
open NonicResidual (Residue)

/-- The mixed-factor argument for an odd prime degree, here used at degree 23. -/
private theorem prime_mixed {k : ℕ} {h c : P} (hn : h≠0) (even : CleanOddShapes.EvenFactors h)
    (ic : Irreducible c) (dc : c.natDegree=23) (pack : Residue k (h*c)) : 2*k≤(h*c).natDegree := by
  let mh := monic₂ hn
  let mc := monic₂ ic.ne_zero
  let : Fact (Irreducible c) := ⟨ic⟩
  let : FiniteDimensional Apolar.F (AdjoinRoot c) := mc.finite_adjoinRoot
  let : FiniteDimensional Apolar.F (AdjoinRoot h) := mh.finite_adjoinRoot
  have cop : IsCoprime h c := ic.coprime_iff_not_dvd.mpr (fun dv => by have := even c dv ic; omega) |>.symm
  have split := FieldLocalCapacity.transport h c mh mc cop pack
  obtain ⟨t,root⟩ := EvenModulus.root h hn even
  have deg : finrank Apolar.F (AdjoinRoot c)=23 := finrank_quotient_span_eq_natDegree.trans dc
  have bd := PrimeNormDescent.bound t root (by rw [deg]; decide) (by rw [deg]; decide) split
  rw [natDegree_mul hn ic.ne_zero]
  have dh : finrank OddAlgebraRelations.F (AdjoinRoot h)=h.natDegree := finrank_quotient_span_eq_natDegree
  have d : finrank OddAlgebraRelations.F (AdjoinRoot c)=c.natDegree := finrank_quotient_span_eq_natDegree
  rwa [dh,d] at bd

private theorem single_odd {k : ℕ} {h c : P} (hn : h≠0) (even : CleanOddShapes.EvenFactors h)
    (ic : Irreducible c) (dc : c.natDegree%2=1) (big : 7≤c.natDegree)
    (bound : (h*c).natDegree≤27) (odd : (h*c).natDegree%2=1) (clean : NoOdd (h*c))
    (free : (h*c).natDegree=27 → ¬Q.p∣h*c) (pack : Residue k (h*c)) : 2*k≤(h*c).natDegree := by
  by_cases low : c.natDegree≤21
  · exact CleanLocalCapacity.mixed hn even ic dc big low pack
  by_cases prime : c.natDegree=23
  · exact prime_mixed hn even ic prime pack
  have sum := natDegree_mul hn ic.ne_zero
  have zero : h.natDegree=0 := by
    by_contra! nz
    have two : h.natDegree=2 := by omega
    have n := ThirteenCapacity.small_factors (mul_ne_zero hn ic.ne_zero) clean (free (by omega))
    exact n h (dvd_mul_right h c) (Or.inr (Or.inl two))
  have unit := eq_one_of_monic_natDegree_zero (monic₂ hn) zero
  rw [unit,one_mul] at pack ⊢
  by_contra! excess
  have bd := Width53.field (by omega : 4≤k) ic pack
  omega

private theorem three_odd {k : ℕ} {x y z v : P} (ix : Irreducible x) (iy : Irreducible y)
    (iz : Irreducible z) (vn : v≠0) (bx : 7≤x.natDegree) (by' : 7≤y.natDegree) (bz : 7≤z.natDegree)
    (ox : x.natDegree%2=1) (oy : y.natDegree%2=1) (oz : z.natDegree%2=1)
    (bound : (x*y*z*v).natDegree≤27) (odd : (x*y*z*v).natDegree%2=1) (clean : NoOdd (x*y*z*v))
    (free : (x*y*z*v).natDegree=27 → ¬Q.p∣x*y*z*v) (pack : Residue k (x*y*z*v)) :
    2*k≤(x*y*z*v).natDegree := by
  let r := x.natDegree/2
  let s := y.natDegree/2
  let t := z.natDegree/2
  have dx : x.natDegree=2*r+1 := by dsimp [r]; omega
  have dy : y.natDegree=2*s+1 := by dsimp [s]; omega
  have dz : z.natDegree=2*t+1 := by dsimp [t]; omega
  let prod := x*y*z
  have pn : prod≠0 := mul_ne_zero (mul_ne_zero ix.ne_zero iy.ne_zero) iz.ne_zero
  have dp : prod.natDegree = 2*(r+s+t)+3 := by
    dsimp [prod]
    rw [natDegree_mul (mul_ne_zero ix.ne_zero iy.ne_zero) iz.ne_zero,natDegree_mul ix.ne_zero iy.ne_zero]
    omega
  have total : (x*y*z*v).natDegree = prod.natDegree+v.natDegree := natDegree_mul pn vn
  have original (j : ℕ) (p : Residue j prod) : j≤r+s+t+1 := by
    exact TripleOddLocal.result j r s t x y z (monic₂ ix.ne_zero) (monic₂ iy.ne_zero) (monic₂ iz.ne_zero)
      ix iy iz dx dy dz (by omega) (by omega) (by omega) p
  by_cases unit : v.natDegree=0
  · have vv := eq_one_of_monic_natDegree_zero (monic₂ vn) unit
    have bd := original k (by simpa [vv,prod] using pack)
    omega
  have div : v∣x*y*z*v := dvd_mul_left v _
  have cl : NoOdd v := fun q qv => clean q (qv.trans div)
  have quadratic (sq : v=Q.p^2) : 2*k≤(x*y*z*v).natDegree := by
    have p' : Residue k (Q.p^2*prod) := by simpa [sq,prod,mul_comm] using pack
    have child := SquareResidueDescent.descend (monic₂ Q.nz) (monic₂ pn) (le_refl (k-Q.p.natDegree)) p'
    have bd := original _ child
    have deg := LargeFactorShapes.quadratic_degree
    have two : v.natDegree=4 := by rw [sq,natDegree_pow,deg]
    omega
  by_cases ir : Irreducible v
  · have bd := FourResidues.bound ix iy iz ir dx dy dz (a:=v.natDegree/2)
      (by omega) (by omega) (by omega) (by omega) (by omega) pack
    omega
  have two : v.natDegree≠2 := fun h => ir (NonicFactors.irr vn (Or.inl h) cl)
  by_cases four : v.natDegree=4
  · exact quadratic ((LargeFactorShapes.quartic vn four cl).resolve_left ir)
  have six : v.natDegree=6 := by omega
  have noQ : ¬Q.p∣v := fun h => free (by omega) (h.trans div)
  exact False.elim (ir (ThirteenCapacity.prime vn (ThirteenCapacity.small_factors vn cl noQ) (Or.inr (Or.inl six))))

/-- Every clean odd binary modulus through degree 25 obeys the rounded-down half-degree
capacity bound. The same holds through degree 27 when that degree-27 modulus omits
the unique quadratic place. Repeated factors are allowed. -/
theorem polynomial {g : P} {k : ℕ} (nz : g≠0) (clean : NoOdd g) (odd : g.natDegree%2=1)
    (bound : g.natDegree≤27) (free : g.natDegree=27 → ¬Q.p∣g) (pack : Residue k g) :
    2*k≤g.natDegree := by
  obtain ⟨z,zd,iz,oz⟩ := OddResidualFactor.odd_prime _ g rfl odd
  have rz := clean z zd
  obtain ⟨h,eq⟩ := zd
  have hn := right_ne_zero_of_mul (eq ▸ nz : z*h≠0)
  have gh : g=h*z := eq.trans (mul_comm ..)
  have ds := congrArg natDegree eq
  rw [natDegree_mul iz.ne_zero hn] at ds
  by_cases even : CleanOddShapes.EvenFactors h
  · rw [gh] at bound odd clean free pack ⊢
    exact single_odd hn even iz oz (by omega) bound odd clean free pack
  unfold CleanOddShapes.EvenFactors at even
  push Not at even
  obtain ⟨y,yd,iy,oy⟩ := even
  have hd : h∣g := ⟨z,gh⟩
  have ry := clean y (yd.trans hd)
  obtain ⟨t,et⟩ := yd
  have tn := right_ne_zero_of_mul (et ▸ hn : y*t≠0)
  have ts := congrArg natDegree et
  rw [natDegree_mul iy.ne_zero tn] at ts
  obtain ⟨x,xd,ix,ox⟩ := OddResidualFactor.odd_prime _ t rfl (by omega)
  have td : t∣h := ⟨y,et.trans (mul_comm ..)⟩
  have rx := clean x (xd.trans (td.trans hd))
  obtain ⟨v,ev⟩ := xd
  have vn := right_ne_zero_of_mul (ev ▸ tn : x*v≠0)
  have shape : g=x*y*z*v := by rw [eq,et,ev]; ring
  rw [shape] at bound odd clean free pack ⊢
  exact three_odd ix iy iz vn (by omega) (by omega) (by omega) ox (by omega) oz bound odd clean free pack

/-- Reader-block form of the polynomial bound, with the unique quadratic place required
to be absent only at weight 27. -/
theorem block {z : Divisor} {k : ℕ} (cl : Clear z) (odd : wt z%2=1) (bound : wt z≤27)
    (free : wt z=27 → ¬Q.p∣z.p) (pack : Residue k z.p) : 2*k≤wt z := by
  obtain ⟨degree,clean⟩ := NonicFactors.clean cl
  rw [←degree] at odd bound free ⊢
  exact polynomial z.nz clean odd bound free pack

#print axioms block
end
end CleanFrontier
