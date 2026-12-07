import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

namespace FieldCut
noncomputable section
open LinearMap Module
/-- The binary scalar field. -/
abbrev F := ZMod 2
/-- Binary inputs and coordinatewise product outputs indexed by the channels. -/
abbrev V (I : Type) := I → F
/-- A shared linear encoder into an algebra and a linear reader for all coordinate products. -/
abbrev Pack (I A : Type) [CommRing A] [Algebra F A] :=
  ∃ (P : V I →ₗ[F] A) (L : A →ₗ[F] V I), ∀ x y, L (P x * P y) = x*y

-- Coordinate-basis selection from the published cubic-reader-packing-obstruction artifact.
section
open Module LinearMap Submodule

variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
private theorem select {m : ℕ} (bits : U →ₗ[F] (Fin m → F)) (sep : Function.Injective bits) :
    ∃ (pick : Fin (finrank F U) → Fin m) (t : U ≃ₗ[F] (Fin (finrank F U) → F)),
       ∀ u i, t u i=bits u (pick i) := by
  classical
  let row : Fin m → (U →ₗ[F] F) := fun j => (LinearMap.proj j).comp bits
  obtain ⟨ι,p,inj,sp,ind⟩ := exists_linearIndependent' F row
  let : Fintype ι := Fintype.ofInjective p inj
  let f : U →ₗ[F] (ι → F) := LinearMap.pi (row ∘ p)
  have fi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    let atX := Dual.eval F U x
    have kill : Submodule.span F (Set.range (row ∘ p))≤ker atX := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun (LinearMap.mem_ker.mp hx) i
    rw [sp] at kill
    change x=0
    apply sep; rw [map_zero]; funext j
    exact kill (Submodule.subset_span (Set.mem_range_self j))
  have small := ind.fintype_card_le_finrank
  have large := LinearMap.finrank_le_finrank_of_injective fi
  rw [Module.finrank_pi] at large
  have d : finrank F (U →ₗ[F] F)=finrank F U := Subspace.dual_finrank_eq
  have card : Fintype.card ι=finrank F U := by omega
  let idx := Fintype.equivFinOfCardEq card
  let g : U →ₗ[F] (Fin (finrank F U) → F) := LinearMap.pi fun i => row (p (idx.symm i))
  have gi : Function.Injective g := by
    intro a b eq
    apply fi; funext j
    have hh := congrFun eq (idx j)
    change row (p (idx.symm (idx j))) a=row (p (idx.symm (idx j))) b at hh
    change row (p j) a=row (p j) b
    simpa only [Equiv.symm_apply_apply] using hh
  have gs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_fin_fun]) : Function.Injective g ↔ Function.Surjective g).mp gi
  exact ⟨fun i => p (idx.symm i),LinearEquiv.ofBijective g ⟨gi,gs⟩,fun _ _ => rfl⟩
end

variable {I J A K : Type} [CommRing A] [Algebra F A] [Field K] [Algebra F K]

private def extend (e : J ↪ I) : V J →ₗ[F] V I := by
  classical
  exact LinearMap.pi fun i => if h : ∃ j, e j = i then LinearMap.proj h.choose else 0

private theorem extend_at (e : J ↪ I) (x : V J) (j : J) : extend e x (e j) = x j := by
  classical
  simp [extend]

private theorem lower [Fintype I] {n : ℕ} (room : n ≤ Fintype.card I) (pack : Pack I A) :
    Pack (Fin n) A := by
  obtain ⟨E,D,law⟩ := pack
  let e : Fin n ↪ I := (Fin.castLEEmb room).trans (Fintype.equivFin I).symm.toEmbedding
  refine ⟨E.comp (extend e),(LinearMap.funLeft F F e).comp D,?_⟩
  intro x y
  funext j
  change D (E (extend e x)*E (extend e y)) (e j)=x j*y j
  rw [law,Pi.mul_apply,extend_at,extend_at]

private theorem pureSpace {k : ℕ} (S : Submodule F (V (Fin k))) (E : S →ₗ[F] A)
    (D : A →ₗ[F] V (Fin k)) (law : ∀ x y : S, D (E x * E y) = x.val*y.val) :
    Pack (Fin (finrank F S)) A := by
  obtain ⟨pick,t,ht⟩ := select S.subtype Subtype.val_injective
  refine ⟨E.comp t.symm.toLinearMap,(LinearMap.funLeft F F pick).comp D,?_⟩
  intro x y
  funext i
  change D (E (t.symm x)*E (t.symm y)) (pick i)=x i*y i
  rw [law,Pi.mul_apply]
  simpa using congrArg₂ (· * ·) (ht (t.symm x) i).symm (ht (t.symm y) i).symm

-- Encoder and decoder rank estimates follow FactorRankBounds.bounds in the width-46 companion.
private theorem rank_bounds {k n : ℕ} (P : V (Fin k)→ₗ[F] A) (E : V (Fin k)→ₗ[F] K)
    (L : A→ₗ[F] V (Fin k)) (D : K→ₗ[F] V (Fin k))
    (law : ∀ x y, L (P x*P y)+D (E x*E y)=x*y) (cap : ¬Pack (Fin n) A) :
    k < n+finrank F (range E) ∧ k < n+finrank F (range D) := by
  classical
  constructor
  · by_contra! small
    have r := E.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at r
    apply cap
    apply lower (I:=Fin (finrank F (ker E))) (by simp; omega)
    apply pureSpace (ker E) (P.comp (ker E).subtype) L
    intro x y
    have z : E x.val=0 := x.property
    simpa [z] using law x.val y.val
  · let S := range D
    obtain ⟨pick,t,ht⟩ := select S.subtype Subtype.val_injective
    let coord := LinearMap.funLeft F F pick
    let Q := (LinearMap.id : V (Fin k)→ₗ[F] V (Fin k))-S.subtype.comp (t.symm.toLinearMap.comp coord)
    have selected (s : S) : coord s.val=t s := funext fun i => (ht s i).symm
    have vanish (u : K) : Q (D u)=0 := by
      let s : S := ⟨D u,⟨u,rfl⟩⟩
      change s.val-(t.symm (coord s.val)).val=0
      rw [selected,t.symm_apply_apply,sub_self]
    have keep (x : V (Fin k)) (hx : coord x=0) : Q x=x := by
      change x-(t.symm (coord x)).val=x
      rw [hx,map_zero,Submodule.coe_zero,sub_zero]
    have rank := coord.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at rank
    have upper := Submodule.finrank_le (range coord)
    rw [finrank_fin_fun] at upper
    by_contra! small
    change n+finrank F S≤k at small
    apply cap
    apply lower (I:=Fin (finrank F (ker coord))) (by simp; omega)
    apply pureSpace (ker coord) (P.comp (ker coord).subtype) (Q.comp L)
    intro x y
    have hx : coord x.val=0 := x.property
    have closed : coord (x.val*y.val)=0 := by
      funext j
      change x.val (pick j)*y.val (pick j)=0
      have zero : x.val (pick j)=0 := congrFun hx j
      rw [zero,zero_mul]
    have h := congrArg Q (law x.val y.val)
    rwa [map_add,vanish,add_zero,keep _ closed] at h
variable {I A K : Type} [Fintype I] [DecidableEq I] [CommRing A] [Algebra F A]
  [Field K] [Algebra F K] [FiniteDimensional F K]
private abbrev unit (i : I) : V I := Pi.single i 1
private abbrev read (p : I → Prop) := LinearMap.funLeft F F (Subtype.val : Subtype p → I)
private def pad (p : I → Prop) [DecidablePred p] : V (Subtype p) →ₗ[F] V I :=
  LinearMap.pi fun i => if h : p i then LinearMap.proj ⟨i,h⟩ else 0

omit [Fintype I] [DecidableEq I] in
private theorem pad_apply (p : I → Prop) [DecidablePred p] (x : V (Subtype p)) (i : I) :
    pad p x i = if h : p i then x ⟨i,h⟩ else 0 := by split <;> simp_all [pad]

private theorem sum_units (x : V I) : ∑ i : I, x i • unit i = x := by
  funext j
  simp [Finset.sum_apply,unit,Pi.single_apply]

omit [Fintype I] [DecidableEq I] in
private theorem pad_inj (p : I → Prop) [DecidablePred p] : Function.Injective (pad p) := by
  intro x y eq
  funext i
  simpa [pad_apply,i.property] using congrFun eq i.val

omit [Fintype I] [DecidableEq I] in
private theorem mem_pad (p : I → Prop) [DecidablePred p] (x : V I) :
    x ∈ range (pad p) ↔ ∀ i, ¬p i → x i=0 := by
  constructor
  · rintro ⟨y,rfl⟩ i hi
    simp [pad_apply,hi]
  · intro van
    refine ⟨read p x,?_⟩
    funext j
    by_cases hj : p j <;> simp [pad_apply,hj,read,van]

omit [FiniteDimensional F K] in
private theorem column_factor (E : V I →ₗ[F] K) (p : I → Prop) [DecidablePred p]
    (outside : ∀ i, ¬p i → E (unit i)=0) (x : V I) : E (pad p (read p x))=E x := by
  let Q := E.comp ((pad p).comp (read p))
  have eq : Q=E := by
    apply (Pi.basisFun F I).ext
    intro i
    rw [Pi.basisFun_apply]
    change E (pad p (read p (unit i))) = E (unit i)
    by_cases hi : p i
    · apply congrArg E
      funext j
      by_cases h : i=j
      · subst j; simp [pad_apply,hi,read]
      · by_cases hj : p j <;> simp [pad_apply,read,unit,hj,h]
    · rw [outside i hi,←E.map_zero]
      apply congrArg E
      funext j
      by_cases hj : p j
      · have diff : j≠i := fun eq => hi (eq ▸ hj)
        simp [pad_apply,read,unit,hj,diff]
      · simp [pad_apply,hj]
  exact DFunLike.congr_fun eq x

omit [Fintype I] in
private theorem only (x : V I) (i : I) : x*unit i = x i • unit i := by
  funext j
  by_cases h : i=j
  · subst j; simp [unit]
  · simp [unit,Pi.single_eq_of_ne (Ne.symm h)]

variable (P : V I →ₗ[F] A) (E : V I →ₗ[F] K) (L : A →ₗ[F] V I) (D : K →ₗ[F] V I)
variable (law : ∀ x y, L (P x * P y)+D (E x * E y)=x*y)

include law in
omit [Fintype I] [DecidableEq I] [FiniteDimensional F K] in
private theorem pure_product (u : ker P) (x : V I) : D (E u.val * E x)=u.val*x := by
  have pu : P u.val=0 := u.property
  simpa [pu] using law u.val x

include law in
private theorem field_column {a : ℕ} (pl : a≤finrank F (ker P)) (short : finrank F (ker D)<a)
    (i : I) (nz : E (unit i)≠0) :
    finrank F (ker P)≤finrank F (ker D)+1 ∧ ∃ u : ker P,u.val i=1 := by
  let U := ker P
  let ev := (LinearMap.proj i : V I →ₗ[F] F).comp U.subtype
  have inj : Function.Injective (E.comp U.subtype) := by
    intro x y eq
    apply Subtype.ext
    have h := congrArg (fun s : K => D (s*E 1)) eq
    change D (E x.val * E 1)=D (E y.val * E 1) at h
    simpa only [pure_product P E L D law,mul_one] using h
  let m := (LinearMap.mulRight F (E (unit i))).comp ((E.comp U.subtype).comp (ker ev).subtype)
  have into (x : ker ev) : m x∈ker D := by
    change D (E x.val.val * E (unit i))=0
    have z : x.val.val i=0 := x.property
    rw [pure_product P E L D law,only,z,zero_smul]
  have faithful : Function.Injective (m.codRestrict (ker D) into) := by
    intro x y eq
    apply Subtype.ext
    apply inj
    exact mul_right_cancel₀ nz (congrArg Subtype.val eq)
  have le := LinearMap.finrank_le_finrank_of_injective faithful
  have r := ev.finrank_range_add_finrank_ker
  have f := Submodule.finrank_le (range ev)
  rw [finrank_self] at f
  change finrank F (ker ev)≤finrank F (ker D) at le
  change finrank F (range ev)+finrank F (ker ev)=finrank F (ker P) at r
  refine ⟨by omega,?_⟩
  by_contra! missing
  have eq : ev=0 := by
    ext u
    exact ((by decide : ∀ x : F,x=0 ∨ x=1) (u.val i)).resolve_right (missing u)
  rw [eq,range_zero,finrank_bot] at r
  rw [eq,ker_zero,finrank_top] at le
  change finrank F (ker P)≤_ at le
  omega

include law in
private theorem shape {a : ℕ} (p : I → Prop) [DecidablePred p] (cols : ∀ i, p i ↔ E (unit i)≠0)
    (plane : a≤finrank F (ker P)) (deg : finrank F K=2*a)
    (en : a<finrank F (range E)) (de : a<finrank F (range D)) :
    Fintype.card (Subtype p)=a+1 ∧ range D=range (pad p) ∧ finrank F (range (P.comp (pad p)))≤1 := by
  let S := range (pad p)
  have ds : finrank F S = Fintype.card (Subtype p) := (finrank_range_of_inj (pad_inj p)).trans (finrank_pi ..)
  have outside (i : I) (hi : ¬p i) : E (unit i)=0 := not_ne_iff.mp (mt (cols i).mpr hi)
  have hE : range E ≤ range (E.comp (pad p)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨read p x,column_factor E p outside x⟩
  have rankE : finrank F (range E) ≤ Fintype.card (Subtype p) :=
    (Submodule.finrank_mono hE).trans ((E.comp (pad p)).finrank_range_le.trans_eq (finrank_pi ..))
  have rd := D.finrank_range_add_finrank_ker
  have short : finrank F (ker D)<a := by omega
  have facts (i : Subtype p) := field_column P E L D law plane short i.val ((cols i.val).mp i.property)
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card (Subtype p))
  have bd := (facts i₀).1
  have allUnits (i : I) (hi : p i) : unit i ∈ range D := by
    obtain ⟨u,hu⟩ := (facts ⟨i,hi⟩).2
    exact ⟨E u.val * E (unit i),by rw [pure_product P E L D law,only,hu,one_smul]⟩
  have inc : S ≤ range D := by
    intro x hx
    have off := (mem_pad p x).mp hx
    rw [←sum_units x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : p i
    · exact (range D).smul_mem _ (allUnits i hi)
    · simp [off i hi]
  have ds' := Submodule.finrank_mono inc
  have size : Fintype.card (Subtype p)=a+1 := by omega
  have eq : S=range D := Submodule.eq_of_le_of_finrank_eq inc (by omega)
  have keep (u : ker P) : pad p (read p u.val)=u.val := by
    funext i
    by_cases hi : p i
    · simp [pad_apply,hi,read]
    · have h := congrFun (pure_product P E L D law u (unit i)) i
      simpa [pad_apply,hi,outside i hi,unit] using h
  let restrict := (read p).comp (ker P).subtype
  have sub (u : ker P) : restrict u ∈ ker (P.comp (pad p)) := by
    change P (pad p (read p u.val))=0
    rw [keep]
    exact u.property
  have inj : Function.Injective (restrict.codRestrict _ sub) := by
    intro x y h
    apply Subtype.ext
    exact (keep x).symm.trans ((congrArg (fun q : ker (P.comp (pad p)) => pad p q.val) h).trans (keep y))
  have lowerP := LinearMap.finrank_le_finrank_of_injective inj
  change finrank F (ker P) ≤ finrank F (ker (P.comp (pad p))) at lowerP
  have rp := (P.comp (pad p)).finrank_range_add_finrank_ker
  rw [finrank_pi] at rp
  exact ⟨size,eq.symm,by omega⟩

include law in
omit [FiniteDimensional F K] in
private theorem recover (p : I → Prop) [DecidablePred p] (cols : ∀ i, p i ↔ E (unit i)≠0)
    (supp : range D=range (pad p)) (w : V I) (sw : ∀ i,¬p i → w i=0)
    (square : L (P w*P w)≠0) : Pack (Option {i // ¬p i}) A := by
  let O := Option {i // ¬p i}
  let outside : V O→ₗ[F] V I := LinearMap.pi fun i =>
    if h : p i then 0 else LinearMap.proj (some ⟨i,h⟩)
  have vanish (z : V O) : E (outside z)=0 := by
    rw [←column_factor E p (fun i hi => not_ne_iff.mp (mt (cols i).mpr hi)) (outside z)]
    have eq : read p (outside z)=0 := by ext i; simp [read,outside,i.property]
    rw [eq,map_zero,map_zero]
  have cross (z : V O) : L (P w * P (outside z))=0 := by
    have h := law w (outside z)
    rw [vanish,mul_zero,map_zero,add_zero] at h
    rw [h]
    funext i
    by_cases hi : p i <;> simp [outside,hi,sw]
  have rest (x y : V O) : L (P (outside x)*P (outside y))=outside x*outside y := by
    simpa [vanish] using law (outside x) (outside y)
  have sqSupp (i : I) (hi : ¬p i) : L (P w*P w) i=0 := by
    have d := (mem_pad p _).mp (supp ▸ (show D (E w*E w)∈range D from ⟨_,rfl⟩)) i hi
    have h := congrFun (law w w) i
    simpa [d,sw i hi] using h
  obtain ⟨j,nz⟩ : ∃ j,L (P w*P w) j≠0 := by by_contra! zero; exact square (funext zero)
  have pj : p j := by by_contra no; exact nz (sqSupp j no)
  have one := ((by decide : ∀ x : F,x=0 ∨ x=1) _).resolve_left nz
  let enc : V O→ₗ[F] A := (LinearMap.proj none).smulRight (P w)+P.comp outside
  let dec : A→ₗ[F] V O := LinearMap.pi fun o => (LinearMap.proj (o.elim j Subtype.val)).comp L
  refine ⟨enc,dec,?_⟩
  intro x y
  have h : L (enc x * enc y) = (x none*y none) • L (P w*P w)+outside x*outside y := by
    change L ((x none • P w+P (outside x))*(y none • P w+P (outside y)))=_
    simp [mul_add,cross,rest,smul_smul,mul_comm]
  funext o
  cases o with
  | none => simpa [dec,outside,pj,one] using congrFun h j
  | some t => simpa [dec,outside,t.property,sqSupp t.val t.property] using congrFun h t.val

include law in
omit [FiniteDimensional F K] in
private theorem split (p : I → Prop) [DecidablePred p] (cols : ∀ i,p i ↔ E (unit i)≠0)
    (supp : range D=range (pad p)) (one : finrank F (range (P.comp (pad p)))≤1) :
    Pack (Subtype p) K ∨ Pack (Option {i // ¬p i}) A := by
  let Q := P.comp (pad p)
  by_cases dead : ∀ x y : V (Subtype p),L (Q x * Q y)=0
  · left
    refine ⟨E.comp (pad p),(read p).comp D,?_⟩
    intro x y
    have h := law (pad p x) (pad p y)
    change L (Q x * Q y)+_= _ at h
    rw [dead,zero_add] at h
    funext i
    change D (E (pad p x)*E (pad p y)) i.val=x i*y i
    simpa [pad_apply,i.property] using congrFun h i.val
  · right
    push Not at dead
    obtain ⟨x,y,hn⟩ := dead
    let u : range Q := ⟨Q x,x,rfl⟩
    let v : range Q := ⟨Q y,y,rfl⟩
    have un : u≠0 := by
      intro z
      have z' : Q x=0 := congrArg Subtype.val z
      exact hn (by rw [z',zero_mul,map_zero])
    have dim : finrank F (range Q)=1 := by
      have pos : 0<finrank F (range Q) := Submodule.one_le_finrank_iff.mpr (by
        intro z; exact un (Subtype.ext ((Submodule.mem_bot F).mp (z ▸ u.property))))
      exact le_antisymm one pos
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one dim un v
    have hq : c • Q x=Q y := congrArg Subtype.val hc
    have sq : L (Q x*Q x)≠0 := by
      intro bad
      apply hn
      rw [←hq,mul_smul_comm,map_smul,bad,smul_zero]
    apply recover P E L D law p cols supp (pad p x) _ sq
    exact (mem_pad p _).mp ⟨x,rfl⟩

/-- In a joint packing with a field factor of binary dimension twice its channel bound,
a pure-field subspace of that bound's dimension forces the complementary algebra to recover
all but that many channels. -/
theorem field_cut {a k : ℕ} (P : V (Fin k) →ₗ[F] A) (E : V (Fin k) →ₗ[F] K)
    (L : A →ₗ[F] V (Fin k)) (D : K →ₗ[F] V (Fin k))
    (law : ∀ x y, L (P x * P y) + D (E x * E y) = x*y)
    (deg : finrank F K=2*a) (cap : ¬Pack (Fin (a+1)) K) (plane : a≤finrank F (ker P)) :
    Pack (Fin (k-a)) A := by
  classical
  by_contra no
  have bd := Submodule.finrank_le (ker P)
  rw [finrank_fin_fun] at bd
  obtain ⟨enc,dec⟩ := rank_bounds P E L D law no
  let p := fun i => E (unit i) ≠ 0
  obtain ⟨size,support,line⟩ := shape P E L D law p (fun _ => Iff.rfl) plane deg (by omega) (by omega)
  have complement : k-a ≤ Fintype.card (Option {i // ¬p i}) := by
    rw [Fintype.card_option,Fintype.card_subtype_compl p,Fintype.card_fin,size]
    omega
  exact (split P E L D law p (fun _ => Iff.rfl) support line).elim
    (fun h => cap (lower size.ge h)) (fun h => no (lower complement h))

#print axioms field_cut
end
end FieldCut
