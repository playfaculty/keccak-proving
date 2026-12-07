import PackingOddDegree23
import FieldCut
import FieldGroups

namespace FourLanes
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
/-- Indices of the three odd-degree field factors. -/
abbrev J := Fin 3
variable {G : Option J → Type} [∀ i,Field (G i)] [∀ i,Algebra F (G i)] [∀ i,FiniteDimensional F (G i)]
/-- The product of the three odd-degree factors, omitting the field indexed by none. -/
abbrev O (G : Option J → Type) := (j : J) → G (some j)

private def fullEquiv : ((i : Option J) → G i) ≃ₐ[F] O G × G none where
  toFun x := (fun i => x (some i),x none)
  invFun x := fun i => match i with | none => x.2 | some j => x.1 j
  left_inv x := by funext i; cases i <;> rfl
  right_inv x := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def remove (j : J) : O G ≃ₐ[F] ((i : {l : J // l≠j})→G (some i.val)) × G (some j) where
  toFun x := (fun i => x i.val,x j)
  invFun x := fun i => if h : i=j then h.symm ▸ x.2 else x.1 ⟨i,h⟩
  left_inv x := by
    funext i
    by_cases h : i=j
    · subst i; simp
    · simp [h]
  right_inv x := by
    apply Prod.ext
    · ext i; simp [i.property]
    · simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem capField {a : ℕ} {H : Type} [Field H] [Algebra F H] [FiniteDimensional F H]
    (deg : finrank F H=2*a) : ¬PackA (a+1) H := by
  intro pack
  have h := FieldLocalCapacity.elementary pack
  omega

private theorem capOdd {b : ℕ} {H : Type} [Field H] [Algebra F H] [FiniteDimensional F H]
    (deg : finrank F H=2*b+1) (big : 3≤b) : ¬PackA (b+1) H := by
  rintro ⟨E,D,law⟩
  let i : Fin (b+1) := 0
  have nz : E (unit i) ≠ 0 := by
    intro z
    have h := congrFun (law (unit i) (unit i)) i
    simp [z,unit] at h
  let P : V (b+1)→ₗ[F] (Unit → H) := LinearMap.pi fun _ => E
  let L := D.comp (LinearMap.proj () : (Unit → H)→ₗ[F] H)
  have critical : finrank F (Unit→H)+1=2*(b+1) := by rw [finrank_pi_fintype]; simp [deg]; omega
  have h := FieldProductColumns.bound P L (fun x y => law x y) critical i (fun _ => nz)
  simp at h
  omega

private theorem capPair {a b : ℕ} {H K : Type} [Field H] [Algebra F H] [FiniteDimensional F H]
    [Field K] [Algebra F K] [FiniteDimensional F K]
    (h : finrank F H=2*a) (d : finrank F K=2*b+1) (big : 3≤b) :
    ¬PackA (a+b+1) (H×K) := by
  apply SplitAtEquality.separate (a:=a) (b:=b) (⊥ : Submodule F H) _ _ (by omega) (by omega)
    (capField h) (capOdd d big)
  · rw [finrank_prod,h,d]; omega
  · intro x hx y _
    rw [(Submodule.mem_bot F).mp hx,zero_mul]
  · intro x hx
    exact isUnit_iff_ne_zero.mpr (fun eq => hx ((Submodule.mem_bot F).mpr eq))

-- Transport an encoder and decoder across an algebra equivalence and expose both linear projections.
private theorem split_law {k : ℕ} {R A B : Type} [CommRing R] [Algebra F R] [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] (e : R≃ₐ[F] (A×B)) (C : V k→ₗ[F] R) (N : R→ₗ[F] V k)
    (law : ∀ x y,N (C x * C y)=x*y) (x y : V k) :
    N (e.symm ((e (C x)).1*(e (C y)).1,0)) + N (e.symm (0,(e (C x)).2*(e (C y)).2))=x*y := by
  rw [←map_add,←map_add]
  simp only [Prod.mk_add_mk,add_zero,zero_add]
  change N (e.symm (e (C x) * e (C y)))=_
  rw [←map_mul,e.symm_apply_apply,law]

private def swapTail (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra F A] [Algebra F B] [Algebra F C] : ((A×B)×C) ≃ₐ[F] ((A×C)×B) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def pairTail (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra F A] [Algebra F B] [Algebra F C] : ((A×B)×C) ≃ₐ[F] (A×(C×B)) where
  toFun x := (x.1.1,x.2,x.1.2)
  invFun y := ((y.1,y.2.2),y.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem zeroPart {k n : ℕ} {R A B : Type} [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [CommRing A] [Algebra F A] [FiniteDimensional F A] [CommRing B] [Algebra F B] [FiniteDimensional F B]
    (e : R≃ₐ[F] (A×B)) (C : V k→ₗ[F] R) (N : R→ₗ[F] V k) (law : ∀ x y,N (C x*C y)=x*y)
    (crit : finrank F R+1=2*k) (c : Fin k) (off : (e (C (unit c))).2=0)
    (on : Function.Injective (fun x : A => (e (C (unit c))).1*x)) (req : 2*n<finrank F B) :
    PackA (n+1) B := by
  let M := e.toLinearMap.comp C
  let L := N.comp e.symm.toLinearMap
  apply ZeroComponents.pack_zero_part ((LinearMap.fst F A B).comp M) ((LinearMap.snd F A B).comp M)
    (L.comp (LinearMap.inl F A B)) (L.comp (LinearMap.inr F A B)) (split_law e C N law) c off on _ req
  rw [←finrank_prod,←e.toLinearEquiv.finrank_eq,crit]

private theorem pi_dim (b : J→ℕ) (dim : ∀ j,finrank F (G (some j))=2*b j+1) :
    finrank F (O G)=2*(∑ j,b j)+3 := by
  rw [finrank_pi_fintype]
  simp [dim,Finset.sum_add_distrib,←Finset.mul_sum,J]

private theorem pick_one {p : J→Prop} (missing : ¬∀j,p j)
    (pair : ∀j,¬p j → (∀l,l≠j → p l) → False) : ∃j : J, ∀l,l≠j → ¬p l := by
  classical
  let active := Finset.univ.filter p
  obtain ⟨j,z⟩ := not_forall.mp missing
  have sub : active⊆Finset.univ.erase j := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun h => z (h ▸ (Finset.mem_filter.mp ht).2),Finset.mem_univ _⟩
  have one : active.card≤1 := by
    by_contra! many
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]; omega)
    apply pair j z
    intro l diff
    exact (Finset.mem_filter.mp (show l∈active from eq ▸ Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩)).2
  by_cases h : active.Nonempty
  · obtain ⟨t,ht⟩ := h
    exact ⟨t,fun l diff yes => diff ((Finset.card_le_one.mp one) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩) _ ht)⟩
  · exact ⟨j,fun l _ yes => h ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩⟩⟩

variable {a k : ℕ} (b : J→ℕ) (C : V k→ₗ[F] ((i : Option J)→G i)) (N : ((i : Option J)→G i)→ₗ[F] V k)
    (law : ∀ x y,N (C x*C y)=x*y)
    (dim : ∀ j,finrank F (G (some j))=2*b j+1) (even : finrank F (G none)=2*a)
    (big : ∀j,3≤b j) (size : k=(∑ j,b j)+a+2)

include law dim even big size in
private theorem one_odd (c : Fin k) : ∃j : J, ∀l,l≠j → C (unit c) (some l)=0 := by
  classical
  let all := fullEquiv (G:=G)
  let P : V k→ₗ[F] O G := (LinearMap.fst F (O G) (G none)).comp (all.toLinearMap.comp C)
  let E := (LinearMap.proj none).comp C
  let L := (N.comp all.symm.toLinearMap).comp (LinearMap.inl F (O G) (G none))
  let D := (N.comp all.symm.toLinearMap).comp (LinearMap.inr F (O G) (G none))
  have recovery (x y) : L (P x*P y)+D (E x*E y)=x*y := split_law all C N law x y
  have oddDim := pi_dim b dim
  have crit : finrank F ((i : Option J)→G i)+1=2*k := by
    rw [all.toLinearEquiv.finrank_eq,finrank_prod,oddDim,even]; omega
  have three : 9≤∑ j,b j := by simpa [Fin.sum_univ_three] using Nat.add_le_add (Nat.add_le_add (big 0) (big 1)) (big 2)
  have noFull (ho : ∀j,C (unit c) (some j) ≠ 0) : False := by
    by_cases ze : E (unit c)=0
    · have cancellable : Function.Injective (fun x : O G => P (unit c)*x) := by
        intro x y eq; funext j; exact mul_left_cancel₀ (ho j) (congrFun eq j)
      have rr := ZeroComponents.ranks P E L D recovery c ze cancellable
      have bd := FactorRankBounds.bounds P E L D recovery (capField even)
      have rp := P.finrank_range_add_finrank_ker
      rw [finrank_fin_fun] at rp
      have pk := FieldCut.field_cut P E L D recovery even (capField even) (by change a ≤ finrank F (ker P); omega)
      have enough : k-a=(∑j,b j)+2 := by omega
      rw [enough] at pk
      exact ThreeOddFields.exclude (k:=(∑ j : J,b j)+2) b dim (fun j => capOdd (dim j) (big j)) (by omega) rfl pk
    · have allLive (i : Option J) : C (unit c) i≠0 := by cases i with
        | none => exact ze
        | some j => exact ho j
      have limit := FieldProductColumns.bound C N law crit c allLive
      simp [J] at limit
      omega
  have one := pick_one (p:=fun i => C (unit c) (some i)≠0) noFull (by
    intro j missing live
    have zero : C (unit c) (some j)=0 := not_ne_iff.mp missing
    let e := all.trans (AlgEquiv.prodCongr (remove (G:=G) j) (AlgEquiv.refl : G none ≃ₐ[F] G none))
    by_cases ze : C (unit c) none=0
    · let e' := e.trans (pairTail _ _ _)
      apply capPair even (dim j) (big j)
      apply zeroPart e' C N law crit c
      · exact Prod.ext ze zero
      · intro x y eq; funext i; exact mul_left_cancel₀ (live i.val i.property) (congrFun eq i)
      · rw [finrank_prod,even,dim]; omega
    · let e' := e.trans (swapTail _ _ _)
      apply capOdd (dim j) (big j)
      apply zeroPart e' C N law crit c zero
      · intro x y eq
        apply Prod.ext
        · funext i; exact mul_left_cancel₀ (live i.val i.property) (congrFun (congrArg Prod.fst eq) i)
        · exact mul_left_cancel₀ ze (congrArg Prod.snd eq)
      · rw [dim]; omega)
  simpa only [not_ne_iff] using one

private theorem groups_impossible {H : Type} [Field H] [Algebra F H] [FiniteDimensional F H]
    (T : J→Submodule F H) (Z A : Submodule F H) {a : ℕ} (small : a≤3)
    (low : finrank F Z<a) (high : a<finrank F A)
    (cross : ∀i j : J, i≠j → ∀x∈T i, ∀y∈T j,x*y∈Z)
    (cover : ∀i, (∀ t,T t≤T i) → A≤T i)
    (need : a+2≤∑i,min a (finrank F (T i))) : False := by
  classical
  let r (i : J) := finrank F (T i)
  have cost : a+2≤min a (r 0)+min a (r 1)+min a (r 2) := by simpa [Fin.sum_univ_three,r,J] using need
  have two (i : J) : ∃ j : J, i≠j ∧ 0<r j := by
    by_contra! single
    have z (j : J) (h : i≠j) : r j=0 := Nat.eq_zero_of_le_zero (single j h)
    fin_cases i
    · have := z 1 (by decide); have := z 2 (by decide); omega
    · have := z 0 (by decide); have := z 2 (by decide); omega
    · have := z 0 (by decide); have := z 1 (by decide); omega
  have bound (i : J) : r i≤finrank F Z := by
    obtain ⟨j,ne,nz⟩ := two i
    obtain ⟨x,hx,xn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp nz)
    exact LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj (T i) Z xn
      (fun u hu => mul_comm u x ▸ cross i j ne u hu x hx))
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have twoDim : finrank F Z=2 := by omega
  have vanish (i j l : J) (ij : i≠j) (il : i≠l) (jl : j≠l)
      (all : ∀t : J,t=i ∨ t=j ∨ t=l)
      (ri : r i=2) (rj : r j=2) (rl : 0<r l) : False := by
    obtain ⟨x,hx,xn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp (by change 1≤r i; omega))
    obtain ⟨w,hw,wn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp rl)
    obtain ⟨eq,le⟩ := BinaryFieldGroups.collapse (T i) (T j) (T l) Z
      (by change _≤r i; omega) (by change _≤r j; omega) x hx xn w hw wn
      (cross i j ij) (cross i l il) (cross j l jl)
    have sub := cover j (fun t => by rcases all t with ht|ht|ht <;> subst t; exact le_of_eq eq; rfl; exact le)
    have dim := Submodule.finrank_mono sub
    change finrank F A≤r j at dim
    omega
  by_cases left : r 0=2
  · by_cases right : r 1=2
    · exact vanish 0 1 2 (by decide) (by decide) (by decide) (by decide) left right (by omega)
    · exact vanish 0 2 1 (by decide) (by decide) (by decide) (by decide) left (by omega) (by omega)
  · exact vanish 1 2 0 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)

include law dim even big size in
private theorem critical (small : a≤3) : False := by
  classical
  let E := (LinearMap.proj none).comp C
  let P (j : J) := (LinearMap.proj (some j)).comp C
  let D := N.comp (LinearMap.single F G none)
  let M (j : J) := N.comp (LinearMap.single F G (some j))
  let ℓ := (∑ j,b j)
  have three : 9≤ℓ := by simpa [ℓ,Fin.sum_univ_three] using Nat.add_le_add (Nat.add_le_add (big 0) (big 1)) (big 2)
  have other : ¬PackA (ℓ+2) (O G) :=
    ThreeOddFields.exclude b dim (fun j => capOdd (dim j) (big j)) (by omega) rfl
  let e := fullEquiv (G:=G)
  let others := (LinearMap.fst F (O G) (G none)).comp (e.toLinearMap.comp C)
  let L := (N.comp e.symm.toLinearMap).comp (LinearMap.inl F (O G) (G none))
  have sing (u : G none) : D u = N (e.symm (0,u)) := by
    change N (Pi.single none u)=_
    apply congrArg N
    funext l
    cases l with
    | none => exact Pi.single_eq_same _ _
    | some j => exact Pi.single_eq_of_ne (Option.some_ne_none j) _
  have separated (x y) : L (others x*others y)+D (E x*E y)=x*y := by
    rw [sing]
    exact split_law e C N law x y
  have rank := FactorRankBounds.bounds E others D L
    (fun x y => by rw [add_comm]; exact separated x y) other
  have de := D.finrank_range_add_finrank_ker
  change k=ℓ+a+2 at size
  have short : finrank F (ker D)<a := by omega
  have high : a<finrank F (range E) := by omega
  choose tag only using one_odd b C N law dim even big size
  let S (j : J) := CoordinatePartition.space (fun i : Fin k => tag i=j)
  let T (j : J) := (S j).map E
  have away (j l : J) (ne : l≠j) (x : V k) (hx : x∈S j) : P l x=0 := by
    apply CoordinatePartition.from_units (fun i => tag i=j) (P l) _ x hx
    intro i hi
    exact only i l (hi ▸ ne)
  have localize (j : J) (x y : V k) (hx : x∈S j) :
      D (E x*E y)+M j (P j x*P j y)=x*y := by
    change N (Pi.single none (E x*E y))+N (Pi.single (some j) (P j x*P j y))=_
    rw [←map_add,←law]
    apply congrArg N
    funext i
    cases i with
    | none => simp [E]
    | some t =>
      by_cases h : t=j
      · subst t; simp [P]
      · have off := away j t h x hx
        change C x (some t)=0 at off
        simp [Pi.single_eq_of_ne (by simpa using h : some t ≠ some j),off]
  have cross (j l : J) (ne : j≠l) (v : G none) (hv : v∈T j) (w : G none) (hw : w∈T l) :
      v*w∈ker D := by
    obtain ⟨x,hx,rfl⟩ := hv
    obtain ⟨y,hy,rfl⟩ := hw
    have h := localize j x y hx
    rw [away l j ne y hy,mul_zero,map_zero,add_zero] at h
    rw [mem_ker,h]
    funext i
    by_cases hi : tag i=j
    · have z := hy i (fun t => ne (hi.symm.trans t))
      simp [z]
    · simp [hx i hi]
  have cover (j : J) (sub : ∀l,T l≤T j) : range E≤T j := by
    rintro v ⟨x,rfl⟩
    rw [←sum_unit x,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact (T j).smul_mem _ (sub (tag i) ⟨unit i,SmallFieldGroup.unit_mem (p:=fun t=>tag t=tag i) rfl,rfl⟩)
  have count (j : J) : finrank F (S j) ≤ b j+min a (finrank F (T j)) := by
    obtain ⟨U,us,uk,ur⟩ := SharedSeptic.split_rank (S j) E
    have solo : finrank F U≤b j := by
      by_contra! many
      apply capOdd (dim j) (big j)
      apply from_subspace U ((P j).comp U.subtype) (M j) _ many
      intro x y
      have h := localize j x.val y.val (us x.property)
      have z : E x.val=0 := uk x.property
      simpa [z] using h
    have pair : finrank F (S j) ≤ a+b j := by
      by_contra! many
      apply capPair even (dim j) (big j)
      let pair := E.prod (P j)
      let dec := D.comp (LinearMap.fst F (G none) (G (some j)))+(M j).comp (LinearMap.snd F (G none) (G (some j)))
      exact from_subspace (S j) (pair.comp (S j).subtype) dec (fun x y => localize j x.val y.val x.property) many
    change finrank F U+finrank F (T j)=finrank F (S j) at ur
    omega
  have total : (∑ j,finrank F (S j))=k := by
    simp only [S,ResidualCoordinates.dim]
    have sum := Finset.sum_card_fiberwise_eq_card_filter (s:=Finset.univ) (t:=(Finset.univ : Finset J)) (g:=tag)
    simpa using sum
  have needed := Finset.sum_le_sum (fun (j : J) (_:j∈Finset.univ) => count j)
  rw [total,Finset.sum_add_distrib] at needed
  change k ≤ ℓ+_ at needed
  exact groups_impossible T (ker D) (range E) small short high cross cover (by omega)

/-- Three odd-degree binary fields of degree at least seven and one even-degree field of
degree at most six recover at most the sum of their half-degrees plus one. The encoder
and decoder may mix all four factors. -/
theorem bound {k a : ℕ} (b : J→ℕ) (small : a≤3)
    (dim : ∀j,finrank F (G (some j))=2*b j+1) (even : finrank F (G none)=2*a)
    (big : ∀j,3≤b j) (pack : PackA k ((i : Option J)→G i)) : k≤(∑ j,b j)+a+1 := by
  by_contra! many
  obtain ⟨C,N,law⟩ := pack
  obtain ⟨E,D,h⟩ := from_subspace (⊤ : Submodule F (V k)) (C.comp (⊤ : Submodule F (V k)).subtype)
    N (fun x y => law x.val y.val) (r:=(∑j,b j)+a+2) (by rw [finrank_top,finrank_fin_fun]; omega)
  exact critical b E D h dim even big rfl small

#print axioms bound
end
end FourLanes
