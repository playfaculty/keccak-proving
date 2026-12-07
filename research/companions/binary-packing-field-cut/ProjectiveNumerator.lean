import PackingFrontierApplications

namespace ProjectiveNumerator
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Module LinearMap Polynomial DivisorAmbient NineQuintics RelativeCuts
open ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop DisjointDivisorChecks

attribute [local instance] Packing37.instGCDMonoidP_packingWidth

private theorem span_gcd {H : ℕ} (a b : Divisor) (room : wt a+wt b≤H) :
    multiples H a ⊔ multiples H b=multiples H (meet a b) := by
  have counts := weight_sum a b
  have left := meet_left a b
  have right := meet_right a b
  have ml := factor_wt left
  have inter : multiples H a ⊓ multiples H b = multiples H (join a b) := by
    ext x
    by_cases z : x.val=0
    · have eq : x=0 := Subtype.ext z
      simp [eq]
    change (x∈multiples H a ∧ x∈multiples H b) ↔ x∈multiples H (join a b)
    rw [membership a (by omega) x z,membership b (by omega) x z,membership (join a b) (by omega) x z]
    unfold factor join
    dsimp only
    rw [lcm_dvd_iff,max_le_iff]
    tauto
  have incl := sup_le (multiple_anti left (by omega : wt a≤H)) (multiple_anti right (by omega : wt b≤H))
  apply Submodule.eq_of_le_of_finrank_eq incl
  have dims := Submodule.finrank_sup_add_finrank_inf_eq (multiples H a) (multiples H b)
  rw [inter,rank a (by omega),rank b (by omega),rank (join a b) (by omega)] at dims
  rw [rank (meet a b) (by omega)]
  omega

variable {n e : ℕ}

private def multiply (s : D e) : D n →ₗ[F] D (e+n) :=
  (times s.val n).codRestrict _ (fun x => product_mem s.property x.property)

private theorem maps_multiples (s : D e) (b : Divisor) (small : wt b≤n) (x : D n) (hx : x∈multiples n b) :
    multiply s x∈multiples (e+n) b := by
  obtain ⟨v,hv⟩ := hx
  have hv' : b.p*v.val=x.val := hv
  refine ⟨⟨s.val*v.val,?_⟩,?_⟩
  · have h := product_mem s.property v.property
    simpa only [show e+(n-wt b)=e+n-wt b by omega] using h
  · change b.p*(s.val*v.val)=s.val*x.val
    rw [←hv']; ring

private def component {b : Divisor} (small : wt b≤n) (u : Local (e+n) b) (s : D e) : Local n b :=
  ⟨u.val.comp (multiply s),((multiples n b).mem_dualAnnihilator _).mpr (fun x hx =>
    ((multiples (e+n) b).mem_dualAnnihilator _).mp u.property _ (maps_multiples s b small x hx))⟩

variable {I : Type} [Fintype I] (b : I→Divisor)
    (apart : Pairwise fun i j => Apart (b i) (b j))
    (small : ∀i,wt (b i)≤n) (pos : ∀i,2≤wt (b i))
    (total : (∑i,wt (b i))=e+n+2)

private def transport (u : Relations b (e+n)) : D e →ₗ[F] Relations b n where
  toFun s := ⟨fun i => component (small i) (u.val i) s,by
    apply LinearMap.ext
    intro x
    rw [sum_value]
    have eq := LinearMap.congr_fun (mem_ker.mp u.property) (multiply s x)
    rwa [sum_value] at eq⟩
  map_add' s t := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (u.val i).val (multiply (s+t) x) = (u.val i).val (multiply s x)+(u.val i).val (multiply t x)
    rw [←map_add]
    apply congrArg (u.val i).val
    exact Subtype.ext (add_mul s.val t.val x.val)
  map_smul' c s := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (u.val i).val (multiply (c • s) x)= c • (u.val i).val (multiply s x)
    rw [←map_smul]
    apply congrArg (u.val i).val
    exact Subtype.ext (smul_mul_assoc c s.val x.val)

include apart small pos total in
private theorem primitive (u : Relations b (e+n)) (ne : u≠0) (i : I) {d : Divisor}
    (below : factor d (b i)) (kill : multiples (e+n) d ≤ ker (u.val i).val) : d=b i := by
  classical
  by_contra unequal
  let J := Finset.univ.erase i
  obtain ⟨c,weight,parts,away⟩ := accumulate b apart J
  have count := Finset.sum_erase_add (s:=Finset.univ) (fun j => wt (b j)) (Finset.mem_univ i)
  change (∑j∈J,wt (b j))+wt (b i)=_ at count
  have pi := pos i
  have si := small i
  have lt : wt d<wt (b i) := lt_of_le_of_ne (factor_wt below) (fun eq => unequal (factor_eq below eq))
  have other : multiples (e+n) c≤ker (u.val i).val := by
    intro x hx
    have sum := LinearMap.congr_fun (mem_ker.mp u.property) x
    rw [sum_value] at sum
    have last := Finset.sum_erase_add (s:=Finset.univ) (fun j => (u.val j).val x) (Finset.mem_univ i)
    change (∑j∈J,(u.val j).val x)+(u.val i).val x=_ at last
    have z (j) (hj : j∈J) : (u.val j).val x=0 :=
      ((multiples _ _).mem_dualAnnihilator _).mp (u.val j).property _
        (multiple_anti (parts j hj) (by omega : wt c≤e+n) hx)
    rw [Finset.sum_eq_zero z,zero_add] at last
    exact last.trans sum
  have sup := sup_le kill other
  rw [FullInterpolation.complement_at (apart_sub below (away i (Finset.notMem_erase i _))) (by omega) (by omega) (by omega)] at sup
  have zero : u.val i=0 := Subtype.ext (LinearMap.ker_eq_top.mp (top_unique sup))
  exact ne (LiftedZeroBlock.erase b apart (e+n) (fun j => by have := pos j; omega)
    (fun j => by have := small j; omega) u i zero (by omega))

include apart small pos total in
private theorem vanishes (u : Relations b (e+n)) (ne : u≠0) (s : D e) (sn : s.val≠0) (i : I) :
    (transport b small u s).val i=0 ↔ factor (b i) (lift s.val e sn) := by
  let d := lift s.val e sn
  have we : wt d=e := wt_lift sn s.property
  have range : LinearMap.range (multiply (n:=n) s)=multiples (e+n) d := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.val,by rw [we,Nat.add_sub_cancel_left]; exact x.property⟩,rfl⟩
    · rintro ⟨v,hv⟩
      exact ⟨⟨v.val,by simpa only [show e+n-wt d=n by omega] using v.property⟩,Subtype.ext hv⟩
  have stop : multiples (e+n) (b i)≤ker (u.val i).val := fun x hx =>
    ((multiples _ _).mem_dualAnnihilator _).mp (u.val i).property x hx
  constructor
  · intro zero
    have killed : LinearMap.range (multiply (n:=n) s) ≤ ker (u.val i).val := by
      rintro _ ⟨x,rfl⟩
      exact congrArg (fun q : Local n (b i) => q.val x) zero
    rw [range] at killed
    have both := sup_le stop killed
    rw [span_gcd (b i) d (by have := small i; omega)] at both
    have eq := primitive b apart small pos total u ne i (meet_left (b i) d) both
    exact eq ▸ meet_right (b i) d
  · intro fac
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact stop (multiple_anti fac (by omega : wt d≤e+n) (range ▸ LinearMap.mem_range_self _ x))

include apart small pos total in
/-- The projective relation space on polynomial inputs of degree n is parametrized by
homogeneous forms of degree W−n−2, where W is total block weight. A nonzero numerator's
relation vanishes on a component exactly when that projective divisor divides it. -/
theorem equivalence :
    ∃ t : D e ≃ₗ[F] Relations b n, ∀ (s : D e) (sn : s.val≠0) (i : I),
      (t s).val i=0 ↔ factor (b i) (lift s.val e sn) := by
  have high := ProjectiveRelationDrop.dim b apart (e+n) (fun i => by have := small i; omega) (by omega)
  let idx : Fin (finrank F (Relations b (e+n))) := ⟨0,by omega⟩
  let v := Module.finBasis F (Relations b (e+n)) idx
  have vn : v≠0 := (Module.finBasis F (Relations b (e+n))).ne_zero idx
  let T := transport b small v
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro s hs
    apply (Submodule.mem_bot F).mpr
    apply Subtype.ext
    by_contra sn
    have ok (i : I) : factor (b i) (lift s.val e sn) :=
      (vanishes b apart small pos total v vn s sn i).mp (congrArg (fun z : Relations b n => z.val i) (mem_ker.mp hs))
    have w := total_factor b apart Finset.univ (lift s.val e sn) (fun i _ => ok i)
    have sw := wt_lift sn s.property
    omega
  have dims := ProjectiveRelationDrop.dim b apart n small (by omega)
  have eq : finrank F (D e)=finrank F (Relations b n) := by rw [dimD]; omega
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  exact ⟨LinearEquiv.ofBijective T ⟨inj,sur⟩,vanishes b apart small pos total v vn⟩

#print axioms equivalence
end
end ProjectiveNumerator
