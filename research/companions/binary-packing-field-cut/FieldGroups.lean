import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace BinaryFieldGroups
open Module LinearMap
variable {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
variable (U V W N : Submodule F K)

private theorem fills {H : Submodule F K} {c : K} (hc : c ≠ 0)
    (dim : finrank F N ≤ finrank F H) (closed : ∀ x∈H, c*x∈N) :
    ∀ y∈N, ∃ x∈H,c*x=y := by
  let m : H →ₗ[F] N := ((Algebra.lmul F K c).comp H.subtype).codRestrict N fun x => closed x x.property
  have inj : Function.Injective m := fun x y h => Subtype.ext (mul_left_cancel₀ hc (congrArg Subtype.val h))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) dim)).mp inj
  intro y hy
  obtain ⟨x,eq⟩ := sur ⟨y,hy⟩
  exact ⟨x,x.property,congrArg Subtype.val eq⟩

/-- If two participating groups have the full dimension of their common mixed-product
space, a third nonzero group's presence forces all three into one of those groups. -/
theorem collapse (hU : finrank F N ≤ finrank F U) (hV : finrank F N ≤ finrank F V)
    (u : K) (hu : u∈U) (nu : u≠0) (w : K) (hw : w∈W) (nw : w≠0)
    (uv : ∀ a∈U,∀ b∈V,a*b∈N) (uw : ∀ a∈U,∀ z∈W,a*z∈N)
    (vw : ∀ b∈V,∀ z∈W,b*z∈N) : U=V ∧ W≤V := by
  have fromU := fills N nw hU (fun a ha => mul_comm a w ▸ uw a ha w hw)
  have fromV := fills N nw hV (fun b hb => mul_comm b w ▸ vw b hb w hw)
  have same : U=V := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y,hy,eq⟩ := fromV _ (mul_comm x w ▸ uw x hx w hw)
      exact mul_left_cancel₀ nw eq ▸ hy
    · intro y hy
      obtain ⟨x,hx,eq⟩ := fromU _ (mul_comm y w ▸ vw y hy w hw)
      exact mul_left_cancel₀ nw eq ▸ hx
  refine ⟨same,?_⟩
  intro z hz
  obtain ⟨y,hy,eq⟩ := fills N nu hV (uv u hu) _ (uw u hu z hz)
  exact mul_left_cancel₀ nu eq ▸ hy

#print axioms collapse
end BinaryFieldGroups
