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
  have lift {c : K} (nc : c ≠ 0) {H : Submodule F K} (dim : finrank F N ≤ finrank F H)
      (h : ∀ t∈H, c*t∈N) {z : K} (hz : c*z∈N) : z∈H := by
    obtain ⟨y,hy,eq⟩ := fills N nc dim h _ hz
    exact mul_left_cancel₀ nc eq ▸ hy
  have h₁ (x) (hx : x∈U) : w*x∈N := mul_comm x w ▸ uw x hx w hw
  have h₂ (x) (hx : x∈V) : w*x∈N := mul_comm x w ▸ vw x hx w hw
  exact ⟨le_antisymm (fun x hx => lift nw hV h₂ (h₁ x hx))
    (fun x hx => lift nw hU h₁ (h₂ x hx)), fun z hz => lift nu hV (uv u hu) (uw u hu z hz)⟩

#print axioms collapse
end BinaryFieldGroups
