import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Self-adjointness from a surjective real shift

A densely defined symmetric operator with a surjective real shift is
self-adjoint. This applies to operators constructed by inverting a bounded
resolvent on its range.
-/

namespace BoseEinstein

open scoped ComplexConjugate InnerProductSpace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem shifted_inner_eq_of_isFormalAdjoint {A B : H →ₗ.[ℂ] H} (h : A.IsFormalAdjoint B)
    (s : ℝ) (x : A.domain) (y : B.domain) :
    ⟪A x + (s : ℂ) • x.val, y.val⟫_ℂ = ⟪x.val, B y + (s : ℂ) • y.val⟫_ℂ := by
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h x y]

variable [CompleteSpace H]

theorem isSelfAdjoint_of_shift_surjective {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hA : A.IsFormalAdjoint A) (s : ℝ)
    (hs : Function.Surjective (fun x : A.domain ↦ A x + (s : ℂ) • x.val)) :
    IsSelfAdjoint A := by
  have hle : A ≤ A† := hA.le_adjoint hd
  apply LinearPMap.isSelfAdjoint_def.2
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  apply le_antisymm hle.1
  intro y hy
  let v : A†.domain := ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hs (A† v + (s : ℂ) • y)
  have heq : y = x.val := by
    apply ext_inner_right (𝕜 := ℂ)
    intro z
    obtain ⟨u, rfl⟩ := hs z
    change ⟪v.val, A u + (s : ℂ) • u.val⟫_ℂ = _
    rw [← shifted_inner_eq_of_isFormalAdjoint (LinearPMap.adjoint_isFormalAdjoint hd) s v u, ← hx]
    exact shifted_inner_eq_of_isFormalAdjoint hA s x u
  rw [heq]
  exact x.property

end BoseEinstein
