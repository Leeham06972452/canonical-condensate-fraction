import BoseEinstein.Diagonal
import BoseEinstein.StrongLimits

/-!
# Bounded multipliers in a Hilbert basis

Conjugating a bounded square-summable multiplier by a Hilbert basis
preserves its norm bound. Pointwise convergence of the coefficients
under a uniform bound gives convergence on every vector.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def diagonalInBasis (B : HilbertBasis ι ℂ H) (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) : H →L[ℂ] H :=
  let F := B.repr.toContinuousLinearEquiv
  F.symm.toContinuousLinearMap.comp ((diagonalLp a hC ha).comp F.toContinuousLinearMap)

theorem repr_diagonalInBasis_apply (B : HilbertBasis ι ℂ H) (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (x : H) (i : ι) :
    B.repr (diagonalInBasis B a hC ha x) i = a i * B.repr x i := by
  change B.repr (B.repr.symm (diagonalLp a hC ha (B.repr x))) i = _
  rw [B.repr.apply_symm_apply, diagonalLp_apply_apply]

theorem diagonalInBasis_apply_basis (B : HilbertBasis ι ℂ H) (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (i : ι) :
    diagonalInBasis B a hC ha (B i) = a i • B i := by
  classical
  apply B.repr.injective
  apply lp.ext
  funext j
  rw [repr_diagonalInBasis_apply, map_smul, B.repr_self, lp.coeFn_smul,
    Pi.smul_apply, lp.single_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [Ne.symm hij]

theorem norm_diagonalInBasis_le (B : HilbertBasis ι ℂ H) (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) : ‖diagonalInBasis B a hC ha‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  change ‖B.repr.symm (diagonalLp a hC ha (B.repr x))‖ ≤ C * ‖x‖
  rw [B.repr.symm.norm_map, ← B.repr.norm_map x]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_diagonalLp_le a hC ha) (norm_nonneg _))

theorem tendsto_diagonalInBasis (B : HilbertBasis ι ℂ H) {α : Type*} {l : Filter α}
    (a : α → ι → ℂ) (a₀ : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ t i, ‖a t i‖ ≤ C) (ha₀ : ∀ i, ‖a₀ i‖ ≤ C)
    (h : ∀ i, Tendsto (fun t ↦ a t i) l (𝓝 (a₀ i))) (x : H) :
    Tendsto (fun t ↦ diagonalInBasis B (a t) hC (ha t) x) l
      (𝓝 (diagonalInBasis B a₀ hC ha₀ x)) := by
  have hd : Dense (Submodule.span ℂ (Set.range B) : Set H) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, B.dense_span]
    rfl
  apply tendsto_apply_of_dense_of_norm_le _ _ (Eventually.of_forall
    (fun t ↦ norm_diagonalInBasis_le B (a t) hC (ha t))) hd
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    simpa only [diagonalInBasis_apply_basis] using (h i).smul (tendsto_const_nhds (x := B i))
  | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : H)) (f := l))
  | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
  | smul c y _ hy => simpa only [map_smul] using (tendsto_const_nhds (x := c)).smul hy

theorem diagonalInBasis_one (B : HilbertBasis ι ℂ H) :
    diagonalInBasis B (fun _ ↦ 1) zero_le_one (fun _ ↦ norm_one.le) =
      ContinuousLinearMap.id ℂ H := by
  apply ContinuousLinearMap.ext
  intro x
  apply B.repr.injective
  apply lp.ext
  funext i
  rw [repr_diagonalInBasis_apply, one_mul, ContinuousLinearMap.id_apply]

end
end BoseEinstein
