import BoseEinstein.HilbertDiagonal
import BoseEinstein.TraceFromEigen

/-!
# One-particle momentum projections

In a symmetric state, looking for a momentum at one specified label has
mean equal to the occupation of that momentum divided by the number of
particles. The agreement follows from the labelled Fourier expansion.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

/-- Keeps the Fourier components in which the chosen particle has the specified momentum. -/
def labelledModeProjection (b : Box) (i : Fin b.particles) (q : Mode) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  diagonalInBasis (configurationFourierBasis b) (fun k ↦ if k i = q then 1 else 0)
    zero_le_one (fun k ↦ by split <;> simp)

theorem labelledModeProjection_apply_basis (b : Box) (i : Fin b.particles) (q : Mode)
    (k : ModeAssignment b.particles) :
    labelledModeProjection b i q (configurationFourierBasis b k) =
      if k i = q then configurationFourierBasis b k else 0 := by
  unfold labelledModeProjection
  rw [diagonalInBasis_apply_basis]
  split <;> simp_all

theorem norm_sq_labelledModeProjection (b : Box) (i : Fin b.particles) (q : Mode)
    (ψ : ConfigurationL2 b) :
    ENNReal.ofReal (‖labelledModeProjection b i q ψ‖ ^ 2) =
      ∑' k : ModeAssignment b.particles,
        if k i = q then ENNReal.ofReal (‖(configurationFourierBasis b).repr ψ k‖ ^ 2) else 0 := by
  rw [← tsum_ofReal_norm_sq_inner_basis (configurationFourierBasis b)]
  apply tsum_congr
  intro k
  rw [← HilbertBasis.repr_apply_apply]
  unfold labelledModeProjection
  rw [repr_diagonalInBasis_apply]
  split <;> simp_all

private theorem weightedModeSum_eq_assignmentSum (b : Box) (q : Mode) (ψ : BosonicL2 b) :
    (∑' n, ENNReal.ofReal (n.counts q : ℝ) *
      ENNReal.ofReal (‖(occupationBasis b).repr ψ n‖ ^ 2)) =
      ∑' k : ModeAssignment b.particles, ENNReal.ofReal ((assignmentOccupation k).counts q : ℝ) *
        ENNReal.ofReal (‖(configurationFourierBasis b).repr ψ.val k‖ ^ 2) := by
  let weight (n : Occupation b.particles) : ℝ≥0∞ := ENNReal.ofReal (n.counts q : ℝ)
  let p (k : ModeAssignment b.particles) : ℝ≥0∞ :=
    ENNReal.ofReal (‖(configurationFourierBasis b).repr ψ.val k‖ ^ 2)
  have hF (n : Occupation b.particles) :
      ENNReal.ofReal (‖(occupationBasis b).repr ψ n‖ ^ 2) = ∑' k : AssignmentFiber n, p k.val := by
    rw [occupationBasis_repr_norm_sq, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), tsum_fintype]
  simp_rw [hF, ← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_sigma]
  calc
    _ = ∑' c : Σ n : Occupation b.particles, AssignmentFiber n,
        weight (assignmentOccupation c.2.val) * p c.2.val := by
      apply tsum_congr
      intro c
      rw [c.2.property]
    _ = _ := (assignmentEquivFibers b.particles).symm.tsum_eq
      (fun k ↦ weight (assignmentOccupation k) * p k)

theorem norm_sq_labelledModeProjection_eq (b : Box) (q : Mode) (ψ : BosonicL2 b)
    (i j : Fin b.particles) :
    ENNReal.ofReal (‖labelledModeProjection b i q ψ.val‖ ^ 2) =
      ENNReal.ofReal (‖labelledModeProjection b j q ψ.val‖ ^ 2) := by
  let σ : Equiv.Perm (Fin b.particles) := Equiv.swap i j
  let e : ModeAssignment b.particles ≃ ModeAssignment b.particles :=
    { toFun := fun k ↦ k ∘ σ
      invFun := fun k ↦ k ∘ σ.symm
      left_inv := fun k ↦ funext (fun a ↦ congrArg k (σ.apply_symm_apply a))
      right_inv := fun k ↦ funext (fun a ↦ congrArg k (σ.symm_apply_apply a)) }
  let G (r : Fin b.particles) (k : ModeAssignment b.particles) : ℝ≥0∞ :=
    if k r = q then ENNReal.ofReal (‖(configurationFourierBasis b).repr ψ.val k‖ ^ 2) else 0
  rw [norm_sq_labelledModeProjection, norm_sq_labelledModeProjection]
  change (∑' k, G i k) = ∑' k, G j k
  calc
    _ = ∑' k, G i (e k) := (e.tsum_eq (G i)).symm
    _ = _ := by
      apply tsum_congr
      intro k
      have hσ : σ i = j := Equiv.swap_apply_left i j
      have hcoeff : (configurationFourierBasis b).repr ψ.val (k ∘ σ) =
          (configurationFourierBasis b).repr ψ.val k := by
        simp only [HilbertBasis.repr_apply_apply]
        exact inner_fourier_eq_of_occupation_eq b ψ (assignmentOccupation_perm k σ).symm
      simp only [G, e, Equiv.coe_fn_mk, Function.comp_apply, hσ, hcoeff]

/-- The occupation mean is the sum of the probabilities assigned to that
momentum at the individual particle labels. Symmetry makes the terms equal. -/
theorem occupationModeMean_eq_particles_mul_projection (b : Box) (i : Fin b.particles)
    (q : Mode) (ψ : BosonicL2 b) :
    (∑' n, ENNReal.ofReal (n.counts q : ℝ) *
      ENNReal.ofReal (‖(occupationBasis b).repr ψ n‖ ^ 2)) =
      ENNReal.ofReal (b.particles : ℝ) * ENNReal.ofReal (‖labelledModeProjection b i q ψ.val‖ ^ 2) := by
  classical
  rw [weightedModeSum_eq_assignmentSum]
  let p (k : ModeAssignment b.particles) : ℝ≥0∞ :=
    ENNReal.ofReal (‖(configurationFourierBasis b).repr ψ.val k‖ ^ 2)
  have hsplit (k : ModeAssignment b.particles) :
      ENNReal.ofReal ((assignmentOccupation k).counts q : ℝ) * p k =
        ∑ j : Fin b.particles, if k j = q then p k else 0 := by
    rw [assignmentOccupation_count, Fintype.card_subtype, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
  change (∑' k : ModeAssignment b.particles,
      ENNReal.ofReal ((assignmentOccupation k).counts q : ℝ) * p k) = _
  simp_rw [hsplit]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
  calc
    _ = ∑ j : Fin b.particles, ENNReal.ofReal (‖labelledModeProjection b j q ψ.val‖ ^ 2) :=
      Finset.sum_congr rfl (fun j _ ↦ (norm_sq_labelledModeProjection b j q ψ.val).symm)
    _ = _ := by
      simp only [norm_sq_labelledModeProjection_eq b q ψ _ i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_natCast]

end
end BoseEinstein
