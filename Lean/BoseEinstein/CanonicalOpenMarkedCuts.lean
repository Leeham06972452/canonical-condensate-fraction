import BoseEinstein.CanonicalOpenCycleSymmetry
import BoseEinstein.CuttingMultipliers

/-! # Independent cut relabelings and marking the physical open root -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The physical open-root contribution with an independent label assignment
at each half-period. The two ends of the root use the same original name. -/
def openRootDensityTwoCuts (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) : ℝ≥0∞ :=
  ∫⁻ Z : Configuration b, ∫⁻ U : BathConfiguration b root,
    ENNReal.ofReal
      (interactionKernel b v t (Z, relabelConfiguration b τ ((splitRootConfiguration b root).symm (x, U))) *
       interactionKernel b v t (Z, relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, U))))

/-- Absorbing the first cut permutation into the midpoint leaves the relative
permutation at the second cut. This is pointwise at the two root positions. -/
theorem openRootDensityTwoCuts_eq (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    openRootDensityTwoCuts b v t root τ σ x y = openRootDensity b v t root (σ * τ.symm) x y := by
  unfold openRootDensityTwoCuts
  rw [← (measurePreserving_relabelConfiguration b τ).lintegral_comp_emb
    (relabelConfiguration b τ).measurableEmbedding]
  apply lintegral_congr
  intro Z
  apply lintegral_congr
  intro U
  let V := (splitRootConfiguration b root).symm (y, U)
  have hRel : relabelConfiguration b τ (relabelConfiguration b (σ * τ.symm) V) =
      relabelConfiguration b σ V := by
    funext i
    simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  have hX := interactionKernel_relabel b v t τ Z ((splitRootConfiguration b root).symm (x, U))
  have hY := interactionKernel_relabel b v t τ Z (relabelConfiguration b (σ * τ.symm) V)
  rw [hRel] at hY
  change ENNReal.ofReal (_ * interactionKernel b v t (relabelConfiguration b τ Z, relabelConfiguration b σ V)) =
    ENNReal.ofReal (openRootPair b v t root (σ * τ.symm) Z U x y)
  rw [hX, hY]
  rfl

/-- Each cut can carry its own permutation sum and factorial. The resulting
open kernel is the physical canonical kernel for all positions. -/
theorem canonicalOpenCycleKernel_eq_twoCuts (b : Box) (v : Interaction) (T : Temperature)
    (x y : Torus b.side) :
    let t := T.val⁻¹ / 2
    let P := Equiv.Perm (Fin b.particles)
    let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
    let Nf := (b.particles.factorial : ℝ≥0∞)
    canonicalOpenCycleKernel b v T x y =
      Z⁻¹ * Nf⁻¹ * Nf⁻¹ * ∑ root : Fin b.particles, ∑ τ : P, ∑ σ : P,
        openRootDensityTwoCuts b v t root τ σ x y := by
  intro t P Z Nf
  have hN₀ : Nf ≠ 0 := by
    change (b.particles.factorial : ℝ≥0∞) ≠ 0
    exact_mod_cast (Nat.factorial_ne_zero _)
  have hNTop : Nf ≠ ⊤ := ENNReal.natCast_ne_top _
  have hPerm (root : Fin b.particles) (τ : P) :
      (∑ σ : P, openRootDensityTwoCuts b v t root τ σ x y) =
        ∑ σ : P, openRootDensity b v t root σ x y := by
    simp_rw [openRootDensityTwoCuts_eq]
    exact Equiv.sum_comp (Equiv.mulRight τ.symm) (fun σ ↦ openRootDensity b v t root σ x y)
  have hSum (root : Fin b.particles) :
      (∑ τ : P, ∑ σ : P, openRootDensityTwoCuts b v t root τ σ x y) =
        Nf * ∑ σ : P, openRootDensity b v t root σ x y := by
    simp_rw [hPerm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [P, Nf]
    rw [Fintype.card_perm, Fintype.card_fin]
  change Z⁻¹ * Nf⁻¹ * (∑ root, ∑ σ : P, openRootDensity b v t root σ x y) = _
  simp_rw [hSum]
  rw [← Finset.mul_sum, mul_assoc (Z⁻¹ * Nf⁻¹) Nf⁻¹,
    ← mul_assoc Nf⁻¹ Nf, ENNReal.inv_mul_cancel hN₀ hNTop, one_mul]

/-- Forcing the distinguished label to be marked and dividing by the marking
probability reproduces the exact physical kernel. This also covers the
subperiod convention that marks every vertex. -/
theorem canonicalOpenCycleKernel_eq_marked_twoCuts (b : Box) (v : Interaction) (T : Temperature)
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (x y : Torus b.side) :
    let t := T.val⁻¹ / 2
    let P := Equiv.Perm (Fin b.particles)
    let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
    let Nf := (b.particles.factorial : ℝ≥0∞)
    canonicalOpenCycleKernel b v T x y =
      Z⁻¹ * Nf⁻¹ * Nf⁻¹ * ∑ root : Fin b.particles, ∑ τ : P, ∑ σ : P,
        ∑ marks : Fin b.particles → Bool, (ENNReal.ofReal α)⁻¹ *
          ENNReal.ofReal (if marks root then cuttingLabelProbability (fun _ ↦ α) marks else 0) *
          openRootDensityTwoCuts b v t root τ σ x y := by
  intro t P Z Nf
  have hCancel (root : Fin b.particles) (a : ℝ≥0∞) :
      (∑ marks : Fin b.particles → Bool, (ENNReal.ofReal α)⁻¹ *
        ENNReal.ofReal (if marks root then cuttingLabelProbability (fun _ ↦ α) marks else 0) * a) = a := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg]
    · rw [sum_cuttingLabelProbability_fixed, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
    · exact fun marks _ ↦ ite_nonneg
        (cuttingLabelProbability_nonneg _ (fun _ ↦ hα.le) (fun _ ↦ hα₁) marks) le_rfl
  simp_rw [hCancel]
  exact canonicalOpenCycleKernel_eq_twoCuts b v T x y

end
end BoseEinstein
