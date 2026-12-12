import BoseEinstein.OpenCycleTrace

/-!
# Bounding the mode trace by the unweighted open integrals

Each plane wave has constant modulus, so bounding the mode trace in
absolute value leaves the open paths with no oscillatory endpoint factors.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

private theorem norm_planeWave (L : SideLength) (q : Mode) (x : Torus L) :
    ‖planeWave L q x‖ = (Real.sqrt (L.val ^ 3))⁻¹ := by
  rw [planeWave, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_prod]
  simp [fourier_apply, Circle.norm_coe]

theorem openRootPair_nonneg (b : Box) (v : Interaction) (t : ℝ)
    (root : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b)
    (Y : BathConfiguration b root) (x y : Torus b.side) :
    0 ≤ openRootPair b v t root σ X Y x y :=
  mul_nonneg (interactionKernel_nonneg b v t _) (interactionKernel_nonneg b v t _)

/-- The integrated open endpoints and nonroot positions for a fixed midpoint. -/
def openRootMassAt (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) : ℝ≥0∞ :=
  ∫⁻ Y : BathConfiguration b root, ∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side,
    ENNReal.ofReal (openRootPair b v t root σ X Y x y)

/-- The full unnormalized open path mass with the specified label and permutation. -/
def openRootMass (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) : ℝ≥0∞ :=
  ∫⁻ X : Configuration b, openRootMassAt b v t root σ X

theorem measurable_openRootMassAt (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) : Measurable (openRootMassAt b v t root σ) := by
  let P := ((Configuration b × BathConfiguration b root) × Torus b.side) × Torus b.side
  let E := (splitRootConfiguration b root).symm
  have hX : Measurable (fun p : P ↦ p.1.1.1) := measurable_fst.fst.fst
  have hY : Measurable (fun p : P ↦ p.1.1.2) := measurable_fst.fst.snd
  have hL : Measurable (fun p : P ↦ E (p.1.2, p.1.1.2)) :=
    E.measurable.comp (measurable_fst.snd.prodMk hY)
  have hR : Measurable (fun p : P ↦ relabelConfiguration b σ (E (p.2, p.1.1.2))) :=
    (relabelConfiguration b σ).measurable.comp (E.measurable.comp (measurable_snd.prodMk hY))
  have hK := measurable_interactionKernel b v t
  have hF : Measurable (fun p : P ↦ ENNReal.ofReal (openRootPair b v t root σ p.1.1.1 p.1.1.2 p.1.2 p.2)) :=
    ((hK.comp (hX.prodMk hL)).mul (hK.comp (hX.prodMk hR))).ennreal_ofReal
  exact ((hF.lintegral_prod_right' (ν := (volume : Measure (Torus b.side)))).lintegral_prod_right'
    (ν := (volume : Measure (Torus b.side)))).lintegral_prod_right'
    (ν := (volume : Measure (BathConfiguration b root)))

private theorem enorm_openRootModeTerm_le (b : Box) (v : Interaction) (t : ℝ) (root : Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (q : Mode) (X : Configuration b) :
    ‖openRootModeTerm b v t root σ q X‖ₑ ≤
      ENNReal.ofReal b.volume⁻¹ * openRootMassAt b v t root σ X := by
  let F (Y : BathConfiguration b root) (x y : Torus b.side) :=
    planeWave b.side q x * conj (planeWave b.side q y) * (openRootPair b v t root σ X Y x y : ℂ)
  let c := ENNReal.ofReal b.volume⁻¹
  have hF (Y : BathConfiguration b root) (x y : Torus b.side) :
      ‖F Y x y‖ₑ = c * ENNReal.ofReal (openRootPair b v t root σ X Y x y) := by
    rw [← ofReal_norm]
    dsimp only [F, c]
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_planeWave, norm_planeWave,
      Complex.norm_real, Real.norm_of_nonneg (openRootPair_nonneg b v t root σ X Y x y),
      ← pow_two, inv_pow, Real.sq_sqrt (pow_nonneg b.side.property.le _)]
    exact ENNReal.ofReal_mul (inv_nonneg.mpr b.volume_pos.le)
  unfold openRootModeTerm
  calc
    _ ≤ ∫⁻ Y : BathConfiguration b root, ‖∫ x : Torus b.side, ∫ y : Torus b.side, F Y x y‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ Y : BathConfiguration b root, ∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, ‖F Y x y‖ₑ :=
      lintegral_mono (fun _ ↦ (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono (fun _ ↦ enorm_integral_le_lintegral_enorm _)))
    _ = _ := by
      simp_rw [hF, lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
      rfl

private theorem ofReal_re_openCycleModeIntegrand_le (b : Box) (v : Interaction) (t : ℝ) (q : Mode)
    (X : Configuration b) :
    ENNReal.ofReal ((openCycleModeIntegrand b v t q X).re) ≤
      (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) * ENNReal.ofReal b.volume⁻¹) *
        ∑ root : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles), openRootMassAt b v t root σ X := by
  let w := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let c := ENNReal.ofReal b.volume⁻¹
  have hR : ENNReal.ofReal ((openCycleModeIntegrand b v t q X).re) ≤ ‖openCycleModeIntegrand b v t q X‖ₑ :=
    (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans_eq (ofReal_norm _)
  refine hR.trans ?_
  unfold openCycleModeIntegrand
  calc
    _ = w * ‖∑ root : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles),
        openRootModeTerm b v t root σ q X‖ₑ := by
      rw [← ofReal_norm, norm_mul, norm_inv, Complex.norm_natCast, ENNReal.ofReal_mul (by positivity),
        ofReal_norm]
    _ ≤ w * ∑ root : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles),
        ‖openRootModeTerm b v t root σ q X‖ₑ := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact (enorm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ ↦ enorm_sum_le _ _))
    _ ≤ w * ∑ root : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles),
        c * openRootMassAt b v t root σ X :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ ↦
        Finset.sum_le_sum (fun σ _ ↦ enorm_openRootModeTerm_le b v t j σ q X))) zero_le
    _ = _ := by simp only [← Finset.mul_sum, mul_assoc, w, c]

/-- The physical expected mode count, times the partition function, is
bounded by the open path mass divided by the volume and the factorial. -/
theorem canonicalModeMean_mul_partition_le_openRootMass
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) (q : Mode) :
    ENNReal.ofReal (interactionPartitionFunction b v T) *
      (∫⁻ n, ENNReal.ofReal (n.counts q : ℝ) ∂
        (canonicalOccupationLaw v b T : Measure (Occupation b.particles))) ≤
      (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) * ENNReal.ofReal b.volume⁻¹) *
        ∑ i : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles), openRootMass b v (T.val⁻¹ / 2) i σ := by
  let t := T.val⁻¹ / 2
  let w := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) * ENNReal.ofReal b.volume⁻¹
  rw [canonicalModeMean_mul_partition_eq_openCycle b v T hZ root q]
  calc
    _ ≤ ∫⁻ X : Configuration b, w * ∑ i : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles),
        openRootMassAt b v t i σ X := lintegral_mono (ofReal_re_openCycleModeIntegrand_le b v t q)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      have hm (i : Fin b.particles) :
          Measurable (fun X : Configuration b ↦
            ∑ σ : Equiv.Perm (Fin b.particles), openRootMassAt b v t i σ X) :=
        Finset.measurable_fun_sum _ (fun σ _ ↦ measurable_openRootMassAt b v t i σ)
      rw [lintegral_finsetSum _ (fun i _ ↦ hm i)]
      simp_rw [lintegral_finsetSum _ (fun σ _ ↦ measurable_openRootMassAt b v t _ σ), openRootMass, t]

end
end BoseEinstein
