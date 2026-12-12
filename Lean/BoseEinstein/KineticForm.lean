import BoseEinstein.KineticExpectation

/-!
# Hilbert coordinates for the kinetic form

The weights `(1 + E)⁻¹ᐟ²` map square-summable coordinates into the bosonic
space. The norm of the coordinates is the sum of the kinetic energy and the
physical Hilbert-space norm squared. The embedding is compact.
-/

namespace BoseEinstein

open Filter
open scoped ENNReal Topology

noncomputable section

abbrev KineticFormCoordinates (b : Box) := lp (fun _ : Occupation b.particles ↦ ℂ) 2

/-- The inverse square root of the occupation energy shifted by one. -/
def kineticFormWeight (b : Box) (n : Occupation b.particles) : ℂ :=
  ((Real.sqrt (occupationKineticEnergy b.side n + 1))⁻¹ : ℝ)

private theorem kineticFormEnergy_add_one_pos (b : Box) (n : Occupation b.particles) :
    0 < occupationKineticEnergy b.side n + 1 :=
  add_pos_of_nonneg_of_pos (occupationKineticEnergy_nonneg b.side n) zero_lt_one

private theorem norm_kineticFormWeight (b : Box) (n : Occupation b.particles) :
    ‖kineticFormWeight b n‖ = (Real.sqrt (occupationKineticEnergy b.side n + 1))⁻¹ := by
  simp only [kineticFormWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

private theorem norm_kineticFormWeight_le_one (b : Box) (n : Occupation b.particles) :
    ‖kineticFormWeight b n‖ ≤ 1 := by
  rw [norm_kineticFormWeight]
  have h : 1 ≤ Real.sqrt (occupationKineticEnergy b.side n + 1) := calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (occupationKineticEnergy_nonneg b.side n))
  simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one h

private theorem tendsto_kineticFormWeight (b : Box) :
    Tendsto (kineticFormWeight b) cofinite (𝓝 0) := by
  have h : Tendsto (fun n : Occupation b.particles ↦ occupationKineticEnergy b.side n + 1) cofinite atTop := by
    apply tendsto_atTop.2
    intro M
    exact (eventually_lt_occupationKineticEnergy b M).mono (fun n hn ↦
      hn.le.trans (le_add_of_nonneg_right zero_le_one))
  have h' := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
  have ht := (Complex.continuous_ofReal.tendsto 0).comp h'
  rw [Complex.ofReal_zero] at ht
  exact ht

/-- Coordinates of the kinetic form with the positive shift `1`, embedded in the bosonic space. -/
def kineticFormEmbedding (b : Box) : KineticFormCoordinates b →L[ℂ] BosonicL2 b :=
  (occupationBasis b).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (diagonalLp (kineticFormWeight b) zero_le_one (norm_kineticFormWeight_le_one b))

theorem kineticFormEmbedding_injective (b : Box) : Function.Injective (kineticFormEmbedding b) := by
  apply (occupationBasis b).repr.symm.injective.comp
  apply diagonalLp_injective
  intro n
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (kineticFormEnergy_add_one_pos b n)).ne')

theorem isCompactOperator_kineticFormEmbedding (b : Box) : IsCompactOperator (kineticFormEmbedding b) :=
  (isCompactOperator_diagonalLp _ _ _ (tendsto_kineticFormWeight b)).clm_comp
    (occupationBasis b).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem repr_kineticFormEmbedding (b : Box) (u : KineticFormCoordinates b) (n : Occupation b.particles) :
    (occupationBasis b).repr (kineticFormEmbedding b u) n = kineticFormWeight b n * u n := by
  change (occupationBasis b).repr ((occupationBasis b).repr.symm
    (diagonalLp (kineticFormWeight b) zero_le_one (norm_kineticFormWeight_le_one b) u)) n = _
  rw [(occupationBasis b).repr.apply_symm_apply, diagonalLp_apply_apply]

theorem shiftedKineticForm_hasSum (b : Box) (u : KineticFormCoordinates b) :
    HasSum (fun n ↦ (occupationKineticEnergy b.side n + 1) *
      ‖(occupationBasis b).repr (kineticFormEmbedding b u) n‖ ^ 2) (‖u‖ ^ 2) := by
  have hs : HasSum (fun n ↦ ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  convert hs using 1
  funext n
  rw [repr_kineticFormEmbedding, norm_mul, mul_pow, norm_kineticFormWeight, inv_pow,
    Real.sq_sqrt (kineticFormEnergy_add_one_pos b n).le, ← mul_assoc,
    mul_inv_cancel₀ (kineticFormEnergy_add_one_pos b n).ne', one_mul]

theorem kineticForm_hasSum (b : Box) (u : KineticFormCoordinates b) :
    HasSum (fun n ↦ occupationKineticEnergy b.side n *
      ‖(occupationBasis b).repr (kineticFormEmbedding b u) n‖ ^ 2)
      (‖u‖ ^ 2 - ‖kineticFormEmbedding b u‖ ^ 2) := by
  have hn : HasSum (fun n ↦ ‖(occupationBasis b).repr (kineticFormEmbedding b u) n‖ ^ 2)
      (‖kineticFormEmbedding b u‖ ^ 2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      ((occupationBasis b).repr (kineticFormEmbedding b u))
  convert (shiftedKineticForm_hasSum b u).sub hn using 1
  funext n
  ring

theorem mem_range_kineticFormEmbedding_iff (b : Box) (ψ : BosonicL2 b) :
    ψ ∈ Set.range (kineticFormEmbedding b) ↔
      Summable (fun n ↦ occupationKineticEnergy b.side n * ‖(occupationBasis b).repr ψ n‖ ^ 2) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact (kineticForm_hasSum b u).summable
  · intro hE
    let a := (occupationBasis b).repr ψ
    let f (n : Occupation b.particles) : ℂ := (Real.sqrt (occupationKineticEnergy b.side n + 1) : ℝ) * a n
    have ha : Summable (fun n ↦ ‖a n‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp a).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hf : Summable (fun n ↦ ‖f n‖ ^ 2) := by
      convert hE.add ha using 1
      funext n
      dsimp only [f]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (kineticFormEnergy_add_one_pos b n).le]
      change (occupationKineticEnergy b.side n + 1) * ‖a n‖ ^ 2 = _
      ring
    have hm : Memℓp f 2 := memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf)
    let u : KineticFormCoordinates b := ⟨f, hm⟩
    refine ⟨u, (occupationBasis b).repr.injective (lp.ext (funext fun n ↦ ?_))⟩
    rw [repr_kineticFormEmbedding]
    change ((Real.sqrt (occupationKineticEnergy b.side n + 1))⁻¹ : ℝ) *
      ((Real.sqrt (occupationKineticEnergy b.side n + 1) : ℝ) * a n) = a n
    rw [← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 (kineticFormEnergy_add_one_pos b n)).ne',
      Complex.ofReal_one, one_mul]

end
end BoseEinstein
