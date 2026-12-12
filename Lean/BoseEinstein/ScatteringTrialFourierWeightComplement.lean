import BoseEinstein.ScatteringTrialFiniteFredholmSource

/-!
# Complementary physical position multipliers in the finite mode space
-/

namespace BoseEinstein

open MeasureTheory Filter Set WithLp Matrix
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate ComplexOrder Matrix
open private memLp_weightedPlaneWave weightedPlaneOrbital weightedPlaneWave
  from BoseEinstein.ScatteringTrialPhysicalFiniteGaussian

noncomputable section

private theorem weightedPlaneOrbital_inner_ae (L : SideLength) {a : Torus L → ℝ≥0∞}
    (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) (i j : Mode) :
    (fun x ↦ ⟪weightedPlaneOrbital L ha ha₁ i x, weightedPlaneOrbital L ha ha₁ j x⟫_ℂ) =ᵐ[volume]
      (fun x ↦ ((a x).toReal : ℂ) * ⟪planeWave L i x, planeWave L j x⟫_ℂ) := by
  filter_upwards [(memLp_weightedPlaneWave L ha ha₁ i).coeFn_toLp,
    (memLp_weightedPlaneWave L ha ha₁ j).coeFn_toLp] with x hi hj
  rw [show weightedPlaneOrbital L ha ha₁ i x = _ from hi,
    show weightedPlaneOrbital L ha ha₁ j x = _ from hj, weightedPlaneWave, weightedPlaneWave]
  let y := planeWave L i x
  let z := planeWave L j x
  let r : ℝ := Real.sqrt (a x).toReal
  change ⟪(r : ℂ) * y, (r : ℂ) * z⟫_ℂ = ((a x).toReal : ℂ) * ⟪y, z⟫_ℂ
  have hr : ((a x).toReal : ℂ) = (r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hr, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem scatteringFourierWeight_entry (L : SideLength) (A : Finset Mode)
    {a : Torus L → ℝ≥0∞} (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) (i j : A) :
    scatteringFourierWeight L A ha ha₁ i j =
      ∫ x, ((a x).toReal : ℂ) * ⟪planeWave L i.val x, planeWave L j.val x⟫_ℂ := by
  rw [scatteringFourierWeight, Matrix.gram_apply, L2.inner_def]
  exact integral_congr_ae (weightedPlaneOrbital_inner_ae L ha ha₁ i.val j.val)

private theorem integrable_scatteringFourierWeight_entry (L : SideLength)
    {a : Torus L → ℝ≥0∞} (ha : Measurable a) (ha₁ : ∀ x, a x ≤ 1) (i j : Mode) :
    Integrable (fun x ↦ ((a x).toReal : ℂ) * ⟪planeWave L i x, planeWave L j x⟫_ℂ)
      (volume : Measure (Torus L)) :=
  (L2.integrable_inner (weightedPlaneOrbital L ha ha₁ i) (weightedPlaneOrbital L ha ha₁ j)).congr
    (weightedPlaneOrbital_inner_ae L ha ha₁ i j)

theorem scatteringFourierWeight_complement (L : SideLength) (A : Finset Mode)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    scatteringFourierWeight L A (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg)
      (fun _ ↦ tsub_le_self) + scatteringFourierWeight L A hg hg₁ = 1 := by
  classical
  let a (x : Torus L) := 1 - g x
  have ha : Measurable a := measurable_const.sub hg
  have ha₁ (x : Torus L) : a x ≤ 1 := tsub_le_self
  ext i j
  rw [Matrix.add_apply, scatteringFourierWeight_entry, scatteringFourierWeight_entry,
    ← integral_add (integrable_scatteringFourierWeight_entry L ha ha₁ i.val j.val)
      (integrable_scatteringFourierWeight_entry L hg hg₁ i.val j.val)]
  calc
    _ = ∫ x, ⟪planeWave L i.val x, planeWave L j.val x⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards with x
      change ((a x).toReal : ℂ) * _ + ((g x).toReal : ℂ) * _ = _
      rw [← add_mul, ← Complex.ofReal_add,
        show (a x).toReal = 1 - (g x).toReal by
          dsimp only [a]
          rw [ENNReal.toReal_sub_of_le (hg₁ x) ENNReal.one_ne_top, ENNReal.toReal_one],
        sub_add_cancel, Complex.ofReal_one, one_mul]
    _ = ⟪scatteringTorusMode L i.val, scatteringTorusMode L j.val⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [scatteringTorusMode_ae L i.val, scatteringTorusMode_ae L j.val] with x hi hj
      rw [hi, hj]
    _ = (1 : Matrix A A ℂ) i j := by
      have h := (orthonormal_scatteringTorusMode L).comp (fun k : A ↦ k.val) Subtype.val_injective
      calc
        _ = if i = j then 1 else 0 := orthonormal_iff_ite.mp h i j
        _ = _ := Matrix.one_apply.symm

end
end BoseEinstein

