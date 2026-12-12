import BoseEinstein.ScatteringTrialFiniteSpatialMajorant
import BoseEinstein.ScatteringTrialInfiniteFredholmLimit

/-!
# The physical Weyl generating functional equals the full spatial coefficient series
-/

namespace BoseEinstein

open MeasureTheory Filter Set WithLp
open scoped ENNReal Topology BigOperators InnerProductSpace
open private norm_sq_scatteringFiniteThermalDisplacement from BoseEinstein.ScatteringTrialPhysicalFredholmSourceSeries
open private scatteringFiniteMassiveModeWeight_mem_Ioo from BoseEinstein.ScatteringTrialFiniteThermalPosition

noncomputable section

/-- Weighted diagonal spatial loop kernel integral at length `n+1`. -/
def scatteringSpatialWeightedLoop (L : SideLength) (β m : ℝ) (g : Torus L → ℝ≥0∞) (n : ℕ) : ℝ :=
  (∫ X : Fin (n + 1) → Torus L, (∏ i, ((g (X i)).toReal : ℂ)) *
    ∏ i, ((scatteringSpatialThermalKernel L β m (X i) (X (finRotate (n + 1) i))).toReal : ℂ)).re

/-- Weighted spatial chain kernel integral with both endpoints free. -/
def scatteringSpatialWeightedOpen (L : SideLength) (β m : ℝ) (g : Torus L → ℝ≥0∞) (n : ℕ) : ℝ :=
  (∫ X : Fin (n + 1) → Torus L, (∏ i, ((g (X i)).toReal : ℂ)) *
    ∏ i : Fin n, ((scatteringSpatialThermalKernel L β m (X i.castSucc) (X i.succ)).toReal : ℂ)).re

/-- A coefficient of the spatial compound Poisson exponent, with its
unweighted loop and chain masses subtracted. -/
def scatteringSpatialLogTerm (L : SideLength) (β m D : ℝ) (g : Torus L → ℝ≥0∞) (n : ℕ) : ℝ :=
  let z := Real.exp (-(β * m))
  (scatteringSpatialWeightedLoop L β m g n - ∑' k, massiveIdealModeWeight L β m k ^ (n + 1)) / (n + 1) +
    D * (1 - z) ^ 2 * (scatteringSpatialWeightedOpen L β m g n - z ^ n * L.val ^ 3)

set_option maxHeartbeats 800000 in
/-- Each coefficient of the normalized finite series converges to the
physical spatial coefficient of the corresponding list length. -/
theorem tendsto_scatteringSpatialLogTerm (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) {g : Torus L → ℝ≥0∞}
    (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) (n : ℕ) :
    Tendsto (fun N ↦ scatteringFiniteSpatialLogTerm L (scatteringCoherentModeExhaustion N) β m D hg n)
      atTop (𝓝 (scatteringSpatialLogTerm L β m D g n)) := by
  let A := scatteringCoherentModeExhaustion
  let z := Real.exp (-(β * m))
  let q (N : ℕ) (k : A N) := massiveIdealModeWeight L β m k.val
  let S (N : ℕ) := scatteringWeightedFugacity (q N) (scatteringFourierWeight L (A N)
    (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg) (fun _ ↦ tsub_le_self))
  let d (N : ℕ) := (toLp 2 (scatteringFiniteThermalDisplacement L (A N) D) : EuclideanSpace ℂ (A N))
  have hz : 0 < z := Real.exp_pos _
  have hLoop : Tendsto (fun N ↦ ((S N ^ (n + 1)).trace).re) atTop
      (𝓝 (scatteringSpatialWeightedLoop L β m g n)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_integral_scatteringSpatialEdges L hβ m (id : Fin (n + 1) → Fin (n + 1))
        (finRotate (n + 1)) hg hg₁)
    refine h.congr (fun N ↦ ?_)
    exact congrArg Complex.re (scatteringFiniteSpatialLoopCoefficient L (A N) β m hg hg₁ n)
  have hPlain : Tendsto (fun N ↦ ∑ k : A N, q N k ^ (n + 1)) atTop
      (𝓝 (∑' k, massiveIdealModeWeight L β m k ^ (n + 1))) := by
    let f := massiveIdealModeWeight L β m
    have hq (k : Mode) := scatteringFiniteMassiveModeWeight_mem_Ioo L hβ hm k
    have hS : Summable (fun k ↦ f k ^ (n + 1)) :=
      (summable_massiveIdealModeWeight L hβ m).of_nonneg_of_le
        (fun k ↦ pow_nonneg (hq k).1.le _) (fun k ↦ by
          rw [pow_succ']
          exact mul_le_of_le_one_right (hq k).1.le (pow_le_one₀ (hq k).1.le (hq k).2.le))
    exact (hS.hasSum.comp tendsto_scatteringCoherentModeExhaustion).congr (fun N ↦
      (Finset.sum_attach (A N) (fun k ↦ f k ^ (n + 1))).symm)
  have hOpen : Tendsto (fun N ↦ scatteringMatrixQuadratic (S N ^ (n + 1)) (d N)) atTop
      (𝓝 (D * z * scatteringSpatialWeightedOpen L β m g n)) := by
    have h := tendsto_integral_scatteringSpatialEdges L hβ m
      (Fin.castSucc : Fin n → Fin (n + 1)) Fin.succ hg hg₁
    have hR := Complex.continuous_re.continuousAt.tendsto.comp (h.const_mul ((D * z : ℝ) : ℂ))
    have hLim : Tendsto (fun N ↦ scatteringMatrixQuadratic (S N ^ (n + 1)) (d N)) atTop
        (𝓝 (((D * z : ℝ) : ℂ) * (∫ X : Fin (n + 1) → Torus L,
          (∏ i, ((g (X i)).toReal : ℂ)) *
          ∏ i : Fin n, ((scatteringSpatialThermalKernel L β m (X i.castSucc) (X i.succ)).toReal : ℂ))).re) := by
      refine hR.congr (fun N ↦ ?_)
      exact congrArg Complex.re (scatteringFiniteSpatialOpenCoefficient L (A N)
        (scatteringCoherentModeExhaustion_has_zero N) β m hD hg hg₁ n)
    rw [Complex.re_ofReal_mul] at hLim
    exact hLim
  have hNorm (N : ℕ) : ‖d N‖ ^ 2 = D * L.val ^ 3 :=
    norm_sq_scatteringFiniteThermalDisplacement L (A N) (scatteringCoherentModeExhaustion_has_zero N) hD
  have h := ((hLoop.sub hPlain).div_const ((n : ℝ) + 1)).add
    ((hOpen.sub (tendsto_const_nhds (x := z ^ (n + 1) * (D * L.val ^ 3)))).const_mul ((1 - z) ^ 2 / z))
  have hTarget : (scatteringSpatialWeightedLoop L β m g n -
        ∑' k, massiveIdealModeWeight L β m k ^ (n + 1)) / ((n : ℝ) + 1) +
      ((1 - z) ^ 2 / z) * (D * z * scatteringSpatialWeightedOpen L β m g n -
        z ^ (n + 1) * (D * L.val ^ 3)) = scatteringSpatialLogTerm L β m D g n := by
    unfold scatteringSpatialLogTerm
    change _ = _ + D * (1 - z) ^ 2 * (scatteringSpatialWeightedOpen L β m g n - z ^ n * L.val ^ 3)
    congr 1
    rw [pow_succ']
    field_simp [hz.ne']
    ring
  rw [← hTarget]
  exact h.congr (fun N ↦ by rw [scatteringFiniteSpatialLogTerm, hNorm N])

/-- The full massive Weyl position generating functional is the
exponential of the convergent physical spatial loop-and-chain series. -/
theorem lintegral_weylDisplacedThermalPosition_eq_exp_spatialSeries (L : SideLength)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X, ∏ i, g (X.2 i) ∂weylDisplacedThermalPosition L hβ hm D) =
      ENNReal.ofReal (Real.exp (∑' n, scatteringSpatialLogTerm L β m D g n)) := by
  let A := scatteringCoherentModeExhaustion
  let F (X : CoherentPositionConfiguration (Torus L)) := ∏ i, g (X.2 i)
  have hF : Measurable F := measurable_coherentPosition_of_sectors (fun _ ↦
    Finset.measurable_fun_prod Finset.univ (fun i _ ↦ hg.comp (measurable_pi_apply i)))
  have hF₁ (X : CoherentPositionConfiguration (Torus L)) : F X ≤ 1 :=
    Finset.prod_le_one (fun i _ ↦ hg₁ (X.2 i))
  have hSeries := tendsto_tsum_of_dominated_convergence (summable_scatteringSpatialLogMajorant L hβ hm D)
    (tendsto_scatteringSpatialLogTerm L hβ hm hD hg hg₁)
    (Eventually.of_forall (fun N n ↦ norm_scatteringFiniteSpatialLogTerm_le L (A N)
      (scatteringCoherentModeExhaustion_has_zero N) hβ hm hD hg hg₁ n))
  have hLim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp hSeries)
  refine tendsto_nhds_unique (tendsto_lintegral_weylDisplacedThermalTruncatedPosition L hβ hm hF hF₁) ?_
  exact hLim.congr (fun N ↦
    (lintegral_weylDisplacedThermalTruncatedPosition_eq_exp_logSeries L (A N)
      (scatteringCoherentModeExhaustion_has_zero N) hβ hm hD hg hg₁).symm)

end
end BoseEinstein

