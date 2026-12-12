import BoseEinstein.LocalEquilibriumCountableThermalGaussian
import BoseEinstein.LocalEquilibriumDyadicFieldGeometry

/-! # Continuous stationary realization of the physical thermal Gaussian field -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

private theorem has_ae_continuous_thermalGaussian_extension {β : ℝ} (hβ : 0 < β)
    [Countable dyadicFieldLocations] [DecidableEq dyadicFieldLocations] :
    let P := countableThermalGaussianLaw hβ (Subtype.val : dyadicFieldLocations → Position)
    ∃ Y : (dyadicFieldLocations → ℂ) → ContinuousMap Position ℂ, Measurable Y ∧
      ∀ᵐ z ∂(P : Measure (dyadicFieldLocations → ℂ)), ∀ x : dyadicFieldLocations, Y z x = z x := by
  classical
  intro P
  let E (R n : ℕ) :=
    (dyadicFieldEdgeIndices R n).image fun edge ↦ (dyadicFieldEdgeStart n edge, dyadicFieldEdgeEnd n edge)
  let F (z : dyadicFieldLocations → ℂ) (R n : ℕ) :=
    ∀ edge ∈ E R n, dist (z edge.1) (z edge.2) ≤ (9 / 10 : ℝ) ^ n
  have hF (R : ℕ) : ∀ᵐ z ∂(P : Measure (dyadicFieldLocations → ℂ)), ∀ᶠ n in atTop, F z R n := by
    have hMoment (i j : dyadicFieldLocations) :
        (∫⁻ z, edist (z i) (z j) ^ (4 : ℕ) ∂(P : Measure (dyadicFieldLocations → ℂ))) ≤
          (thermalGaussianContinuityConstant β : ℝ≥0∞) * edist (i : Position) j ^ (4 : ℕ) := by
      simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using
        lintegral_edist_countableThermalGaussianLaw_le hβ
          (Subtype.val : dyadicFieldLocations → Position) i j
    have hCard (n : ℕ) : ((E R n).card : ℝ≥0∞) ≤
        (((2 * R + 1) ^ 3 * 25 ^ 3 : ℕ) : ℝ≥0) * (8 : ℝ≥0∞) ^ n := by
      exact_mod_cast Finset.card_image_le.trans (card_dyadicFieldEdgeIndices_le R n)
    have hDist (n : ℕ) (edge : dyadicFieldLocations × dyadicFieldLocations)
        (he : edge ∈ E R n) :
        edist (edge.1 : Position) (edge.2 : Position) ≤
          ((36 : ℝ≥0) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      rw [edist_dist]
      convert ENNReal.ofReal_le_ofReal (dist_dyadicFieldEdge_le hi) using 1
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36), dyadicFieldMesh,
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num [ENNReal.ofReal_div_of_pos]
    have h := ae_eventually_dyadic_edge_increment_le_of_fourth
      (P : Measure (dyadicFieldLocations → ℂ)) (Subtype.val : dyadicFieldLocations → Position)
      (fun i z ↦ z i) (E R) (fun i ↦ measurable_pi_apply i) hMoment hCard hDist
    refine h.mono fun z hz ↦ hz.mono fun n hn edge he ↦ ?_
    have hi := hn edge he
    rw [edist_dist] at hi
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    convert hi using 2
    norm_num [ENNReal.ofReal_div_of_pos]
  let G : Set (dyadicFieldLocations → ℂ) :=
    {z | ∀ R : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F z R n}
  have hG : MeasurableSet G := by
    dsimp only [G, F]
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le ((measurable_pi_apply _).dist (measurable_pi_apply _)) measurable_const
  have hGood : ∀ᵐ z ∂(P : Measure (dyadicFieldLocations → ℂ)), z ∈ G :=
    (ae_all_iff.mpr hF).mono fun _ hz R ↦ eventually_atTop.mp (hz R)
  have hLocal (z : dyadicFieldLocations → ℂ) (hz : z ∈ G) (x : Position) :
      ∃ r > (0 : ℝ), UniformContinuousOn z
        ((Subtype.val : dyadicFieldLocations → Position) ⁻¹' Metric.ball x r) := by
    obtain ⟨R, hR⟩ := exists_nat_gt (‖x‖ + 1)
    have hBound : UniformContinuousOn z {i : dyadicFieldLocations | ‖(i : Position)‖ ≤ (R : ℝ)} := by
      apply dyadicFieldUniformContinuousOn_of_meshBound z R (r := 9 / 10) (by norm_num) (by norm_num)
      filter_upwards [eventually_atTop.mpr (hz (R + 3))] with n hn k l hk hkl
      have he := mem_dyadicFieldEdgeIndices_of_close (R := R + 3) k l (by exact_mod_cast hk) hkl
      have hi := hn (dyadicFieldEdgeStart n (k, l - k), dyadicFieldEdgeEnd n (k, l - k))
        (Finset.mem_image_of_mem _ he)
      simpa only [dyadicFieldEdgeStart, dyadicFieldEdgeEnd, add_sub_cancel] using hi
    refine ⟨1, zero_lt_one, hBound.mono ?_⟩
    intro i hi
    change dist (i : Position) x < 1 at hi
    change ‖(i : Position)‖ ≤ (R : ℝ)
    have hTri := dist_triangle (i : Position) x 0
    rw [dist_zero_right, dist_zero_right] at hTri
    linarith
  obtain ⟨Y, hY, hEq⟩ := exists_measurable_continuousField_extension dense_dyadicFieldLocations
    (fun i z ↦ z i) (fun i ↦ measurable_pi_apply i) hG hLocal
  exact ⟨Y, hY, hGood.mono hEq⟩

/-- The physical thermal Gaussian finite laws are the exact marginals of
a probability measure on continuous fields over the whole position space. -/
theorem exists_continuousThermalGaussianProbability {β : ℝ} (hβ : 0 < β) :
    ∃ μ : ProbabilityMeasure (ContinuousMap Position ℂ),
      ∀ (J : Type) [Fintype J] [DecidableEq J] (x : J → Position),
        (μ : Measure (ContinuousMap Position ℂ)).map (fun φ j ↦ φ (x j)) = thermalComplexGaussian hβ x := by
  classical
  let _ : Countable dyadicFieldLocations := countable_dyadicFieldLocations
  let P := countableThermalGaussianLaw hβ (Subtype.val : dyadicFieldLocations → Position)
  obtain ⟨Y, hY, hCoord⟩ := has_ae_continuous_thermalGaussian_extension hβ
  refine ⟨P.map Y, ?_⟩
  intro J _ _ x
  let eval (φ : ContinuousMap Position ℂ) (j : J) := φ (x j)
  have heval : Measurable eval := .of_eval fun j ↦ ContinuousMap.measurable_eval (x j)
  let a (n : ℕ) (z : dyadicFieldLocations → ℂ) (j : J) := z (dyadicFieldApproximation n (x j))
  have ha (n : ℕ) : Measurable (a n) := .of_eval fun j ↦ measurable_pi_apply _
  let g (z : dyadicFieldLocations → ℂ) := eval (Y z)
  have hg : Measurable g := heval.comp hY
  have hPoint : ∀ᵐ z ∂(P : Measure (dyadicFieldLocations → ℂ)),
      Tendsto (fun n ↦ a n z) atTop (𝓝 (g z)) := by
    filter_upwards [hCoord] with z hz
    refine tendsto_pi_nhds.mpr fun j ↦ ?_
    have h := ((Y z).continuous.tendsto (x j)).comp (tendsto_dyadicFieldApproximation (x j))
    change Tendsto (fun n ↦ Y z (dyadicFieldApproximation n (x j))) atTop (𝓝 (g z j)) at h
    simpa only [hz, a] using h
  let A (n : ℕ) := P.map (a n)
  let G := P.map g
  have hConv : Tendsto A atTop (𝓝 G) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hEval (n : ℕ) : (∫ w, f w ∂(A n : Measure (J → ℂ))) = ∫ z, f (a n z) ∂(P : Measure _) := by
      exact integral_map (ha n).aemeasurable f.continuous.measurable.aestronglyMeasurable
    have hEval₀ : (∫ w, f w ∂(G : Measure (J → ℂ))) = ∫ z, f (g z) ∂(P : Measure _) := by
      exact integral_map hg.aemeasurable f.continuous.measurable.aestronglyMeasurable
    simp only [hEval, hEval₀]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (.of_forall fun n ↦ (f.continuous.measurable.comp (ha n)).aestronglyMeasurable)
      (.of_forall fun n ↦ .of_forall fun z ↦ f.norm_coe_le_norm (a n z))
      (integrable_const ‖f‖) (hPoint.mono fun z hz ↦ (f.continuous.tendsto (g z)).comp hz)
  have hA (n : ℕ) : A n = thermalComplexGaussianProbability hβ
      (fun j ↦ dyadicFieldApproximation n (x j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact countableThermalGaussianLaw_map_coordinates hβ (Subtype.val : dyadicFieldLocations → Position)
      (fun j ↦ dyadicFieldApproximation n (x j))
  have hConv' : Tendsto A atTop (𝓝 (thermalComplexGaussianProbability hβ x)) := by
    rw [show A = (fun n ↦ thermalComplexGaussianProbability hβ
      (fun j ↦ (dyadicFieldApproximation n (x j) : Position))) from funext hA]
    exact tendsto_thermalComplexGaussian_of_tendsto hβ
      (tendsto_pi_nhds.mpr fun j ↦ tendsto_dyadicFieldApproximation (x j))
  have hG : G = thermalComplexGaussianProbability hβ x := tendsto_nhds_unique hConv hConv'
  change ((P : Measure (dyadicFieldLocations → ℂ)).map Y).map eval = _
  rw [Measure.map_map heval hY]
  exact congrArg ProbabilityMeasure.toMeasure hG

/-- The continuous physical thermal Gaussian law at finite positive inverse temperature. -/
def continuousThermalGaussianProbability {β : ℝ} (hβ : 0 < β) :
    ProbabilityMeasure (ContinuousMap Position ℂ) :=
  Classical.choose (exists_continuousThermalGaussianProbability hβ)

theorem continuousThermalGaussianProbability_map_coordinates
    {J : Type} [Fintype J] [DecidableEq J] {β : ℝ} (hβ : 0 < β) (x : J → Position) :
    (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ)).map
      (fun φ j ↦ φ (x j)) = thermalComplexGaussian hβ x :=
  (Classical.choose_spec (exists_continuousThermalGaussianProbability hβ)) J x

/-- The actual law of the continuous thermal field is stationary. -/
theorem continuousThermalGaussianProbability_map_recenter {β : ℝ} (hβ : 0 < β) (y : Position) :
    (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ)).map
      (recenterContinuousField y) = continuousThermalGaussianProbability hβ := by
  classical
  apply continuousFieldMeasure_map_recenter_of_finiteDimensional
  intro S
  rw [continuousThermalGaussianProbability_map_coordinates hβ,
    continuousThermalGaussianProbability_map_coordinates hβ, thermalComplexGaussian_translate]

/-- Global phase rotations preserve the law of the whole continuous field. -/
theorem continuousThermalGaussianProbability_map_rotate {β : ℝ} (hβ : 0 < β) (u : Circle) :
    (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ)).map
      (fun φ ↦ (u : ℂ) • φ) = continuousThermalGaussianProbability hβ := by
  classical
  let μ := continuousThermalGaussianProbability hβ
  have hAct : Measurable (fun φ : ContinuousMap Position ℂ ↦ (u : ℂ) • φ) :=
    ContinuousMap.measurable_iff_eval.mpr fun x ↦
      measurable_const.mul (ContinuousMap.measurable_eval x)
  apply continuousFieldMeasure_eq_of_finiteDimensional
  intro S
  let e (φ : ContinuousMap Position ℂ) (j : S) := φ j
  let rot (z : S → ℂ) (j : S) : ℂ := (u : ℂ) * z j
  have he : Measurable e := .of_eval fun j ↦ ContinuousMap.measurable_eval (j : Position)
  have hRot : Measurable rot := .of_eval fun j ↦ measurable_const.mul (measurable_pi_apply j)
  change ((μ : Measure (ContinuousMap Position ℂ)).map (fun φ ↦ (u : ℂ) • φ)).map e =
    (μ : Measure (ContinuousMap Position ℂ)).map e
  rw [Measure.map_map he hAct, show e ∘ (fun φ ↦ (u : ℂ) • φ) = rot ∘ e from rfl,
    ← Measure.map_map hRot he, continuousThermalGaussianProbability_map_coordinates hβ,
    thermalComplexGaussian_map_rotate]

/-- The one-point law of the continuous realization has the physical ideal
thermal density as its circular Gaussian variance. -/
theorem continuousThermalGaussianProbability_map_eval {β : ℝ} (hβ : 0 < β) (x : Position) :
    (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ)).map
      (fun φ ↦ φ x) = circularGaussian (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))).toNNReal := by
  let e (φ : ContinuousMap Position ℂ) (_ : Unit) := φ x
  have he : Measurable e := .of_eval fun _ ↦ ContinuousMap.measurable_eval x
  have h := continuousThermalGaussianProbability_map_coordinates hβ (fun _ : Unit ↦ x)
  have h' := congrArg (fun μ : Measure (Unit → ℂ) ↦ μ.map (fun z ↦ z ())) h
  rwa [Measure.map_map (measurable_pi_apply ()) he, thermalComplexGaussian_map_eval] at h'

theorem integral_sq_continuousThermalGaussianProbability {β : ℝ} (hβ : 0 < β) (x : Position) :
    let μ : Measure (ContinuousMap Position ℂ) := continuousThermalGaussianProbability hβ
    Integrable (fun φ : ContinuousMap Position ℂ ↦ ‖φ x‖ ^ 2) μ ∧
      (∫ φ : ContinuousMap Position ℂ, ‖φ x‖ ^ 2 ∂μ) = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
  intro μ
  let b := (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))).toNNReal
  let G := circularGaussian b
  let F (z : ℂ) := ‖z‖ ^ 2
  have hF : Measurable F := continuous_norm.pow 2 |>.measurable
  have hG₄ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) G := by
    simpa only [zero_add] using (circularGaussian_shift_fourth b 0).1
  have hG : Integrable F G := ((integrable_const (1 : ℝ)).add hG₄).mono' hF.aestronglyMeasurable
    (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 4
      nlinarith [sq_nonneg (‖z‖ ^ 2 - 1)])
  have hEval : μ.map (fun φ : ContinuousMap Position ℂ ↦ φ x) = G :=
    continuousThermalGaussianProbability_map_eval hβ x
  have he := (ContinuousMap.measurable_eval (Y := ℂ) x).aemeasurable (μ := μ)
  have h := integral_circularGaussian_shift_sq b 0
  have hb : (b : ℝ) = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
    dsimp only [b]
    rw [Real.toNNReal_of_nonneg (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _))]
    rfl
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable he).mp (hEval.symm ▸ hG), ?_⟩
  rw [← integral_map he hF.aestronglyMeasurable, hEval]
  simpa only [zero_add, norm_zero, zero_pow (by decide : 2 ≠ 0), hb] using h

end
end BoseEinstein
