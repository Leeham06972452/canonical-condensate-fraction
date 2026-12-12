import BoseEinstein.FreeEndpointKernel
import BoseEinstein.PinnedBridgeSplit
import OAI.Analysis.HardSphere.Bridges.WienerGaussian
import OAI.Analysis.HardSphere.Cutoffs.MeshEvents

/-!
# Lifted Wiener tails for marked segments

The bounds use the sum of the absolute coordinate increments, which dominates
the Euclidean length. They are uniform in the position of the segment and in
its cut time.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set ProbabilityTheory
open OAI.HardSphere.Wiener
open OAI.HardSphere (CoordinatePaths coordinateWiener coordinateBridge)
open OAI.HardSphere.PathCutoff (noiseSize)
open scoped ENNReal NNReal

noncomputable section

/-- The length of the lifted increment, measured by the sum of coordinate lengths. -/
def liftedSeparation (w : CoordinatePaths 1) (u v : Time) : ℝ :=
  ∑ j : Fin 3, |w (0, j) u - w (0, j) v|

/-- The Euclidean length of the lifted increment. -/
def liftedEuclideanSeparation (w : CoordinatePaths 1) (u v : Time) : ℝ :=
  Real.sqrt (∑ j : Fin 3, (w (0, j) u - w (0, j) v) ^ 2)

theorem liftedEuclideanSeparation_le (w : CoordinatePaths 1) (u v : Time) :
    liftedEuclideanSeparation w u v ≤ liftedSeparation w u v := by
  unfold liftedEuclideanSeparation liftedSeparation
  refine (Real.sqrt_le_iff).mpr ⟨Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  simpa only [sq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (Fin 3))) (f := fun j ↦ |w (0, j) u - w (0, j) v|)
      (fun _ _ ↦ abs_nonneg _))

/-- Brownian noise in the convention where a coordinate has variance \(2t\). -/
def scaledWienerPath (t : ℝ) (w : CoordinatePaths 1) : CoordinatePaths 1 :=
  fun j ↦ Real.sqrt (2 * t) • w j

/-- A pinned lift with a given physical displacement and duration. -/
def liftedBridge (L : SideLength) (t : ℝ) (z : ConfigurationDisplacement ⟨1, L⟩)
    (β : CoordinatePaths 1) : CoordinatePaths 1 :=
  fun j ↦ z j • linearPath + scaledWienerPath t β j

@[simp] theorem liftedBridge_apply (L : SideLength) (t : ℝ)
    (z : ConfigurationDisplacement ⟨1, L⟩) (β : CoordinatePaths 1)
    (j : OAI.HardSphere.Direction 1) (u : Time) :
    liftedBridge L t z β j u = (u : ℝ) * z j + Real.sqrt (2 * t) * β j u := by
  simp [liftedBridge, scaledWienerPath, linearPath, mul_comm (z j)]

theorem torusDistance_bridgeTrajectory_le_liftedEuclideanSeparation (L : SideLength) (t : ℝ)
    (X : Configuration ⟨1, L⟩) (z : ConfigurationDisplacement ⟨1, L⟩)
    (β : CoordinatePaths 1) (u v : Time) :
    torusDistance L (bridgeTrajectory ⟨1, L⟩ t ((z, β), X) u 0)
      (bridgeTrajectory ⟨1, L⟩ t ((z, β), X) v 0) ≤
        liftedEuclideanSeparation (liftedBridge L t z β) u v := by
  unfold torusDistance liftedEuclideanSeparation
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [← sq_abs (liftedBridge L t z β (0, j) u - liftedBridge L t z β (0, j) v)]
  apply pow_le_pow_left₀ dist_nonneg _ 2
  let a := (u : ℝ) * z (0, j) + Real.sqrt (2 * t) * β (0, j) u
  let b := (v : ℝ) * z (0, j) + Real.sqrt (2 * t) * β (0, j) v
  simp only [liftedBridge_apply]
  change dist (X 0 j + (a : AddCircle L.val)) (X 0 j + (b : AddCircle L.val)) ≤ |a - b|
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem isOpen_liftedBridge_diameter (L : SideLength) (t R : ℝ) :
    IsOpen {q : ConfigurationDisplacement ⟨1, L⟩ × CoordinatePaths 1 | ∃ u v : Time,
      R < liftedSeparation (liftedBridge L t q.1 q.2) u v} := by
  rw [show {q : ConfigurationDisplacement ⟨1, L⟩ × CoordinatePaths 1 | ∃ u v : Time,
      R < liftedSeparation (liftedBridge L t q.1 q.2) u v} =
      ⋃ u : Time, ⋃ v : Time, {q |
        R < liftedSeparation (liftedBridge L t q.1 q.2) u v} by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]]
  refine isOpen_iUnion fun u ↦ isOpen_iUnion fun v ↦ isOpen_lt continuous_const ?_
  simp only [liftedSeparation, liftedBridge_apply]
  fun_prop

private theorem abs_eval_le (w : C(Time, ℝ)) (u : Time) : |w u| ≤ ‖w‖ := by
  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm w u

private theorem center_norm_le (w : C(Time, ℝ)) : ‖centerAtEndpoint w‖ ≤ 2 * ‖w‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro u
  rw [Real.norm_eq_abs, centerAtEndpoint_apply]
  have h : |(u : ℝ)| ≤ 1 := by rw [abs_of_nonneg u.property.1]; exact u.property.2
  calc
    _ ≤ |w u| + |(u : ℝ) * w 1| := abs_sub _ _
    _ ≤ ‖w‖ + (1 : ℝ) * ‖w‖ := by
      rw [abs_mul]
      exact add_le_add (abs_eval_le w u)
        (mul_le_mul h (abs_eval_le w 1) (abs_nonneg _) zero_le_one)
    _ = _ := by ring

theorem scalarBridge_norm_tail {c : ℝ} {M : ℝ≥0∞}
    (hTail : ∀ a : ℝ, 0 ≤ a →
      wiener {w | a ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-c * a ^ 2)))
    {a : ℝ} (ha : 0 ≤ a) :
    bridgeLaw {w | a ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-c * (a / 2) ^ 2)) := by
  rw [← centerAtEndpoint_preserving.measure_preimage
    (measurableSet_le measurable_const measurable_norm).nullMeasurableSet]
  refine (measure_mono (t := {w : C(Time, ℝ) | a / 2 ≤ ‖w‖}) ?_).trans (hTail _ (by positivity))
  intro w hw
  change a ≤ ‖centerAtEndpoint w‖ at hw
  change a / 2 ≤ ‖w‖
  linarith [hw.trans (center_norm_le w)]

private theorem noiseSize_tail {μ : Measure C(Time, ℝ)} [IsProbabilityMeasure μ]
    {c : ℝ} {M : ℝ≥0∞}
    (hTail : ∀ a : ℝ, 0 ≤ a →
      μ {w | a ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-c * a ^ 2)))
    {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi (fun _ : OAI.HardSphere.Direction 1 ↦ μ))
      {w | a ≤ noiseSize w} ≤ (3 * M) * ENNReal.ofReal (Real.exp (-c * (a / 3) ^ 2)) := by
  let A : Set C(Time, ℝ) := {w | a / 3 ≤ ‖w‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_norm
  have hsub : {w | a ≤ noiseSize w} ⊆
      ⋃ j : Fin 3, (fun w : CoordinatePaths 1 ↦ w (0, j)) ⁻¹' A := by
    intro w hw
    by_contra h
    have hj (j : Fin 3) : ‖w (0, j)‖ < a / 3 := by
      apply lt_of_not_ge
      intro hle
      exact h (mem_iUnion.mpr ⟨j, hle⟩)
    have hsum := Finset.sum_lt_sum (fun j _ ↦ (hj j).le)
      ⟨(0 : Fin 3), Finset.mem_univ _, hj 0⟩
    have hx : a ≤ ∑ j : Fin 3, ‖w (0, j)‖ := hw
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    linarith
  let ν := Measure.pi (fun _ : OAI.HardSphere.Direction 1 ↦ μ)
  calc
    _ ≤ ν (⋃ j : Fin 3, (fun w : CoordinatePaths 1 ↦ w (0, j)) ⁻¹' A) := measure_mono hsub
    _ ≤ ∑' j : Fin 3, ν ((fun w : CoordinatePaths 1 ↦ w (0, j)) ⁻¹' A) := measure_iUnion_le _
    _ = ∑' _ : Fin 3, μ A := by
      congr 1
      funext j
      have hEval := measurePreserving_eval (fun _ : OAI.HardSphere.Direction 1 ↦ μ) (0, j)
      exact hEval.measure_preimage hA.nullMeasurableSet
    _ ≤ ∑' _ : Fin 3, M * ENNReal.ofReal (Real.exp (-c * (a / 3) ^ 2)) :=
      ENNReal.tsum_le_tsum (fun _ ↦ hTail _ (by positivity))
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul, ← mul_assoc]

private theorem scaledWiener_separation_le (t : ℝ) (w : CoordinatePaths 1) (u v : Time) :
    liftedSeparation (scaledWienerPath t w) u v ≤
      (2 * Real.sqrt (2 * t)) * noiseSize w := by
  unfold liftedSeparation noiseSize
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [scaledWienerPath, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2 * t) * (|w (0, j) u| + |w (0, j) v|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 * t) * (‖w (0, j)‖ + ‖w (0, j)‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (abs_eval_le _ _) (abs_eval_le _ _))
        (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- A single bound controls displacements from any cut and the full lifted diameter. -/
theorem exists_wiener_liftedDiameter_tail :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧ ∀ {t R : ℝ}, 0 < t → 0 ≤ R →
      coordinateWiener 1 {w | ∃ u v : Time, R < liftedSeparation (scaledWienerPath t w) u v}
        ≤ M * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := wiener_norm_gaussian_tail
  refine ⟨c / 72, 3 * M, by positivity,
    ENNReal.mul_lt_top (by norm_num) hM, ?_⟩
  intro t R ht hR
  let σ := Real.sqrt (2 * t)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ₂ : σ ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  let a := R / (2 * σ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsub : {w | ∃ u v : Time, R < liftedSeparation (scaledWienerPath t w) u v} ⊆
      {w | a ≤ noiseSize w} := by
    rintro w ⟨u, v, huv⟩
    apply (div_le_iff₀ (by positivity : 0 < 2 * σ)).mpr
    rw [mul_comm]
    exact huv.le.trans (scaledWiener_separation_le t w u v)
  have he : -c * (a / 3) ^ 2 = -(c / 72) * R ^ 2 / t := by
    dsimp only [a]
    rw [div_pow, div_pow, mul_pow, hσ₂]
    field_simp
    ring
  exact (measure_mono hsub).trans (by simpa only [coordinateWiener, he] using noiseSize_tail hTail ha)

/-- The free Wiener probability of a large displacement from any fixed cut time. -/
theorem exists_wiener_cutDisplacement_tail :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧ ∀ {t R : ℝ}, 0 < t → 0 ≤ R →
      ∀ u : Time, coordinateWiener 1 {w | ∃ v : Time,
        R < liftedSeparation (scaledWienerPath t w) u v}
        ≤ M * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := exists_wiener_liftedDiameter_tail
  refine ⟨c, M, hc, hM, ?_⟩
  intro t R ht hR u
  apply (measure_mono (t := {w | ∃ s v : Time,
    R < liftedSeparation (scaledWienerPath t w) s v}) ?_).trans (hTail ht hR)
  rintro w ⟨v, hv⟩
  exact ⟨u, v, hv⟩


/-- The deterministic part contributes at most the lifted endpoint displacement. -/
def liftedEndpointDisplacement (L : SideLength)
    (z : ConfigurationDisplacement ⟨1, L⟩) : ℝ :=
  ∑ j : Fin 3, |z (0, j)|

theorem liftedBridge_separation_le (L : SideLength) (t : ℝ)
    (z : ConfigurationDisplacement ⟨1, L⟩) (β : CoordinatePaths 1) (u v : Time) :
    liftedSeparation (liftedBridge L t z β) u v ≤
      liftedEndpointDisplacement L z + (2 * Real.sqrt (2 * t)) * noiseSize β := by
  have htime : |(u : ℝ) - (v : ℝ)| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [u.property.1, v.property.2],
      by linarith [u.property.2, v.property.1]⟩
  calc
    _ ≤ liftedEndpointDisplacement L z + liftedSeparation (scaledWienerPath t β) u v := by
      unfold liftedSeparation liftedEndpointDisplacement
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      simp only [liftedBridge_apply, scaledWienerPath, ContinuousMap.smul_apply, smul_eq_mul]
      rw [show (u : ℝ) * z (0, j) + Real.sqrt (2 * t) * β (0, j) u -
        ((v : ℝ) * z (0, j) + Real.sqrt (2 * t) * β (0, j) v) =
        ((u : ℝ) - (v : ℝ)) * z (0, j) +
          (Real.sqrt (2 * t) * β (0, j) u - Real.sqrt (2 * t) * β (0, j) v) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) htime
    _ ≤ _ := add_le_add le_rfl (scaledWiener_separation_le t β u v)

/-- Gaussian bound for a pinned segment's lifted diameter above the length of its chord. -/
theorem exists_bridge_liftedDiameter_tail :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧ ∀ {t R : ℝ}, 0 < t → 0 ≤ R →
      ∀ (L : SideLength) (z : ConfigurationDisplacement ⟨1, L⟩),
        coordinateBridge 1 {β | ∃ u v : Time,
          liftedEndpointDisplacement L z + R < liftedSeparation (liftedBridge L t z β) u v}
          ≤ M * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := wiener_norm_gaussian_tail
  have hScalar (a : ℝ) (ha : 0 ≤ a) :
      bridgeLaw {w | a ≤ ‖w‖} ≤ M * ENNReal.ofReal (Real.exp (-(c / 4) * a ^ 2)) := by
    rw [show -(c / 4) * a ^ 2 = -c * (a / 2) ^ 2 by ring]
    exact scalarBridge_norm_tail hTail ha
  refine ⟨c / 288, 3 * M, by positivity,
    ENNReal.mul_lt_top (by norm_num) hM, ?_⟩
  intro t R ht hR L z
  let σ := Real.sqrt (2 * t)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ₂ : σ ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  let a := R / (2 * σ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsub : {β | ∃ u v : Time,
      liftedEndpointDisplacement L z + R < liftedSeparation (liftedBridge L t z β) u v} ⊆
      {β | a ≤ noiseSize β} := by
    rintro β ⟨u, v, huv⟩
    apply (div_le_iff₀ (by positivity : 0 < 2 * σ)).mpr
    have h := huv.le.trans (liftedBridge_separation_le L t z β u v)
    change liftedEndpointDisplacement L z + R ≤ liftedEndpointDisplacement L z +
      (2 * σ) * noiseSize β at h
    rw [mul_comm]
    exact (add_le_add_iff_left _).mp h
  have he : -(c / 4) * (a / 3) ^ 2 = -(c / 288) * R ^ 2 / t := by
    dsimp only [a]
    rw [div_pow, div_pow, mul_pow, hσ₂]
    field_simp
    ring
  exact (measure_mono hsub).trans (by simpa only [coordinateBridge, he] using noiseSize_tail hScalar ha)

/-- The same pinned estimate controls a displacement from any fixed cut time. -/
theorem exists_bridge_cutDisplacement_tail :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧ ∀ {t R : ℝ}, 0 < t → 0 ≤ R →
      ∀ (L : SideLength) (z : ConfigurationDisplacement ⟨1, L⟩) (u : Time),
        coordinateBridge 1 {β | ∃ v : Time,
          liftedEndpointDisplacement L z + R < liftedSeparation (liftedBridge L t z β) u v}
          ≤ M * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) := by
  obtain ⟨c, M, hc, hM, hTail⟩ := exists_bridge_liftedDiameter_tail
  refine ⟨c, M, hc, hM, ?_⟩
  intro t R ht hR L z u
  apply (measure_mono (t := {β | ∃ s v : Time, liftedEndpointDisplacement L z + R <
    liftedSeparation (liftedBridge L t z β) s v}) ?_).trans (hTail ht hR L z)
  rintro β ⟨v, hv⟩
  exact ⟨u, v, hv⟩


private theorem gaussianPDF_broaden {t : ℝ} (ht : 0 < t) (x : ℝ) :
    gaussianPDF 0 (2 * t).toNNReal x ≤
      2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (8 * t))) *
        gaussianPDF 0 (2 * (2 * t)).toNNReal x := by
  have htwo : Real.sqrt (2 : ℝ) ≤ 2 := by
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hNorm :
      Real.sqrt (2 * Real.pi * (2 * (2 * t))) =
        Real.sqrt 2 * Real.sqrt (2 * Real.pi * (2 * t)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hExp :
      -(x ^ 2) / (2 * (2 * t)) =
        -(x ^ 2) / (8 * t) + -(x ^ 2) / (2 * (2 * (2 * t))) := by
    field_simp
    ring
  have hEq : gaussianPDFReal 0 (2 * t).toNNReal x =
      Real.sqrt 2 * (Real.exp (-x ^ 2 / (8 * t)) *
        gaussianPDFReal 0 (2 * (2 * t)).toNNReal x) := by
    simp only [gaussianPDFReal, sub_zero, Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * t),
      Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (2 * t))]
    rw [hNorm, hExp, Real.exp_add, mul_inv_rev]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [gaussianPDF, hEq]
  calc
    _ ≤ ENNReal.ofReal (2 * (Real.exp (-x ^ 2 / (8 * t)) *
        gaussianPDFReal 0 (2 * (2 * t)).toNNReal x)) := by
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htwo
        (mul_nonneg (Real.exp_nonneg _) (gaussianPDFReal_nonneg ..)))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc]
      norm_num [gaussianPDF]

private theorem displacementPDF_broaden (L : SideLength) {t : ℝ} (ht : 0 < t)
    (z : ConfigurationDisplacement ⟨1, L⟩) :
    displacementPDF ⟨1, L⟩ t z ≤
      8 * ENNReal.ofReal (Real.exp (-(∑ j : Fin 3, z (0, j) ^ 2) / (8 * t))) *
        displacementPDF ⟨1, L⟩ (2 * t) z := by
  unfold displacementPDF
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_one]
  calc
    _ ≤ ∏ j : Fin 3,
        (2 * ENNReal.ofReal (Real.exp (-z (0, j) ^ 2 / (8 * t))) *
          gaussianPDF 0 (2 * (2 * t)).toNNReal (z (0, j))) :=
      Finset.prod_le_prod (fun j _ ↦ gaussianPDF_broaden ht _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
        ← Finset.sum_div, Finset.sum_neg_distrib]
      norm_num

private theorem displacementPDF_broaden_le (L : SideLength) {t R : ℝ} (ht : 0 < t)
    (z : ConfigurationDisplacement ⟨1, L⟩)
    (hR : 0 ≤ R) (h : R / 2 ≤ liftedEndpointDisplacement L z) :
    displacementPDF ⟨1, L⟩ t z ≤
      8 * ENNReal.ofReal (Real.exp (-(1 / 288 : ℝ) * R ^ 2 / t)) *
        displacementPDF ⟨1, L⟩ (2 * t) z := by
  have hexists : ∃ j : Fin 3, R / 6 ≤ |z (0, j)| := by
    by_contra! hsmall
    have hsum := Finset.sum_lt_sum (fun j _ ↦ (hsmall j).le)
      ⟨(0 : Fin 3), Finset.mem_univ _, hsmall 0⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    unfold liftedEndpointDisplacement at h
    linarith
  obtain ⟨j, hj⟩ := hexists
  have hsq : (R / 6) ^ 2 ≤ ∑ k : Fin 3, z (0, k) ^ 2 := by
    have hj' := pow_le_pow_left₀ (show 0 ≤ R / 6 by positivity) hj 2
    rw [sq_abs] at hj'
    exact hj'.trans (Finset.single_le_sum (fun k _ ↦ sq_nonneg (z (0, k))) (Finset.mem_univ j))
  refine (displacementPDF_broaden L ht z).trans ?_
  have hExp : ENNReal.ofReal (Real.exp (-(∑ j : Fin 3, z (0, j) ^ 2) / (8 * t))) ≤
      ENNReal.ofReal (Real.exp (-(1 / 288 : ℝ) * R ^ 2 / t)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [show -(1 / 288 : ℝ) * R ^ 2 / t = -((R / 6) ^ 2) / (8 * t) by ring]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  exact mul_le_mul' (mul_le_mul' le_rfl hExp) le_rfl

/-- Unnormalized bridge mass of a test on a lift, summed over all possible windings. -/
def liftedBridgeEndpointMass (L : SideLength) (t : ℝ)
    (A : ConfigurationDisplacement ⟨1, L⟩ → Set (CoordinatePaths 1))
    (p : LabelledEndpoints ⟨1, L⟩) : ℝ≥0∞ :=
  ∑' n : Direction ⟨1, L⟩ → ℤ,
    displacementPDF ⟨1, L⟩ t (windingDisplacement ⟨1, L⟩ p n) *
      coordinateBridge 1 (A (windingDisplacement ⟨1, L⟩ p n))

theorem liftedBridgeEndpointMass_mono (L : SideLength) (t : ℝ)
    {A B : ConfigurationDisplacement ⟨1, L⟩ → Set (CoordinatePaths 1)}
    (h : ∀ z, A z ⊆ B z) (p : LabelledEndpoints ⟨1, L⟩) :
    liftedBridgeEndpointMass L t A p ≤ liftedBridgeEndpointMass L t B p :=
  ENNReal.tsum_le_tsum (fun n ↦ mul_le_mul' le_rfl (measure_mono (h (windingDisplacement ⟨1, L⟩ p n))))

theorem measurable_liftedBridgeEndpointMass (L : SideLength) (t : ℝ)
    {A : ConfigurationDisplacement ⟨1, L⟩ → Set (CoordinatePaths 1)}
    (hA : MeasurableSet {q : ConfigurationDisplacement ⟨1, L⟩ × CoordinatePaths 1 | q.2 ∈ A q.1}) :
    Measurable (liftedBridgeEndpointMass L t A) := by
  have hSlice : Measurable (fun z ↦ coordinateBridge 1 (A z)) :=
    measurable_measure_prodMk_left hA
  refine Measurable.tsum fun n ↦ ?_
  have hWinding := measurable_windingDisplacement (⟨1, L⟩ : Box) n
  exact ((measurable_displacementPDF (⟨1, L⟩ : Box) t).comp hWinding).mul
    (hSlice.comp hWinding)

theorem measurable_liftedBridgeEndpointMass_diameter (L : SideLength) (t R : ℝ) :
    Measurable (liftedBridgeEndpointMass L t
      (fun z ↦ {β | ∃ u v : Time, R < liftedSeparation (liftedBridge L t z β) u v})) :=
  measurable_liftedBridgeEndpointMass L t (isOpen_liftedBridge_diameter L t R).measurableSet

/-- The unnormalized torus bridge tail is dominated by a broader free heat
kernel times an exponential in the squared threshold divided by the duration. -/
theorem exists_liftedBridgeEndpointMass_diameter_tail :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ {t R : ℝ}, 0 < t → 0 ≤ R →
      ∀ (L : SideLength) (p : LabelledEndpoints ⟨1, L⟩),
        liftedBridgeEndpointMass L t
          (fun z ↦ {β | ∃ u v : Time, R < liftedSeparation (liftedBridge L t z β) u v}) p ≤
          C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) *
            freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0) := by
  obtain ⟨c₀, M, hc₀, hM, hPinned⟩ := exists_bridge_liftedDiameter_tail
  let c := min (c₀ / 4) (1 / 288 : ℝ)
  let C : ℝ≥0∞ := 8 * (M + 1)
  refine ⟨c, C, lt_min (by positivity) (by norm_num),
    ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hM, by norm_num⟩), ?_⟩
  intro t R ht hR L p
  let e := ENNReal.ofReal (Real.exp (-c * R ^ 2 / t))
  have hExp (a : ℝ) (ha : c ≤ a) : ENNReal.ofReal (Real.exp (-a * R ^ 2 / t)) ≤ e :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg R)) ht.le))
  have hTerm (z : ConfigurationDisplacement ⟨1, L⟩) :
      displacementPDF ⟨1, L⟩ t z *
          coordinateBridge 1 {β | ∃ u v : Time, R < liftedSeparation (liftedBridge L t z β) u v} ≤
        (C * e) * displacementPDF ⟨1, L⟩ (2 * t) z := by
    let g := displacementPDF ⟨1, L⟩ (2 * t) z
    let A : Set (CoordinatePaths 1) :=
      {β | ∃ u v : Time, R < liftedSeparation (liftedBridge L t z β) u v}
    change displacementPDF ⟨1, L⟩ t z * coordinateBridge 1 A ≤ (C * e) * g
    by_cases h : R / 2 ≤ liftedEndpointDisplacement L z
    · have hA : coordinateBridge 1 A ≤ 1 := prob_le_one
      have hD := (displacementPDF_broaden_le L ht z hR h).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hExp _ (min_le_right _ _)) zero_le) zero_le)
      calc
        _ ≤ (8 * e * g) * 1 := mul_le_mul' hD hA
        _ ≤ _ := by
          rw [mul_one]
          gcongr
          change (8 : ℝ≥0∞) ≤ 8 * (M + 1)
          simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ≥0∞) ≤ M + 1 by simp) (show (0 : ℝ≥0∞) ≤ 8 by simp)
    · have hSub : A ⊆ {β | ∃ u v : Time, liftedEndpointDisplacement L z + R / 2 <
          liftedSeparation (liftedBridge L t z β) u v} := by
        rintro β ⟨u, v, huv⟩
        have hR' : liftedEndpointDisplacement L z + R / 2 ≤ R := by linarith [lt_of_not_ge h]
        exact ⟨u, v, hR'.trans_lt huv⟩
      have hA : coordinateBridge 1 A ≤ M * e := by
        apply (measure_mono hSub).trans ((hPinned ht (by positivity) L z).trans ?_)
        rw [show -c₀ * (R / 2) ^ 2 / t = -(c₀ / 4) * R ^ 2 / t by ring]
        exact mul_le_mul_of_nonneg_left (hExp _ (min_le_left _ _)) zero_le
      have hD : displacementPDF ⟨1, L⟩ t z ≤ 8 * g := by
        apply (displacementPDF_broaden L ht z).trans
        have hExp' : ENNReal.ofReal (Real.exp (-(∑ j : Fin 3, z (0, j) ^ 2) / (8 * t))) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Finset.sum_nonneg (fun j _ ↦ sq_nonneg (z (0, j))))) (by positivity))
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hExp' (show (0 : ℝ≥0∞) ≤ 8 by simp)) (show 0 ≤ g by simp)
      calc
        _ ≤ (8 * g) * (M * e) := mul_le_mul' hD hA
        _ = ((8 * M) * e) * g := by ac_rfl
        _ ≤ _ := by
          have hM' : M ≤ M + 1 := le_self_add
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hM') le_rfl) le_rfl
  have hHeat : (∑' n : Direction ⟨1, L⟩ → ℤ,
      displacementPDF ⟨1, L⟩ (2 * t) (windingDisplacement ⟨1, L⟩ p n)) =
      freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0) := by
    have h := bridgeEndpointKernel_const_one_eq_prod (⟨1, L⟩ : Box) (2 * t) p
    simpa [bridgeEndpointKernel, bridgeWeightAverage, Fin.prod_univ_one] using h
  unfold liftedBridgeEndpointMass
  calc
    _ ≤ ∑' n : Direction ⟨1, L⟩ → ℤ,
        (C * e) * displacementPDF ⟨1, L⟩ (2 * t) (windingDisplacement ⟨1, L⟩ p n) :=
      ENNReal.tsum_le_tsum (fun n ↦ hTerm (windingDisplacement ⟨1, L⟩ p n))
    _ = _ := by rw [ENNReal.tsum_mul_left, hHeat]


/-- The same pointwise heat-kernel majorant applies to displacements from a
specified cut, including the center of a marked segment. -/
theorem exists_liftedBridgeEndpointMass_cutDisplacement_tail :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ {t R : ℝ}, 0 < t → 0 ≤ R →
      ∀ (L : SideLength) (p : LabelledEndpoints ⟨1, L⟩) (u : Time),
        liftedBridgeEndpointMass L t
          (fun z ↦ {β | ∃ v : Time, R < liftedSeparation (liftedBridge L t z β) u v}) p ≤
          C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) *
            freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_liftedBridgeEndpointMass_diameter_tail
  refine ⟨c, C, hc, hC, ?_⟩
  intro t R ht hR L p u
  refine le_trans ?_ (hTail ht hR L p)
  apply liftedBridgeEndpointMass_mono
  rintro z β ⟨v, hv⟩
  exact ⟨u, v, hv⟩

/-- At the marked duration, a diameter above one eighth of the site scale
has the small prefactor \(\exp(-c/t_0)\), uniformly in the torus endpoints. -/
theorem exists_markedDuration_diameter_tail :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ {P₁ t₀ r a : ℝ}, 0 < P₁ → 0 < t₀ →
      0 < r → 0 < a → P₁ ≤ a * t₀ * r ^ 2 → ∀ (L : SideLength) (p : LabelledEndpoints ⟨1, L⟩),
        liftedBridgeEndpointMass L P₁
          (fun z ↦ {β | ∃ u v : Time, r / 8 < liftedEuclideanSeparation (liftedBridge L P₁ z β) u v}) p ≤
          C * ENNReal.ofReal (Real.exp (-c / (a * t₀))) *
            freeTorusHeatKernel L (2 * P₁) (p.1 0) (p.2 0) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_liftedBridgeEndpointMass_diameter_tail
  refine ⟨c / 64, C, by positivity, hC, ?_⟩
  intro P₁ t₀ r a hP₁ ht₀ hr ha htime L p
  refine (liftedBridgeEndpointMass_mono L P₁
    (B := fun z ↦ {β | ∃ u v : Time, r / 8 < liftedSeparation (liftedBridge L P₁ z β) u v}) ?_ p).trans ?_
  · rintro z β ⟨u, v, huv⟩
    exact ⟨u, v, huv.trans_le (liftedEuclideanSeparation_le _ _ _)⟩
  refine (hTail hP₁ (show 0 ≤ r / 8 by positivity) L p).trans ?_
  have hK : -c * (r / 8) ^ 2 / P₁ ≤ -(c / 64) / (a * t₀) := by
    apply (div_le_iff₀ hP₁).mpr
    have hneg : -(c / 64) / (a * t₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (mul_nonneg ha.le ht₀.le)
    have h := mul_le_mul_of_nonpos_left htime hneg
    calc
      _ = (-(c / 64) / (a * t₀)) * (a * t₀ * r ^ 2) := by field_simp; ring
      _ ≤ _ := h
  exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hK))) le_rfl

end
end BoseEinstein.MarkedSegment
