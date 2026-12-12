import OAI.Analysis.HardSphere.Bridges.BridgeNoise

/-!
# A pinned arm against frozen paths

Equal-phase contacts outside the endpoint buffers are covered by a finite
mesh. The normalized times of the arm and the frozen path can differ.
Separated pins and the buffer modulus rule out contact in the buffers.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

variable {F J E Ω : Type*} [PseudoMetricSpace E]

/-- The equal-phase comparisons and a finite mesh of the interior overlaps.
Each mesh point specifies both clocks. The two buffered alternatives use
the frozen ends on the same side of a cut as the arm. -/
structure OpenArmBathMesh (F J : Type*) where
  overlap : F → Time → Time → Prop
  frozenPin : F → Bool → Time
  piece : J → F
  armTime : J → Time
  frozenTime : J → Time

/-- Contact at a pair of equal-phase times in the specified overlaps. -/
def OpenArmBathMesh.contacts (m : OpenArmBathMesh F J) (arm : Ω → Time → E)
    (frozen : F → Time → E) (radius : ℝ) : Set Ω :=
  {ω | ∃ i s v, m.overlap i s v ∧ dist (arm ω s) (frozen i v) ≤ radius}

/-- The contact event at one mesh point, allowing an error allowance for
the oscillations of the arm and the frozen path. -/
def OpenArmBathMesh.sample (m : OpenArmBathMesh F J) (arm : Ω → Time → E)
    (frozen : F → Time → E) (radius : ℝ) (j : J) : Set Ω :=
  {ω | dist (arm ω (m.armTime j)) (frozen (m.piece j) (m.frozenTime j)) ≤ radius}

/-- The mesh covers all contacts among accepted arms. The endpoint
modulus may be weaker than the interior mesh modulus. -/
theorem OpenArmBathMesh.contact_subset_samples (m : OpenArmBathMesh F J)
    (arm : Ω → Time → E) (frozen : F → Time → E) (good : Set Ω)
    (a x : E) {armBuffer frozenBuffer gap : ℝ} (armStep frozenStep : ℝ)
    {radius pinError oscillation : ℝ} (hSep : radius + 2 * pinError < gap)
    (hCover : ∀ i s v, m.overlap i s v →
      ((s : ℝ) ≤ armBuffer ∧ |(v : ℝ) - (m.frozenPin i false : ℝ)| ≤ frozenBuffer ∧
        gap ≤ dist a (frozen i (m.frozenPin i false))) ∨
      (1 - armBuffer ≤ (s : ℝ) ∧ |(v : ℝ) - (m.frozenPin i true : ℝ)| ≤ frozenBuffer ∧
        gap ≤ dist x (frozen i (m.frozenPin i true))) ∨
      ∃ j, m.piece j = i ∧ |(s : ℝ) - (m.armTime j : ℝ)| ≤ armStep ∧
        |(v : ℝ) - (m.frozenTime j : ℝ)| ≤ frozenStep)
    (hArmPins : ∀ ω ∈ good, (∀ s : Time, (s : ℝ) ≤ armBuffer → dist a (arm ω s) ≤ pinError) ∧
      (∀ s : Time, 1 - armBuffer ≤ (s : ℝ) → dist x (arm ω s) ≤ pinError))
    (hFrozenPins : ∀ i b (v : Time), |(v : ℝ) - (m.frozenPin i b : ℝ)| ≤ frozenBuffer →
      dist (frozen i v) (frozen i (m.frozenPin i b)) ≤ pinError)
    (hArmStep : ∀ ω ∈ good, ∀ s q : Time, |(s : ℝ) - (q : ℝ)| ≤ armStep →
      dist (arm ω q) (arm ω s) ≤ oscillation)
    (hFrozenStep : ∀ i (v q : Time), |(v : ℝ) - (q : ℝ)| ≤ frozenStep →
      dist (frozen i v) (frozen i q) ≤ oscillation) :
    good ∩ m.contacts arm frozen radius ⊆ ⋃ j, m.sample arm frozen (radius + 2 * oscillation) j := by
  rintro ω ⟨hGood, i, s, v, hPhase, hContact⟩
  have pinImpossible (p : E) (q : Time) (hGap : gap ≤ dist p (frozen i q))
      (hp : dist p (arm ω s) ≤ pinError) (hq : dist (frozen i v) (frozen i q) ≤ pinError) : False := by
    have hTriangle := dist_triangle p (arm ω s) (frozen i q)
    have hTriangle' := dist_triangle (arm ω s) (frozen i v) (frozen i q)
    linarith
  rcases hCover i s v hPhase with h | h | ⟨j, rfl, hs, hv⟩
  · exact (pinImpossible a _ h.2.2 ((hArmPins ω hGood).1 s h.1)
      (hFrozenPins i false v h.2.1)).elim
  · exact (pinImpossible x _ h.2.2 ((hArmPins ω hGood).2 s h.1)
      (hFrozenPins i true v h.2.1)).elim
  · apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change dist (arm ω (m.armTime j)) (frozen (m.piece j) (m.frozenTime j)) ≤ _
    have hTriangle := dist_triangle (arm ω (m.armTime j)) (arm ω s)
      (frozen (m.piece j) (m.frozenTime j))
    have hTriangle' := dist_triangle (arm ω s) (frozen (m.piece j) v)
      (frozen (m.piece j) (m.frozenTime j))
    linarith [hArmStep ω hGood s (m.armTime j) hs,
      hFrozenStep (m.piece j) v (m.frozenTime j) hv]

omit [PseudoMetricSpace E] in
/-- A Gaussian cube bound uniform in the mean and the center of the cube. -/
theorem gaussianPi_apply_cube_le (q c : Point) {v : ℝ≥0} (hv : 0 < v)
    {radius : ℝ} (hr : 0 ≤ radius) :
    (Measure.pi fun j : Fin 3 ↦ gaussianReal (q j) v) (cube c radius) ≤
      ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ 3) := by
  let C := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hPDF (i : Fin 3) (y : ℝ) : gaussianPDFReal (q i) v y ≤ C := by
    rw [gaussianPDFReal]
    exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hDensity (y : Point) : gaussianDensity q v y ≤ C ^ 3 := by
    unfold gaussianDensity
    calc
      _ ≤ ∏ _i : Fin 3, C := Finset.prod_le_prod₀ (fun i _ ↦ gaussianPDFReal_nonneg _ _ _) (fun i _ ↦ hPDF i _)
      _ = _ := by simp
  have hCube : MeasurableSet (cube c radius) := measurableSet_Icc
  rw [gaussian_pi_density q hv.ne', withDensity_apply _ hCube]
  calc
    _ ≤ ∫⁻ _ in cube c radius, ENNReal.ofReal (C ^ 3) :=
      lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hDensity y)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, cube_volume c hr, ← ENNReal.ofReal_mul (pow_nonneg hC _)]
      congr 1
      ring

/-- A one-time concentration estimate for a lifted three-dimensional
bridge, uniform in the two endpoints and the center of the test ball. -/
theorem openArm_bridge_eval_ball_le (t : ℝ) (a x c : Point) (s : Time)
    {varianceFloor radius : ℝ} (hFloor : 0 < varianceFloor)
    (hv : varianceFloor ≤ (legVariance t s : ℝ)) (hr : 0 ≤ radius) :
    OAI.HardSphere.Bridge.law {β | dist (leg t a x β s) c ≤ radius} ≤
      ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * varianceFloor))⁻¹) ^ 3) := by
  have hv' : 0 < legVariance t s := NNReal.coe_pos.mp (hFloor.trans_le hv)
  have hSub : {β | dist (leg t a x β s) c ≤ radius} ⊆
      (fun β ↦ leg t a x β s) ⁻¹' cube c radius := by
    intro β hβ
    change dist (leg t a x β s) c ≤ radius at hβ
    rw [dist_eq_norm] at hβ
    have hCoord (j : Fin 3) : |leg t a x β s j - c j| ≤ radius :=
      (norm_le_pi_norm (leg t a x β s - c) j).trans hβ
    change c - (fun _ ↦ radius) ≤ leg t a x β s ∧ leg t a x β s ≤ c + (fun _ ↦ radius)
    exact ⟨fun j ↦ by have h := (abs_le.mp (hCoord j)).1; dsimp; linarith,
      fun j ↦ by have h := (abs_le.mp (hCoord j)).2; dsimp; linarith⟩
  calc
    _ ≤ OAI.HardSphere.Bridge.law ((fun β ↦ leg t a x β s) ⁻¹' cube c radius) := measure_mono hSub
    _ = (Measure.pi fun j : Fin 3 ↦ gaussianReal (mean a x s j) (legVariance t s)) (cube c radius) := by
      have hCube : MeasurableSet (cube c radius) := measurableSet_Icc
      rw [← Measure.map_apply (leg_eval_measurable t a x s) hCube, position_law]
    _ ≤ ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * (legVariance t s : ℝ)))⁻¹) ^ 3) :=
      gaussianPi_apply_cube_le _ _ hv' hr
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hπ : 0 ≤ 2 * Real.pi := by positivity
      have hRoot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv hπ)
      have hRoot₀ : 0 < Real.sqrt (2 * Real.pi * varianceFloor) := by positivity
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (inv_le_inv₀ (hRoot₀.trans_le hRoot) hRoot₀ |>.2 hRoot)
          (by positivity)) 3

/-- A buffer of relative duration `b` gives variance at least `t*b`
throughout the retained arm interval. -/
theorem openArm_bridge_variance_ge {t b : ℝ} (ht : 0 ≤ t)
    (s : Time) (hLo : b ≤ (s : ℝ)) (hHi : b ≤ 1 - (s : ℝ)) :
    t * b ≤ (legVariance t s : ℝ) := by
  rw [legVariance_val ht]
  suffices h : b ≤ 2 * (s : ℝ) * (1 - (s : ℝ)) by
    nlinarith [mul_le_mul_of_nonneg_left h ht]
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · nlinarith [mul_nonneg s.property.1 (show 0 ≤ 1 - 2 * (s : ℝ) by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (show 0 ≤ 2 * (s : ℝ) - 1 by linarith)]

/-- Union bound over all sampled frozen paths. In particular, a budget of
`B` visitors with at most `M` samples per visitor allows `B*M` summands. -/
theorem OpenArmBathMesh.measure_samples_le [Fintype J] (m : OpenArmBathMesh F J)
    (t : ℝ) (a x : Point) (frozen : F → Time → Point) {varianceFloor radius : ℝ}
    (hFloor : 0 < varianceFloor) (hVar : ∀ j, varianceFloor ≤ (legVariance t (m.armTime j) : ℝ))
    (hr : 0 ≤ radius) :
    OAI.HardSphere.Bridge.law (⋃ j, m.sample (fun β s ↦ leg t a x β s) frozen radius j) ≤
      (Fintype.card J : ℝ≥0∞) *
        ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * varianceFloor))⁻¹) ^ 3) := by
  let μ := OAI.HardSphere.Bridge.law
  let S := m.sample (fun β s ↦ leg t a x β s) frozen radius
  calc
    _ ≤ ∑ j, μ (S j) := measure_iUnion_fintype_le μ S
    _ ≤ ∑ _j : J, ENNReal.ofReal ((2 * radius * (Real.sqrt (2 * Real.pi * varianceFloor))⁻¹) ^ 3) :=
      Finset.sum_le_sum fun j _ ↦ openArm_bridge_eval_ball_le t a x _ _ hFloor (hVar j) hr
    _ = _ := by simp [nsmul_eq_mul]

end
end BoseEinstein
