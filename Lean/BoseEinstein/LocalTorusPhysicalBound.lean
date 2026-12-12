import BoseEinstein.LocalTorusSectorBound
import BoseEinstein.HardSphereStepComparison
import BoseEinstein.LocalRadialRepulsion
import BoseEinstein.PositionWeightedMass

/-!
# Multiple occupation and the physical interaction on a torus grid
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped Classical

noncomputable section

private def localTorusGridPeriodizedPair (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : BoundedRepulsion) (i j : Fin b.particles) : Configuration b → ℝ :=
  (localTorusGridPairSupport b base l I i j).indicator (fun X ↦ v.periodize b.side (X i - X j))

/-- The physical soft pair energy for pairs sharing a selected cell. Hard spheres
contribute through their form domain. -/
def localTorusGridPairEnergy (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : Interaction) (X : Configuration b) : ℝ :=
  match v with
  | .bounded v => ∑ i : Fin b.particles, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      localTorusGridPeriodizedPair b base l I v i j X
  | .hardSphere _ => 0

theorem measurable_localTorusGridPairEnergy (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : Interaction) : Measurable (localTorusGridPairEnergy b base l I v) := by
  cases v with
  | hardSphere _ => exact measurable_const
  | bounded v =>
    exact Finset.measurable_sum _ (fun i _ ↦ Finset.measurable_sum _ (fun j _ ↦
      ((v.measurable_periodize b.side).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))).indicator
        (measurableSet_localTorusGridPairSupport b base l I i j)))

private theorem localTorusGridPeriodizedPair_nonneg (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : BoundedRepulsion) (i j : Fin b.particles) (X : Configuration b) :
    0 ≤ localTorusGridPeriodizedPair b base l I v i j X :=
  indicator_nonneg (fun Y _ ↦ v.periodize_nonneg b.side (Y i - Y j)) X

theorem localTorusGridPairEnergy_nonneg (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : Interaction) (X : Configuration b) :
    0 ≤ localTorusGridPairEnergy b base l I v X := by
  cases v with
  | hardSphere _ => exact le_rfl
  | bounded v => exact Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦
      localTorusGridPeriodizedPair_nonneg b base l I v i j X))

theorem localTorusGridPairEnergy_le_pairEnergy (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : Interaction) (X : Configuration b) :
    localTorusGridPairEnergy b base l I v X ≤ v.pairEnergy b X := by
  cases v with
  | hardSphere _ => exact le_rfl
  | bounded v =>
    unfold localTorusGridPairEnergy Interaction.pairEnergy
    refine Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ ?_))
    unfold localTorusGridPeriodizedPair
    by_cases h : X ∈ localTorusGridPairSupport b base l I i j
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact v.periodize_nonneg b.side (X i - X j)

theorem integral_localTorusGridPairEnergy_le_pairEnergy (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : Interaction) (w : Jet b) :
    (∫ X, localTorusGridPairEnergy b base l I v X * ‖w.1 X‖ ^ 2) ≤
      ∫ X, v.pairEnergy b X * ‖w.1 X‖ ^ 2 := by
  obtain ⟨M, _, hM⟩ := v.pairEnergy_bounded b
  have hLe := localTorusGridPairEnergy_le_pairEnergy b base l I v
  have hLocal := integrable_weighted_norm_sq _ (measurable_localTorusGridPairEnergy b base l I v)
    (localTorusGridPairEnergy_nonneg b base l I v) (fun X ↦ (hLe X).trans (hM X)) w.1
  have hFull := integrable_weighted_norm_sq _ (v.measurable_pairEnergy b) (v.pairEnergy_nonneg b) hM w.1
  exact integral_mono hLocal hFull (fun X ↦ mul_le_mul_of_nonneg_right (hLe X) (sq_nonneg _))

theorem integral_localTorusGridPairEnergy_le (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : Interaction) (w : Jet b) :
    (∫ X, localTorusGridPairEnergy b base l I v X * ‖w.1 X‖ ^ 2) ≤ quadraticEnergy b v w :=
  (integral_localTorusGridPairEnergy_le_pairEnergy b base l I v w).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))

@[simp] theorem localTorusGridPairEnergy_zero_particles (L : SideLength) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : Interaction) (X : Configuration ⟨0, L⟩) :
    localTorusGridPairEnergy ⟨0, L⟩ base l I v X = 0 := by
  cases v <;> simp [localTorusGridPairEnergy]

private theorem localTorusGridPeriodizedPair_comm (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : BoundedRepulsion) (i j : Fin b.particles) (X : Configuration b) :
    localTorusGridPeriodizedPair b base l I v i j X = localTorusGridPeriodizedPair b base l I v j i X := by
  have hSupport : localTorusGridPairSupport b base l I i j = localTorusGridPairSupport b base l I j i := by
    simp only [localTorusGridPairSupport, and_comm]
  unfold localTorusGridPeriodizedPair
  rw [hSupport]
  congr 1
  funext Y
  rw [← neg_sub, v.periodize_neg]

private theorem sum_ordered_pairs_eq_two_mul {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F : ι → ι → ℝ) (hF : ∀ i j, F i j = F j i) :
    (∑ i, ∑ j ∈ (Finset.univ : Finset ι).erase i, F i j) =
      2 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), F i j) := by
  have hSplit (i : ι) : (∑ j ∈ (Finset.univ : Finset ι).erase i, F i j) =
      (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), F i j) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), F i j) := by
    have hErase : (Finset.univ : Finset ι).erase i = Finset.univ.filter (fun j ↦ j ≠ i) := by
      ext j
      simp
    rw [hErase, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne.symm, not_lt_of_ge h.le]
    · simp
    · simp [h, h.ne, not_lt_of_ge h.le]
  simp_rw [hSplit]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by rw [hF j i]))

/-- A comparison profile agrees with the physical scaled soft repulsion or
has support inside the hard core. -/
def LocalTorusComparisonProfile (v : Interaction) (f : ℝ → ℝ) (u R₀ : ℝ) : Prop :=
  match v with
  | .bounded v => ∀ z : Fin 3 → ℝ,
      v.value (WithLp.toLp 2 z) = (u ^ 2)⁻¹ * f (positionDisplacementNorm z / u)
  | .hardSphere a => u * R₀ ≤ a.val

private theorem localTorusScaledRepulsion_nonzero_measure (v : BoundedRepulsion) {u : ℝ} (hu : 0 < u) :
    0 < volume {x : Position | 0 < (u ^ 2)⁻¹ * v.radialValue (‖x‖ / u)} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph.toMeasurableEquiv
  let V (x : Position) := (u ^ 2)⁻¹ * v.radialValue (‖x‖ / u)
  let F (z : Fin 3 → ℝ) := (u ^ 2)⁻¹ * v.radialValue (positionDisplacementNorm z / u)
  have hE : MeasurePreserving e (volume : Measure Position) volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hVF (x : Position) : F (e x) = V x := by
    change (u ^ 2)⁻¹ * v.radialValue (positionDisplacementNorm (WithLp.ofLp x) / u) = _
    rw [← positionNorm_eq_displacement]
  have hEq : F = localScaledRadialPotential v.radialValue u 0 := by
    funext z
    simp only [F, localScaledRadialPotential, sub_zero]
  have hF : Integrable F := by
    rw [hEq]
    exact integrable_localScaledRadialPotential v.radialValue hu 0 v.integrable_cartesian_radialValue
  have hV : Integrable V := by
    have h := hE.integrable_comp_of_integrable hF
    change Integrable (fun x : Position ↦ F (e x)) at h
    simpa only [hVF] using h
  have hMass : (∫ z, F z) = u * ∫ z : Fin 3 → ℝ, v.radialValue (positionDisplacementNorm z) := by
    rw [hEq]
    exact integral_localScaledRadialPotential v.radialValue hu 0 v.measurable_radialValue
  have hComp : (∫ x, F (e x)) = ∫ x, V x := integral_congr_ae (Filter.Eventually.of_forall hVF)
  have hPos : 0 < ∫ x, V x := by
    rw [← hComp, hE.integral_comp' F, hMass]
    exact mul_pos hu v.integral_cartesian_radialValue_pos
  have h₀ (x : Position) : 0 ≤ V x :=
    mul_nonneg (inv_nonneg.2 (sq_nonneg u)) (v.radialValue_nonnegative _)
  have hSupp : Function.support V = {x | 0 < V x} := by
    ext x
    change V x ≠ 0 ↔ 0 < V x
    exact ⟨fun h ↦ (h₀ x).lt_of_ne h.symm, ne_of_gt⟩
  change 0 < volume {x | 0 < V x}
  rw [← hSupp]
  exact (integral_pos_iff_support_of_nonneg h₀ hV).1 hPos

/-- Spatial dilation by `u` with the inverse-square potential scaling. -/
def BoundedRepulsion.localTorusScaled (v : BoundedRepulsion) {u : ℝ} (hu : 0 < u) : BoundedRepulsion where
  value x := (u ^ 2)⁻¹ * v.radialValue (‖x‖ / u)
  measurable := measurable_const.mul (v.measurable_radialValue.comp (continuous_norm.measurable.div_const u))
  nonnegative _ := mul_nonneg (inv_nonneg.2 (sq_nonneg u)) (v.radialValue_nonnegative _)
  bounded := by
    obtain ⟨M, hM⟩ := v.radialValue_norm_bounded
    refine ⟨(u ^ 2)⁻¹ * M, fun x ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg u))⟩
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM (‖x‖ / u))
  radial _ _ h := by rw [h]
  range := u * v.range
  range_pos := mul_pos hu v.range_pos
  zero_outside _ h := by
    have hr := v.radialValue_eq_zero_of_range_lt ((lt_div_iff₀ hu).2 (by simpa only [mul_comm] using h))
    rw [hr, mul_zero]
  nonzero_measure := localTorusScaledRepulsion_nonzero_measure v hu

theorem BoundedRepulsion.localTorusScaled_comparisonProfile (v : BoundedRepulsion) {u : ℝ} (hu : 0 < u) :
    LocalTorusComparisonProfile (.bounded (v.localTorusScaled hu)) v.radialValue u v.range := by
  intro z
  change (u ^ 2)⁻¹ * v.radialValue (‖(WithLp.toLp 2 z : Position)‖ / u) = _
  rw [positionNorm_eq_displacement]

private def hardSphereLocalStep : BoundedRepulsion := boundedStepRepulsion (1 / 2) 1 (by norm_num) (by norm_num)

/-- A unit-height step with radius one half in the unscaled coordinates. -/
def hardSphereLocalComparisonProfile : ℝ → ℝ := hardSphereLocalStep.radialValue

theorem hardSphereLocalComparisonProfile_data :
    Measurable hardSphereLocalComparisonProfile ∧
      (∀ r, 0 ≤ hardSphereLocalComparisonProfile r) ∧
      (∃ M : ℝ, ∀ r, ‖hardSphereLocalComparisonProfile r‖ ≤ M) ∧
      (∀ r, 1 / 2 < r → hardSphereLocalComparisonProfile r = 0) ∧
      (0 < ∫ x : Fin 3 → ℝ, hardSphereLocalComparisonProfile (positionDisplacementNorm x)) :=
  ⟨hardSphereLocalStep.measurable_radialValue, hardSphereLocalStep.radialValue_nonnegative,
    hardSphereLocalStep.radialValue_norm_bounded,
    fun _ h ↦ hardSphereLocalStep.radialValue_eq_zero_of_range_lt h,
    hardSphereLocalStep.integral_cartesian_radialValue_pos⟩

theorem hardSphereLocalComparisonProfile_compatible (a : {a : ℝ // 0 < a}) {u : ℝ}
    (hu : u ≤ a.val) : LocalTorusComparisonProfile (.hardSphere a) hardSphereLocalComparisonProfile u (1 / 2) := by
  change u * (1 / 2) ≤ a.val
  linarith only [hu, a.property]

/-- Restricting the comparison potential to a grid cell preserves its
vanishing against the density of a hard-sphere form-domain wave. -/
theorem localTorusGridRadialPairValue_mul_hardSphereDensity_ae_zero (b : Box)
    (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ)) (a : {a : ℝ // 0 < a})
    (w : Jet b) (hw : w ∈ formDomain b (.hardSphere a)) (f : ℝ → ℝ) {u R₀ : ℝ} (hu : 0 < u)
    (hRad : u * R₀ ≤ a.val) (hSupp : ∀ r, R₀ < r → f r = 0) {i j : Fin b.particles} (hij : i ≠ j) :
    (fun X ↦ localTorusGridRadialPairValue b base l I f u i j X * ‖w.1 X‖ ^ 2) =ᵐ[volume] 0 := by
  filter_upwards [localTorusRadialPairValue_mul_hardSphereDensity_ae_zero b a w hw f hu hRad hSupp hij] with X hX
  change localTorusGridRadialPairValue b base l I f u i j X * ‖w.1 X‖ ^ 2 = 0
  unfold localTorusGridRadialPairValue
  by_cases hMem : X ∈ localTorusGridPairSupport b base l I i j
  · rw [indicator_of_mem hMem]
    exact hX
  · rw [indicator_of_notMem hMem, zero_mul]

theorem localTorusGridComparison_le (b : Box) (base : Fin 3 → ℝ) (l : ℝ)
    (I : Finset (Fin 3 → ℤ)) (v : Interaction) (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M u R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hu : 0 < u)
    (hSupp : ∀ r, R₀ < r → f r = 0) (hProfile : LocalTorusComparisonProfile v f u R₀)
    (w : Jet b) (hw : w ∈ formDomain b v) :
    (∑ i : Fin b.particles, ∑ j ∈ Finset.univ.erase i,
      ∫ X, localTorusGridRadialPairValue b base l I f u i j X * ‖w.1 X‖ ^ 2) ≤
        2 * ∫ X, localTorusGridPairEnergy b base l I v X * ‖w.1 X‖ ^ 2 := by
  cases v with
  | hardSphere a =>
    have hZero (i j : Fin b.particles) (hij : i ≠ j) :
        (∫ X, localTorusGridRadialPairValue b base l I f u i j X * ‖w.1 X‖ ^ 2) = 0 := by
      rw [integral_congr_ae (localTorusGridRadialPairValue_mul_hardSphereDensity_ae_zero
        b base l I a w hw f hu hProfile hSupp hij)]
      change (∫ _ : Configuration b, (0 : ℝ)) = 0
      rw [integral_zero]
    have hSum : (∑ i : Fin b.particles, ∑ j ∈ Finset.univ.erase i,
        ∫ X, localTorusGridRadialPairValue b base l I f u i j X * ‖w.1 X‖ ^ 2) = 0 :=
      Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun j hj ↦
        hZero i j (Finset.ne_of_mem_erase hj).symm))
    rw [hSum]
    simp [localTorusGridPairEnergy]
  | bounded v =>
    let F (i j : Fin b.particles) (X : Configuration b) :=
      localTorusGridRadialPairValue b base l I f u i j X * ‖w.1 X‖ ^ 2
    have hInt (i j : Fin b.particles) : Integrable (F i j) :=
      integrable_weighted_norm_sq _ (measurable_localTorusGridRadialPairValue b base l I f hf u i j)
        (localTorusGridRadialPairValue_nonneg b base l I f hf₀ u i j)
        (localTorusGridRadialPairValue_le b base l I f hM u i j) w.1
    obtain ⟨D, _, hD⟩ := (Interaction.bounded v).pairEnergy_bounded b
    have hEnergy := integrable_weighted_norm_sq _ (measurable_localTorusGridPairEnergy b base l I (.bounded v))
      (localTorusGridPairEnergy_nonneg b base l I (.bounded v))
      (fun X ↦ (localTorusGridPairEnergy_le_pairEnergy b base l I (.bounded v) X).trans (hD X)) w.1
    have hPoint (i j : Fin b.particles) (X : Configuration b) :
        F i j X ≤ localTorusGridPeriodizedPair b base l I v i j X * ‖w.1 X‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold localTorusGridRadialPairValue localTorusGridPeriodizedPair
      by_cases hMem : X ∈ localTorusGridPairSupport b base l I i j
      · simp only [indicator_of_mem hMem]
        exact localTorusRadialPairValue_le_periodized_of_profile b v f u hProfile i j X
      · simp only [indicator_of_notMem hMem, le_rfl]
    change (∑ i : Fin b.particles, ∑ j ∈ Finset.univ.erase i, ∫ X, F i j X) ≤ _
    have hSumInt (i : Fin b.particles) : Integrable (fun X ↦ ∑ j ∈ Finset.univ.erase i, F i j X) :=
      integrable_finsetSum _ (fun j _ ↦ hInt i j)
    have hSum : (∑ i : Fin b.particles, ∑ j ∈ Finset.univ.erase i, ∫ X, F i j X) =
        ∫ X, ∑ i : Fin b.particles, ∑ j ∈ Finset.univ.erase i, F i j X := by
      rw [integral_finsetSum _ (fun i _ ↦ hSumInt i)]
      exact Finset.sum_congr rfl (fun i _ ↦ (integral_finsetSum _ (fun j _ ↦ hInt i j)).symm)
    rw [hSum, ← integral_const_mul]
    apply integral_mono (integrable_finsetSum _ (fun i _ ↦ hSumInt i))
      (hEnergy.const_mul 2)
    intro X
    calc
      _ ≤ ∑ i : Fin b.particles, ∑ j ∈ Finset.univ.erase i,
          localTorusGridPeriodizedPair b base l I v i j X * ‖w.1 X‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hPoint i j X))
      _ = _ := by
        simp_rw [← Finset.sum_mul]
        rw [sum_ordered_pairs_eq_two_mul _ (fun i j ↦ localTorusGridPeriodizedPair_comm b base l I v i j X)]
        exact mul_assoc _ _ _

/-- On both physical form domains, the same-cell interaction and high kinetic
energy control multiple occupation up to the first three low momentum moments. -/
theorem exists_localTorusMultipleGrid_physical_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hf₀ : ∀ r, 0 ≤ f r) {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (L : SideLength) {n : ℕ} (base : Fin 3 → ℝ) (I : Finset (Fin 3 → ℤ)) {l u : ℝ},
      0 < l → 0 < u → u ≤ l → u * R₀ ≤ l / 2 →
      (∀ k ∈ I, localGridEnlargedCube (localGridOrigin base l k) l ⊆ localHalfOpenCube 0 L.val) →
      ∀ P : ℝ, 0 ≤ P →
      let b := localTorusSliceBox L n
      ∀ v : Interaction, LocalTorusComparisonProfile v f u R₀ →
      ∀ w : Jet b, w ∈ formDomain b v →
      let G := configurationOccupationExpectation b w.1
      (u / l ^ 3) * (∑ k ∈ I, ∫ X, (localMultipleCount
        (localTorusPositionLift L ⁻¹' localHalfOpenCube (localGridOrigin base l k) l) X : ℝ) * ‖w.1 X‖ ^ 2) ≤
      A * (∫ X, localTorusGridPairEnergy b base l I v X * ‖w.1 X‖ ^ 2) +
        B * G (highMomentumKinetic L P) + (C * u / l) * (G (lowMomentumMoment L P 0) +
          l ^ 2 * G (lowMomentumMoment L P 1) + l ^ 4 * G (lowMomentumMoment L P 2)) := by
  obtain ⟨A, B, C, hA, hB, hC, hSector⟩ := exists_localTorusMultipleGrid_sector_bound f hf hf₀ hM hSupp hPos
  refine ⟨2 * A, B, C, by positivity, hB, hC, ?_⟩
  intro L n base I l u hl hu hul hRad hFit P hP b v hProfile w hw G
  refine (hSector L base I hl hu hul hRad hFit P hP w (hasFourierGradient_of_mem_formDomain b v hw)).trans ?_
  have hComparison := mul_le_mul_of_nonneg_left
    (localTorusGridComparison_le b base l I v f hf hf₀ hM hu hSupp hProfile w hw) hA
  rw [← mul_assoc, mul_comm A 2] at hComparison
  exact add_le_add (add_le_add hComparison le_rfl) le_rfl

end
end BoseEinstein
