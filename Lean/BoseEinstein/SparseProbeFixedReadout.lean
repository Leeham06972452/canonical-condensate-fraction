import BoseEinstein.CanonicalSparseLongProbeLowerTail
import BoseEinstein.SparseFieldRepulsivePressureBarrier
import BoseEinstein.SparseFieldTorusSmoothingMesh
import BoseEinstein.SparseProbeOccupation
import BoseEinstein.SparseProbeRetainedDensity

/-! Pressure and long-cycle tails from the two occupation estimates in a repulsive sparse probe. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Restoring the short occupation in a maximizing sector gives the canonical pressure bound.
The two lower bounds use the same tilted sector, probe and cycle cutoff. -/
theorem canonicalStaticProbePressure_le_of_activeCycleRootCounts
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) {a μ long short : ℝ} (ha : 0 ≤ a)
    (hSupport : ∀ k ≤ b.particles, canonicalFreeEnergy b v T - μ * k ≤
      canonicalFreeEnergy (b.withParticles (b.particles - k)) v T)
    (hOccupations : ∃ j : Fin (b.particles + 1),
      staticFieldMaxSectorRatio b v T (D.indicator 1) (-a) μ =
        staticFieldSectorRatio b v T (D.indicator 1) (-a) μ j ∧
      let B := b.withParticles j
      let ν := canonicalStaticFieldTiltedLaw B v T (D.indicator 1) (-a)
      long * (volume : Measure (Torus b.side)).real D ≤
        ∫ p, ((canonicalTerminalLongLabels B D Q p).card : ℝ) ∂ν ∧
      short * (volume : Measure (Torus b.side)).real D ≤
        ∫ p, canonicalTerminalCount B D (fun i ↦ {σ | rootedCycleLength σ i ≤ Q}) p ∂ν) :
    canonicalStaticFieldPressure b v T (D.indicator 1) (-a) ≤
      -a * ((long + short) * (volume : Measure (Torus b.side)).real D) := by
  let f : Torus b.side → ℝ := D.indicator 1
  have hf : Measurable f := measurable_const.indicator hD
  have hBound (x : Torus b.side) : |f x| ≤ 1 := by
    by_cases hx : x ∈ D <;> simp [f, hx]
  obtain ⟨j, hj, hLong, hShort⟩ := hOccupations
  let B := b.withParticles j
  let ν := canonicalStaticFieldTiltedLaw B v T f (-a)
  have hjN : j.val ≤ b.particles := Nat.lt_succ_iff.mp j.isLt
  have hline := hSupport (b.particles - j.val) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hjN, Nat.cast_sub hjN] at hline
  have hZj : 0 < interactionPartitionFunction B v T :=
    interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (-a) μ j
      (hj ▸ staticFieldMaxSectorRatio_pos b v T hf hBound (-a) μ hZ)
  let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation B T hf)
    (abs_canonicalStaticFieldOccupation_le B T hBound) _
  apply canonicalStaticFieldPressure_le_of_activeDensity b v T hf hBound hZ ha μ j hj hline
  rw [← canonicalStaticFieldTiltedOccupation_eq_density B v T hf hBound hZj (-a),
    canonicalStaticFieldTiltedOccupation_eq_cut B v T hf hBound hZj (-a)]
  change _ ≤ ∫ p, ∑ i : Fin B.particles, D.indicator (fun _ ↦ (1 : ℝ)) (p.2.1.1 i) ∂ν
  calc
    _ = long * (volume : Measure (Torus b.side)).real D + short * (volume : Measure (Torus b.side)).real D :=
      add_mul _ _ _
    _ ≤ _ := add_le_add hLong hShort
    _ = _ := (sparseProbe_integral_retained_add_short B hD Q ν).trans
      (integral_sparseProbe_totalRoots_eq_cut B v T hf hBound hZj (-a) hD)

/-- At fixed temperature the actual concentric probes have a uniform inverse-square
short-field scale and an `exp (-c n r)` long-occupation lower tail. The thermal
upper bound uses the same cycle cutoff as the long occupation. -/
theorem exists_sparseProbe_fixedTemperature_longOccupationLowerTail
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) (T : Temperature)
    {thermal margin ε probeSide : ℝ} (hThermal : 0 ≤ thermal) (hMargin : 0 < margin)
    (hε : 0 < ε) (hProbeSide : 0 < probeSide) (hProbeSideTop : probeSide ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (b : Box) (v : Interaction), 0 < interactionPartitionFunction b v T →
      ∀ {m : ℕ}, 0 < m → ∀ (S : Finset (Fin 3 → Fin m)) (Q : ℕ) (μ K : ℝ),
        let r := torusMeshWidth b.side m
        let D := sparseProbeRegion b.side S probeSide
        let a := ε / r ^ 2
        r ≤ K → 4 * K < b.side.val →
        SparseTorusGrowth b.side (fun i : S ↦ torusMeshCenter b.side i.val) r K C ν →
        (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2 →
        (∀ k ≤ b.particles, canonicalFreeEnergy b v T - μ * k ≤
          canonicalFreeEnergy (b.withParticles (b.particles - k)) v T) →
        (∑ k : Fin Q, Real.exp (T.val⁻¹ * μ * (k.val + 1 : ℕ)) *
          (freeTorusHeatKernel b.side ((k.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal) ≤ thermal + margin / 16 →
        (∃ j : Fin (b.particles + 1),
          staticFieldMaxSectorRatio b v T (D.indicator 1) (-a) μ =
            staticFieldSectorRatio b v T (D.indicator 1) (-a) μ j ∧
          let B := b.withParticles j
          let law := canonicalStaticFieldTiltedLaw B v T (D.indicator 1) (-a)
          2 * margin * (volume : Measure (Torus b.side)).real D ≤
            ∫ p, ((canonicalTerminalLongLabels B D Q p).card : ℝ) ∂law ∧
          (thermal - margin) * (volume : Measure (Torus b.side)).real D ≤
            ∫ p, canonicalTerminalCount B D (fun i ↦ {σ | rootedCycleLength σ i ≤ Q}) p ∂law) →
        let mass := (S.card : ℝ) * (probeSide * r) ^ 3
        canonicalStaticFieldPressure b v T (D.indicator 1) (-a) ≤ -a * ((thermal + margin) * mass) ∧
        (canonicalLoopMeasure b v T).real {p | canonicalLongCycleProbeCount b T D Q p ≤ (margin / 4) * mass} ≤
          2 * Real.exp (-c * (S.card : ℝ) * r) := by
  obtain ⟨A, hAfin, hTail⟩ := exists_sparseSites_canonicalLongProbeLowerTail hC hν 1
  let η := min (1 / 2 : ℝ) (margin / (32 * (thermal + margin / 16)))
  have ηPos : 0 < η := lt_min (by norm_num) (by positivity)
  have ηLe : η ≤ 1 / 2 := min_le_left _ _
  have hCut : 2 * η * (thermal + margin / 16) ≤ margin / 16 := by
    have h := (le_div_iff₀ (show 0 < 32 * (thermal + margin / 16) by positivity)).mp
      (min_le_right (1 / 2 : ℝ) (margin / (32 * (thermal + margin / 16))))
    dsimp only [η]
    linarith only [h]
  let εShort := η / (1 + A.toReal)
  have hεShort : 0 < εShort := by dsimp [εShort]; positivity
  have hSmall : A * ENNReal.ofReal εShort ≤ ENNReal.ofReal η := by
    calc
      _ = ENNReal.ofReal (A.toReal * εShort) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAfin]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [εShort]
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (show 0 < 1 + A.toReal by positivity)).mpr (by nlinarith only [ηPos])
  let c := probeSide ^ 3 * T.val⁻¹ * min (ε * margin / 2) (εShort * margin / 8)
  have hCoeff := mul_pos (pow_pos hProbeSide (3 : ℕ)) (inv_pos.mpr T.property)
  have hc : 0 < c := mul_pos hCoeff (lt_min (by positivity) (by positivity))
  refine ⟨c, hc, ?_⟩
  intro b v hZ m hm S Q μ K r D a hrK hSide hGrowth hQ hSupport hUpper hOccupations mass
  have hr : 0 < r := div_pos b.side.property (by exact_mod_cast hm)
  have ha : 0 ≤ a := div_nonneg hε.le (sq_nonneg r)
  have hD : MeasurableSet D := measurableSet_sparseProbeRegion b.side S probeSide
  have hVol : (volume : Measure (Torus b.side)).real D = mass := volumeReal_sparseProbeRegion b.side hm S hProbeSide.le hProbeSideTop
  have hCover (x : Torus b.side) (hx : x ∈ D) :
      ∃ i : S, torusDistance b.side (torusMeshCenter b.side i.val) x ≤ 1 * r := by
    obtain ⟨i, hi, hxi⟩ := (mem_sparseProbeRegion_iff b.side S probeSide x).mp hx
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [one_mul]
    exact sparseField_torusMeshCell_dist_center_le b.side hm i
      (sparseProbeCell_subset_meshCell b.side hm i hProbeSideTop hxi)
  have hPressure := canonicalStaticProbePressure_le_of_activeCycleRootCounts b v T hZ hD Q ha hSupport hOccupations
  rw [show 2 * margin + (thermal - margin) = thermal + margin by ring] at hPressure
  refine ⟨hVol ▸ hPressure, ?_⟩
  let field := a * T.val⁻¹
  let fieldShort := (εShort / r ^ 2) * T.val⁻¹
  have hf : 0 ≤ field := mul_nonneg ha (inv_nonneg.mpr T.property.le)
  have hfShort : 0 ≤ fieldShort :=
    mul_nonneg (div_nonneg hεShort.le (sq_nonneg r)) (inv_nonneg.mpr T.property.le)
  have hField : field * T.val = a := by simp [field, T.property.ne']
  have hFieldShort : (fieldShort * T.val) * r ^ 2 = εShort := by
    dsimp [fieldShort]
    field_simp [hr.ne', T.property.ne']
  have hPressure' : canonicalStaticFieldPressure b v T (D.indicator 1) (-field * T.val) ≤
      T.val * (-field * ((thermal + margin) * (volume : Measure (Torus b.side)).real D)) := by
    rw [neg_mul, hField, show T.val * (-field * ((thermal + margin) * (volume : Measure (Torus b.side)).real D)) =
      -(field * T.val) * ((thermal + margin) * (volume : Measure (Torus b.side)).real D) by ring, hField]
    exact hPressure
  have h := hTail b v T hZ (fun i : S ↦ torusMeshCenter b.side i.val) hD hr hrK hSide hGrowth hCover Q
    hf hfShort hSupport hUpper ηPos.le ηLe (by rw [hFieldShort]; exact hSmall) hCut hQ hPressure'
  rw [hVol] at h
  refine h.trans ?_
  have hMass : 0 ≤ (S.card : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hFirst : c * (S.card : ℝ) * r ≤ field * (margin * mass / 2) := by
    calc
      _ = probeSide ^ 3 * T.val⁻¹ * (min (ε * margin / 2) (εShort * margin / 8)) * ((S.card : ℝ) * r) := by
        unfold c
        ring
      _ ≤ probeSide ^ 3 * T.val⁻¹ * (ε * margin / 2) * ((S.card : ℝ) * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hCoeff.le) hMass
      _ = _ := by dsimp [field, a, mass]; field_simp [hr.ne']
  have hSecond : c * (S.card : ℝ) * r ≤ fieldShort * (margin * mass / 8) := by
    calc
      _ = probeSide ^ 3 * T.val⁻¹ * (min (ε * margin / 2) (εShort * margin / 8)) * ((S.card : ℝ) * r) := by
        unfold c
        ring
      _ ≤ probeSide ^ 3 * T.val⁻¹ * (εShort * margin / 8) * ((S.card : ℝ) * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hCoeff.le) hMass
      _ = _ := by dsimp [fieldShort, mass]; field_simp [hr.ne']
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [hFirst]))
    (Real.exp_le_exp.mpr (by linarith only [hSecond]))

end
end BoseEinstein
