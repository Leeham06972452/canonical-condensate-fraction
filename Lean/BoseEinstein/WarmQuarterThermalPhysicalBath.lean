import BoseEinstein.WarmQuarterThermalLocalContact

/-! Physical two-sector bath estimates for both interactions give the
same local thermal insertion budget. -/

namespace BoseEinstein

open Classical MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal



noncomputable section

private theorem sfinite_warmQuarter_density_of_cap {I : Type*} [Fintype I] [Nonempty I]
    (L : SideLength) (center : I → Torus L) (density : Torus L → ℝ≥0∞) (A : ℝ≥0∞)
    (hA : A ≠ ∞) (hCap : ∀ z, ∑ i, density (z + center i) ≤ A) :
    SFinite ((volume : Measure (Torus L)).withDensity density) := by
  let i : I := Classical.choice inferInstance
  have hPoint (x : Torus L) : density x ≤ A := by
    have h := (Finset.single_le_sum (f := fun j : I ↦ density ((x - center i) + center j))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans (hCap (x - center i))
    simpa only [sub_add_cancel] using h
  let _ : IsFiniteMeasure ((volume : Measure (Torus L)).withDensity density) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono hPoint).trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hA.lt_top (measure_lt_top _ _))⟩
  infer_instance

private theorem warmQuarterThermalBathLoss_weighted_le_zero_of_zeroBath (b : Box) (v : Interaction)
    (T : Temperature) {D : Set (Torus b.side)} (hD : MeasurableSet D) (strength : ℝ)
    (q : ℝ≥0∞) (n : ℕ) (hN : b.particles - (n + 1) = 0)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - (n + 1))) v T) :
    q * warmQuarterCycleProposalLaw b v T D strength n (warmQuarterThermalBathContactLoss b v T D n) ≤ 0 := by
  refine (warmQuarterThermalBathContactLoss_le_binCosts b v T hD strength q n hBath
    (m := 1) Nat.one_pos).trans_eq ?_
  have hCost (branch : Bool) (i : Fin (n + 1)) (j : Fin 1) (x : Torus b.side) :
      warmQuarterThermalBathBinCost b v T D strength q n branch i j x = 0 := by
    unfold warmQuarterThermalBathBinCost sparseProbeBinContactExpectation sparseProbeBathIntensity
    dsimp only
    have hZero : IsEmpty (Fin (b.withParticles (b.particles - (n + 1))).particles) := by
      change IsEmpty (Fin (b.particles - (n + 1)))
      rw [hN]
      infer_instance
    simp
  simp only [hCost, Finset.sum_const_zero, lintegral_zero, mul_zero]

set_option maxHeartbeats 1500000 in
private theorem exists_warmQuarterThermalBathEnvelopes
    {β₀ M A : ℝ} (hβ₀ : 0 < β₀) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (b : Box) (v : Interaction) (T : Temperature)
      (_hZ : 0 < interactionPartitionFunction b v T) {p l : ℕ} (hl : l + 1 ≤ b.particles)
      (S : Finset (Child p)) (_hS : S.Nonempty) {ε μ distance : ℝ},
      0 ≤ ε → μ ≤ M → β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ b.side.val ^ 2 → 0 ≤ distance →
      (match v with
      | .bounded a => BoundedQuarterWideDensityCaps b a T S ε μ distance (fun i : S ↦ torusMeshCenter b.side i.val) A
      | .hardSphere a => SparseProbeQuarterWideDensityCaps b a T S ε μ distance (fun i : S ↦ torusMeshCenter b.side i.val) A) →
      ∀ (branch : Bool) (a₀ d : Time), (a₀ : ℝ) < 1 → 0 < (d : ℝ) →
      let t := sparseProbeBathBinDuration T a₀ d
      t ≤ β₀ / 4 →
      let B := b.withParticles (l + 1)
      let w := sparseProbeQuarterField b.side S ε
      let q := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ ⟨l + 1, Nat.lt_succ_of_le hl⟩)
      ∃ density : Torus b.side → ℝ≥0∞, Measurable density ∧
        SFinite ((volume : Measure (Torus b.side)).withDensity density) ∧
        (∀ cs : S → Torus b.side, (∀ i, torusDistance b.side (torusMeshCenter b.side i.val) (cs i) ≤ distance) →
          ∀ z, ∑ i, density (z + cs i) ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)) ∧
        sparseProbeBathIntensity B v T w q branch a₀ d ≤
          K • (sparseProbeFreeBathLaw b.side t density false + sparseProbeFreeBathLaw b.side t density true) := by
  obtain ⟨K₁, hK₁, hBounded⟩ := exists_sparseProbeBoundedQuarterBath_le_uniform_of_wideDensityCaps hβ₀ hM
  obtain ⟨K₂, hK₂, hHard⟩ := exists_sparseProbeHardSphereQuarterBath_le_uniform_of_wideDensityCaps hβ₀ hM
  let K := max K₁ K₂
  refine ⟨K, (max_lt hK₁.lt_top hK₂.lt_top).ne, ?_⟩
  intro b v T hZ p l hl S hS ε μ distance hε hμ hβ hSide hDistance hCap branch a₀ d ha₀ hd₀ t ht B w q
  let _ : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let center (c : S) := torusMeshCenter b.side c.val
  have hSelf (c : S) : torusDistance b.side (center c) (center c) ≤ distance := by
    simpa [torusDistance] using hDistance
  have hCard : (S.card : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hLift (K₀ : ℝ≥0∞) (hK₀ : K₀ ≤ K) (Q : Measure (ConfigurationPath 1 b.side)) :
      K₀ • Q ≤ K • Q := by
    intro U
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' hK₀ le_rfl
  cases v with
  | bounded a =>
    obtain ⟨buf, _, _, hDom, hCap'⟩ :=
      hBounded b a T hl S hε hμ hA hβ hSide center hCap branch a₀ d ha₀ hd₀ ht
    let den := sparseProbeSmoothedBathDensity B (.bounded a) T w buf q
      (ENNReal.ofReal (staticFieldSectorWeight b (.bounded a) T w (-1) μ ⟨l, by omega⟩))
    have hden : Measurable den :=
      measurable_sparseProbeSmoothedBathDensity B (.bounded a) T (w := w)
        (sparseProbeQuarterField_measurable b.side S ε) buf q
        (ENNReal.ofReal (staticFieldSectorWeight b (.bounded a) T w (-1) μ ⟨l, by omega⟩))
    have hCap'' (cs : S → Torus b.side) (hNear : ∀ i, torusDistance b.side (center i) (cs i) ≤ distance)
        (z : Torus b.side) : (∑ i, den (z + cs i)) ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) := by
      simpa only [Fintype.card_coe] using hCap' cs hNear z
    have hDenFin := sfinite_warmQuarter_density_of_cap b.side center den _ hCard (hCap'' center hSelf)
    refine ⟨den, hden, hDenFin, hCap'', ?_⟩
    exact hDom.trans (hLift K₁ (le_max_left K₁ K₂) _)
  | hardSphere a =>
    have hZ₀ := wholePeriod_partition_pos_withParticles_le b (.hardSphere a) T hZ ((Nat.le_succ _).trans hl)
    have hZ₁ := wholePeriod_partition_pos_withParticles_le b (.hardSphere a) T hZ hl
    obtain ⟨buf, _, _, hden, hDom, hCap'⟩ :=
      hHard b a T hl S hε hμ hA hβ hSide hZ hZ₀ hZ₁ center hCap branch a₀ d ha₀ hd₀ ht
    let den := sparseProbeSmoothedBathDensity B (.hardSphere a) T w buf q
      (ENNReal.ofReal (staticFieldSectorWeight b (.hardSphere a) T w (-1) μ ⟨l, by omega⟩))
    have hCap'' (cs : S → Torus b.side) (hNear : ∀ i, torusDistance b.side (center i) (cs i) ≤ distance)
        (z : Torus b.side) : (∑ i, den (z + cs i)) ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) := by
      simpa only [Fintype.card_coe] using hCap' cs hNear z
    have hDenFin := sfinite_warmQuarter_density_of_cap b.side center den _ hCard (hCap'' center hSelf)
    refine ⟨den, hden, hDenFin, hCap'', ?_⟩
    exact hDom.trans (hLift K₂ (le_max_right K₁ K₂) _)
set_option maxHeartbeats 1400000 in
/-- The actual tilted bath for either interaction has a weighted separated-cycle
contact loss linear in the microscopic size, uniformly in the number of sites. -/
theorem exists_warmQuarterThermalWeightedBathLoss_le
    {β₀ M R₀ A : ℝ} (hβ₀ : 0 < β₀) (hM : 0 ≤ M) (hR₀ : 0 ≤ R₀) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Box) (v : Interaction) (T : Temperature)
      (_hZ : 0 < interactionPartitionFunction b v T) {p : ℕ} (_hp : 0 < p) (S : Finset (Child p))
      {ε μ distance u : ℝ}, 0 ≤ ε → μ ≤ M → β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ b.side.val ^ 2 →
      0 < u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 → u ^ 2 ≤ β₀ / 4 → confinementRange v ≤ u * R₀ →
      let r := torusMeshWidth b.side p
      r / 4 ≤ distance →
      (match v with
      | .bounded a => BoundedQuarterWideDensityCaps b a T S ε μ distance (fun i : S ↦ torusMeshCenter b.side i.val) A
      | .hardSphere a => SparseProbeQuarterWideDensityCaps b a T S ε μ distance (fun i : S ↦ torusMeshCenter b.side i.val) A) →
      ∀ (j : Fin (b.particles + 1)) (n : ℕ),
      let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
      let B := b.withParticles j
      let w := sparseProbeQuarterField b.side S ε
      let q := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ ⟨j.val - (n + 1),
        (Nat.sub_le _ _).trans_lt j.isLt⟩)
      q * warmQuarterCycleProposalLaw B v T D (ε / r ^ 2) n (warmQuarterThermalBathContactLoss B v T D n) ≤
        ENNReal.ofReal (((S.card : ℝ) * (r / 4) ^ 3 / b.volume) * (C * u * ((n + 1 : ℕ) * T.val⁻¹))) := by
  obtain ⟨K, hK, hContact⟩ := exists_warmQuarterThermalBathContactLoss_le_of_domination hR₀
  obtain ⟨K', hK', hEnvelope⟩ := exists_warmQuarterThermalBathEnvelopes hβ₀ hM hA
  let A' := ENNReal.ofReal (1 + 2 * A)
  let G := K' * (A' * K)
  have hG : G ≠ ∞ := ENNReal.mul_ne_top hK'
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
  let C := 2 * G.toReal
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro b v T hZ p hp S ε μ distance u hε hμ hβ hL hu hMicro huβ hR r hDistance hCap j n D B w q
  let k := n + 1
  let l := j.val - k
  let s := ε / r ^ 2
  let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
  let t := (T.val⁻¹ / 2) / (m : ℝ)
  let center (i : S) := torusMeshCenter b.side i.val
  have hs : w = fun x ↦ s * D.indicator (1 : Torus b.side → ℝ) x :=
    sparseProbeQuarterField_eq_mul_indicator b.side S ε
  have hD : MeasurableSet D := measurableSet_coldProbeHalfRegion _ _ _ _
  have hlN : l ≤ b.particles := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ j.isLt)
  have hBath : 0 < interactionPartitionFunction (B.withParticles (B.particles - k)) v T :=
    wholePeriod_partition_pos_withParticles_le b v T hZ hlN
  change q * warmQuarterCycleProposalLaw B v T D s n (warmQuarterThermalBathContactLoss B v T D n) ≤ _
  by_cases hS : S.Nonempty
  · by_cases hl : 0 < l
    · let l₀ := l - 1
      have hEq : l₀ + 1 = l := Nat.sub_add_cancel hl
      have hl₀ : l₀ + 1 ≤ b.particles := hEq ▸ hlN
      have hSect : B.particles - k = l₀ + 1 := hEq.symm
      have hFin : q ≠ ∞ := ENNReal.ofReal_ne_top
      have hCost := hContact B v T hp S s q hFin n hBath hu hMicro hR A' K'
      dsimp only at hCost
      have hDom (branch : Bool) (h : Fin m) :
          ∃ density : Torus b.side → ℝ≥0∞, Measurable density ∧
            SFinite ((volume : Measure (Torus b.side)).withDensity density) ∧
            (∀ cs : S → Torus b.side, (∀ i, torusDistance b.side (center i) (cs i) ≤ r / 4) →
              ∀ z, ∑ i, density (z + cs i) ≤ (S.card : ℝ≥0∞) * A') ∧
            sparseProbeBathIntensity (B.withParticles (B.particles - k)) v T w q branch
              (sparseProbePhaseMeshTime m h.castSucc) (sparseProbePhaseMeshBathSuffix h) ≤
              K' • (sparseProbeFreeBathLaw b.side t density false + sparseProbeFreeBathLaw b.side t density true) := by
        let a₀ := sparseProbePhaseMeshTime m h.castSucc
        let d := sparseProbePhaseMeshBathSuffix h
        have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr h.pos
        have ha₀ : (a₀ : ℝ) < 1 := (div_lt_one hm).mpr (by exact_mod_cast h.isLt)
        have hTimeEq : sparseProbeBathBinDuration T a₀ d = t := sparseProbeBathBinDuration_uniformPhase T h
        have hd₀ : 0 < (d : ℝ) := by
          by_contra! hNeg
          have hdZ : (d : ℝ) = 0 := le_antisymm hNeg d.property.1
          have hZero : sparseProbeBathBinDuration T a₀ d = 0 := by simp [sparseProbeBathBinDuration, hdZ]
          rw [hTimeEq] at hZero
          exact (div_pos (div_pos (inv_pos.mpr T.property) (by norm_num)) hm).ne' hZero
        have htbd : sparseProbeBathBinDuration T a₀ d ≤ β₀ / 4 := by
          rw [hTimeEq]
          apply le_trans _ huβ
          apply (div_le_iff₀ hm).mpr
          have hLow := (sparseProbeWarmBathEvenMesh_bounds hu hMicro).2.1
          have hs := (div_le_iff₀ (sq_pos_of_pos hu)).mp hLow
          exact hs.trans_eq (mul_comm _ _)
        have hEqQ : q = ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ ⟨l₀ + 1, by omega⟩) := by
          unfold q
          congr 2
          exact Fin.ext hEq.symm
        change ∃ density : Torus b.side → ℝ≥0∞, Measurable density ∧
          SFinite ((volume : Measure (Torus b.side)).withDensity density) ∧
          (∀ cs : S → Torus b.side, (∀ i, torusDistance b.side (center i) (cs i) ≤ r / 4) →
            ∀ z, ∑ i, density (z + cs i) ≤ (S.card : ℝ≥0∞) * A') ∧
          sparseProbeBathIntensity (b.withParticles (B.particles - k)) v T w q branch a₀ d ≤
            K' • (sparseProbeFreeBathLaw b.side t density false + sparseProbeFreeBathLaw b.side t density true)
        rw [hSect, hEqQ]
        have hr : 0 ≤ r := div_nonneg b.side.property.le (Nat.cast_nonneg _)
        have hDist : 0 ≤ distance := (div_nonneg hr (by norm_num)).trans hDistance
        obtain ⟨den, hden, hdenFin, hDensity, hdom⟩ :=
          hEnvelope b v T hZ hl₀ S hS hε hμ hβ hL hDist hCap branch a₀ d ha₀ hd₀ htbd
        dsimp only at hdom
        rw [hTimeEq] at hdom
        exact ⟨den, hden, hdenFin, fun cs hc ↦ hDensity cs (fun i ↦ (hc i).trans hDistance), hdom⟩
      have hBound := hCost (fun branch h ↦ by
        obtain ⟨den, hDen, hDenFin, hCap, hDom⟩ := hDom branch h
        exact ⟨den, hDen, hDenFin, hCap, hs ▸ hDom⟩)
      change _ ≤ ENNReal.ofReal ((volume : Measure (Torus b.side)).real D / b.volume) *
        (ENNReal.ofReal (2 * u * ((k : ℕ) * T.val⁻¹)) * G) at hBound
      refine hBound.trans_eq ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal hG]
      have hPos : 0 ≤ 2 * u * ((k : ℕ) * T.val⁻¹) :=
        mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr T.property.le))
      rw [← ENNReal.ofReal_mul hPos, ← ENNReal.ofReal_mul (div_nonneg measureReal_nonneg b.volume_pos.le),
        show (volume : Measure (Torus b.side)).real D = (S.card : ℝ) * (r / 4) ^ 3 from
          volume_real_coldProbeQuarterCells b.side hp S]
      congr 1
      unfold C k
      ring
    · exact (warmQuarterThermalBathLoss_weighted_le_zero_of_zeroBath B v T hD s q n
        (Nat.eq_zero_of_not_pos hl) hBath).trans zero_le
  · have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hD' : D = ∅ := by simp [D, coldProbeHalfRegion, hE]
    have hE' : warmQuarterThermalBathContactLoss B v T D n = ∅ := by
      simp [warmQuarterThermalBathContactLoss, warmQuarterCycleInsertionLoss, hD']
    rw [hE', measure_empty, mul_zero]
    exact zero_le

end
end BoseEinstein





