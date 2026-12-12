import BoseEinstein.CycleInsertionSmallRange
import BoseEinstein.CanonicalTerminalShortCycleThermodynamic

/-! # Accepted fixed-length insertions at positive finite scaled temperature -/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory Set
open OAI.HardSphere
open scoped ENNReal Topology

noncomputable section

theorem cycleInsertionAcceptance_le_one (b : Box) (v : Interaction) (T : Temperature)
    {m k : ℕ} (hk : 0 < k) (hZ : 0 < interactionPartitionFunction (b.withParticles m) v T) :
    cycleInsertionAcceptance b v T m hk ≤ 1 := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure (b.withParticles m) v T hZ
  let P := (canonicalLoopMeasure (b.withParticles m) v T).prod (zeroWindingCycleLaw b (T.val⁻¹ / 2) hk)
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := P))

set_option maxHeartbeats 1400000 in
/-- A finite inserted cycle has vanishing torus self-contact probability
when its range shrinks in density units and its scaled period stays positive. -/
theorem eventually_cycleInsertionSelfContact_le
    {ι : Type*} {f : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) {β : ℝ} (hβ : 0 < β)
    (hTemp : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) f (𝓝 β))
    (hRange : Tendsto (fun i ↦ confinementRange (v i) / densityLength (ρ i)) f (𝓝 0))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (k : ℕ) (j l : Fin k) (hjl : j < l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f, OAI.HardSphere.Bridge.law
      (pinnedBridgeTorusContact (b i).side ((2 * k : ℕ) * ((T i).val⁻¹ / 2)) (confinementRange (v i)) j l) ≤
        ENNReal.ofReal ε := by
  let d (i : ι) := ((2 * k : ℕ) : ℝ) * ((T i).val⁻¹ / 2)
  let d₀ := (k : ℝ) * (β / (4 * Real.pi))
  have h₀ : 0 < d₀ := by dsimp only [d₀]; exact mul_pos (Nat.cast_pos.mpr j.pos) (by positivity)
  have hScale (i : ι) : d i / densityLength (ρ i) ^ 2 =
      (k : ℝ) * (scaledInverseTemperature (ρ i) (T i) / (4 * Real.pi)) := by
    rw [← scaledHalfTime_eq]
    dsimp only [d]
    push_cast
    ring
  have hTime : Tendsto (fun i ↦ d i / densityLength (ρ i) ^ 2) f (𝓝 d₀) :=
    ((hTemp.div_const (4 * Real.pi)).const_mul (k : ℝ)).congr (fun i ↦ (hScale i).symm)
  obtain ⟨a, ha, hBin⟩ := smallRange_pinnedBridgeLegContact (half_pos h₀)
    (show d₀ / 2 ≤ 2 * d₀ by linarith) j l hjl (half_pos hε)
  let C := pinnedBridgeBinMomentConstant * (2 * (k : ℝ)) ^ 4 * 4 ^ 8
  have hWrap : Tendsto (fun i ↦ pinnedBridgeBinMomentConstant * (2 * d i) ^ 4 / ((b i).side.val / 4) ^ 8)
      f (𝓝 0) := by
    have hPow := (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp hSideHeat
    have h := (tendsto_inv_atTop_zero.comp hPow).const_mul C
    rw [mul_zero] at h
    refine h.congr ?_
    intro i
    change C * (((b i).side.val ^ 2 * (T i).val) ^ 4)⁻¹ = _
    dsimp only [C, d]
    push_cast
    field_simp [(T i).property.ne', (b i).side.property.ne']
  filter_upwards [(tendsto_order.1 hRange).2 a ha,
    hTime.eventually (Ioo_mem_nhds (half_lt_self h₀) (by linarith : d₀ < 2 * d₀)),
    (tendsto_order.1 hWrap).2 (ε / 2) (half_pos hε)] with i hR hD hW
  have hd : 0 ≤ d i := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (inv_nonneg.mpr (T i).property.le) (by norm_num))
  have hTor := measure_pinnedBridgeTorusContact_le (b i).side (r := confinementRange (v i)) hd j l
  rw [pinnedBridgeBinContact_scale hd (densityLength_pos (hρ i)) j l] at hTor
  have hSmall := hBin _ ⟨div_nonneg (confinementRange_pos (v i)).le (densityLength_pos (hρ i)).le, hR.le⟩
    _ ⟨hD.1.le, hD.2.le⟩
  exact (hTor.trans (add_le_add hSmall (ENNReal.ofReal_le_ofReal hW.le))).trans_eq (by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
    congr 1
    ring)

set_option maxHeartbeats 1800000 in
/-- Fixed-length zero-winding insertion is accepted with probability
tending to one under a uniform lifted half-increment entropy bound. -/
theorem tendsto_cycleInsertionAcceptance_toReal_of_halfIncrementEntropy
    {ι : Type*} {f : Filter ι} (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (m : ι → ℕ) {k : ℕ} (hk : 0 < k)
    {β density K : ℝ} (hβ : 0 < β) (hK : 0 ≤ K)
    (hTemp : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) f (𝓝 β))
    (hRange : Tendsto (fun i ↦ confinementRange (v i) / densityLength (ρ i)) f (𝓝 0))
    (hSideHeat : Tendsto (fun i ↦ (b i).side.val ^ 2 * (T i).val) f atTop)
    (hDensity : Tendsto (fun i ↦ ((m i : ℝ) / (b i).volume) / ρ i) f (𝓝 density))
    (hZ : ∀ᶠ i in f, 0 < interactionPartitionFunction ((b i).withParticles (m i)) (v i) (T i))
    (hEntropy : ∀ᶠ i in f, ∀ j : Fin (m i),
      klDiv (canonicalHalfIncrementLaw ((b i).withParticles (m i)) (v i) (T i) j)
        (freeHalfIncrementLaw ((T i).val⁻¹ / 2)) ≤ ENNReal.ofReal K) :
    Tendsto (fun i ↦ (cycleInsertionAcceptance (b i) (v i) (T i) (m i) hk).toReal) f (𝓝 1) := by
  obtain ⟨C, hC, hContact⟩ := exists_cycleInsertion_contact_constant
  let Q := 1 + K + 3 * Real.log (Real.sqrt 2)
  let t (i : ι) := (T i).val⁻¹ / 2
  let R (i : ι) := confinementRange (v i)
  let r (i : ι) := R i / densityLength (ρ i)
  let bnd (i : ι) := (2 * (m i : ℝ) * (k : ℝ)) *
    (C * (R i ^ 3 * Q + 2 * t i * R i) / (b i).volume)
  have hBathLoss : Tendsto bnd f (𝓝 0) := by
    have hZero := ((hRange.pow 3).mul_const Q).add ((hTemp.div_const (4 * Real.pi)).mul hRange)
    have h := (hDensity.mul hZero).const_mul (2 * (k : ℝ) * C)
    simp only [zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_mul, mul_zero, add_zero] at h
    refine h.congr ?_
    intro i
    change (2 * (k : ℝ) * C) * (((m i : ℝ) / (b i).volume) / ρ i *
      (r i ^ 3 * Q + (scaledInverseTemperature (ρ i) (T i) / (4 * Real.pi)) * r i)) = bnd i
    have hScale₁ : r i ^ 3 = ρ i * R i ^ 3 := by
      dsimp only [r]
      rw [div_pow, densityLength_cube (hρ i), div_inv_eq_mul, mul_comm]
    have hScale₂ : (scaledInverseTemperature (ρ i) (T i) / (4 * Real.pi)) * r i = ρ i * (2 * t i * R i) := by
      dsimp only [r, t]
      rw [← scaledHalfTime_eq, div_mul_div_comm, ← pow_succ, densityLength_cube (hρ i), div_inv_eq_mul]
      ring
    rw [hScale₁, hScale₂]
    dsimp only [bnd]
    field_simp [(hρ i).ne', (b i).volume_pos.ne']
  have hUpper : ∀ᶠ i in f, (cycleInsertionAcceptance (b i) (v i) (T i) (m i) hk).toReal ≤ 1 :=
    hZ.mono fun i hi ↦ by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
        (cycleInsertionAcceptance_le_one (b i) (v i) (T i) hk hi)
  apply tendsto_order.mpr
  refine ⟨?_, fun a ha ↦ hUpper.mono fun _ h ↦ h.trans_lt ha⟩
  intro a ha
  let ε := min ((1 - a) / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε₁ : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hεa : a < 1 - ε := by
    have h := min_le_left ((1 - a) / 2) (1 / 2)
    change ε ≤ _ at h
    linarith
  let δ := ε / (2 * (k : ℝ) ^ 2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hSelf : ∀ᶠ i in f, ∀ j l : Fin k, j < l → OAI.HardSphere.Bridge.law
      (pinnedBridgeTorusContact (b i).side ((2 * k : ℕ) * t i) (R i) j l) ≤ ENNReal.ofReal δ := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun l ↦ ?_
    by_cases h : j < l
    · exact (eventually_cycleInsertionSelfContact_le b v T ρ hρ hβ hTemp hRange hSideHeat k j l h hδ).mono
        (fun _ hi _ ↦ hi)
    · exact Eventually.of_forall fun _ hjl ↦ (h hjl).elim
  filter_upwards [hZ, hEntropy, (tendsto_order.1 hBathLoss).2 _ (half_pos hε), hSelf] with i hi hEnt hB hS
  have hSum : (∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ j < l),
      OAI.HardSphere.Bridge.law (pinnedBridgeTorusContact (b i).side ((2 * k : ℕ) * t i) (R i) j l)) ≤
        ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ ∑ _j : Fin k, ∑ _l : Fin k, ENNReal.ofReal δ := by
        apply Finset.sum_le_sum
        intro j _
        exact (Finset.sum_le_sum fun l hl ↦ hS j l (Finset.mem_filter.mp hl).2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ zero_le))
      _ = ENNReal.ofReal (ε / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        dsimp only [δ]
        field_simp
  have hAdd : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
    congr 1
    ring
  have hBad := (hContact (b i) (v i) (T i) hk hi hK hEnt).trans
    ((add_le_add (ENNReal.ofReal_le_ofReal hB.le) hSum).trans_eq hAdd)
  have hAc := cycleInsertionAcceptance_ge_of_compl_le (b i) (v i) (T i) hk hi hε.le hBad
  have hAc' := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (cycleInsertionAcceptance_le_one (b i) (v i) (T i) hk hi)) hAc
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁)] at hAc'
  exact hεa.trans_le hAc'

end
end BoseEinstein
