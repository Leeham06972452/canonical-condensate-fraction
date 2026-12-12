import BoseEinstein.ExchangeFillingColdCanonicalLower
import BoseEinstein.ExchangeFillingAuxiliaryAffineLower
import BoseEinstein.ExchangeFillingScaleWave
import BoseEinstein.CanonicalVacuumSupportingLine
import BoseEinstein.LocalExchangeEntropySupport

/-! # The sharp cold Fock lower bound on finite auxiliary tori -/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 2200000 in
/-- The sharp quadratic limit gives its tangent simultaneously in all
admissible canonical sectors of each cold auxiliary torus. An affine
high-density comparison confines a possible violating sector to a compact
density interval. -/
theorem eventually_auxiliary_coldCanonical_tangent
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (L : ι → SideLength) (hL : Tendsto (fun i ↦ (L i).val) l atTop)
    (β : ι → ℝ) (hβ : ∀ i, 0 < β i) (hCold : Tendsto β l atTop)
    (d : ℝ) (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    let w (i : ι) := v.densityDilation (hρ i)
    let τ (i : ι) : Temperature := ⟨(β i * rescaledKineticCoefficient)⁻¹,
      inv_pos.mpr (mul_pos (hβ i) rescaledKineticCoefficient_pos)⟩
    let u (i : ι) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    (∀ᶠ i in l, u i ^ (-(1 / 2 : ℝ)) ≤ (L i).val) →
    ∀ᶠ i in l, ∀ n : ℕ, let b : Box := ⟨n, L i⟩
      0 < interactionPartitionFunction b (w i) (τ i) →
      (2 * d * b.density - d ^ 2 - ε) * u i ≤
        rescaledKineticCoefficient * canonicalSpecificFreeEnergy b (w i) (τ i) + idealContinuumLogPressure (β i) / β i := by
  intro w τ u hHeal
  let e (i : ι) (b : Box) := rescaledKineticCoefficient * canonicalSpecificFreeEnergy b (w i) (τ i) +
    idealContinuumLogPressure (β i) / β i
  let bad (i : ι) (n : ℕ) : Prop := let b : Box := ⟨n, L i⟩
    0 < interactionPartitionFunction b (w i) (τ i) ∧ e i b < (2 * d * b.density - d ^ 2 - ε) * u i
  have hu (i : ι) : 0 < u i := mul_pos (Real.rpow_pos_of_pos (hρ i) _) v.scatteringLength_pos
  obtain ⟨C, hC, hAffine⟩ := exists_eventually_auxiliary_canonicalAffineLower
    v ρ hρ hρ₀ L hL β hβ one_pos (hCold.eventually_ge_atTop 1) (2 * d + 1) hHeal
  by_contra hFail
  have hOften : ∃ᶠ i in l, ∃ n, bad i n := by
    refine (not_eventually.mp hFail).mono fun i hi ↦ ?_
    simp only [not_forall, not_le] at hi
    obtain ⟨j, hj, hj'⟩ := hi
    exact ⟨j, hj, hj'⟩
  classical
  let n (i : ι) := if h : ∃ n, bad i n then h.choose else 0
  let B (i : ι) : Box := ⟨n i, L i⟩
  have hSelect (i : ι) (hi : ∃ n, bad i n) : bad i (n i) := by
    simpa only [n, dite_eq_left hi] using hi.choose_spec
  have hZ (i : ι) : 0 < interactionPartitionFunction (B i) (w i) (τ i) := by
    by_cases hi : ∃ n, bad i n
    · exact (hSelect i hi).1
    · change 0 < interactionPartitionFunction ⟨n i, L i⟩ (w i) (τ i)
      have hni : n i = 0 := by simp only [n, dite_eq_right hi]
      rw [hni]
      change 0 < interactionPartitionFunction ((⟨0, L i⟩ : Box).withParticles 0) (w i) (τ i)
      rw [interactionPartitionFunction_withParticles_zero]
      exact one_pos
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hOften)
  let f : Filter ι := U
  have hf : f ≤ l := hU.trans inf_le_left
  have hBad : ∀ᶠ i in f, bad i (n i) :=
    (show ∀ᶠ i in f, ∃ n, bad i n from hU.trans inf_le_right (mem_principal_self _)).mono hSelect
  have hCompact : ∀ᶠ i in f, (B i).density ∈ Icc 0 C := by
    filter_upwards [hBad, hAffine.filter_mono hf] with i hi hAi
    have hBound : ((2 * d + 1) * (B i).density - C) * u i ≤ e i (B i) := hAi (n i) (hZ i)
    have hLt := (mul_lt_mul_iff_left₀ (hu i)).1 (hBound.trans_lt hi.2)
    refine ⟨div_nonneg (Nat.cast_nonneg _) (B i).volume_pos.le, ?_⟩
    nlinarith only [hLt, hε, sq_nonneg d]
  obtain ⟨d', hd', hLimit⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun i ↦ (B i).density)) hCompact
  have hDensity : Tendsto (fun i ↦ (B i).density) f (𝓝 d') := hLimit
  let M := 2 * d * C + 1
  have hM : 0 ≤ M := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) hC.le) zero_le_one
  have hData : ∀ᶠ i in f, u i ^ (-(1 / 2 : ℝ)) ≤ (B i).side.val ∧ (B i).density ≤ C ∧ e i (B i) ≤ M * u i := by
    filter_upwards [hHeal.filter_mono hf, hCompact, hBad] with i hHi hi hBi
    refine ⟨hHi, hi.2, hBi.2.le.trans (mul_le_mul_of_nonneg_right ?_ (hu i).le)⟩
    dsimp only [M]
    linarith only [mul_le_mul_of_nonneg_left hi.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd),
      sq_nonneg d, hε]
  have hLo := eventually_densityDilation_coldCanonicalFreeEnergy_ge_auxiliary
    v ρ hρ (hρ₀.mono_left hf) B β hβ (hCold.mono_left hf) (hL.mono_left hf) hC.le hM
    hDensity hZ hData (ε / 2) (half_pos hε)
  have hTanLim := ((hDensity.const_mul (2 * d)).sub_const (d ^ 2)).sub_const ε
  have hTangent := hTanLim.eventually_lt_const (show 2 * d * d' - d ^ 2 - ε < d' ^ 2 - ε / 2 by
    nlinarith only [sq_nonneg (d' - d), hε])
  have hFalse : ∀ᶠ i in f, False := by
    filter_upwards [hLo, hTangent, hBad] with i hLower hTan hi
    have hUpper : e i (B i) / u i < 2 * d * (B i).density - d ^ 2 - ε := (div_lt_iff₀ (hu i)).2 hi.2
    exact (not_lt_of_ge hLower) (hUpper.trans hTan)
  exact hFalse.exists.choose_spec

private theorem auxiliaryFock_tangent_le {L : SideLength} {w : Interaction}
    (s : FockSpectralTrial L w) {β u P x y : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (hE : Summable s.weightedSectorEnergy)
    (hTangent : ∀ n : ℕ, let b : Box := ⟨n, L⟩
      0 < interactionPartitionFunction b w
        ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩ →
      (x * b.density + y) * u ≤
        rescaledKineticCoefficient * canonicalSpecificFreeEnergy b w
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩ + P) :
    x * (s.meanParticles / L.val ^ 3) + y -
      (Real.log (1 + s.meanParticles) + (1 + 2 * Real.log 2)) / (β * (u * L.val ^ 3)) ≤
      (s.rescaledFreeEnergy hβ / L.val ^ 3 + P) / u := by
  let c := rescaledKineticCoefficient
  let τ : Temperature := ⟨(β * c)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  let V := L.val ^ 3
  let e := Real.log (1 + s.meanParticles) + (1 + 2 * Real.log 2)
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hV : 0 < V := pow_pos L.property 3
  have hDev : HasSum (fun n ↦ s.numberWeight n * |(n : ℝ) - 0|) s.meanParticles := by
    convert s.number_summable.hasSum using 1
    · funext n
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg n)]
    · rfl
  have hLine (n : ℕ) (hn : 0 < s.numberWeight n) :
      (y * u - P) * V / c + (x * u / c) * (n : ℝ) ≤ canonicalFreeEnergy ⟨n, L⟩ w τ := by
    have h := hTangent n (s.partition_pos τ hn)
    apply (mul_le_mul_iff_right₀ hc).1
    apply (div_le_div_iff_of_pos_right hV).1
    calc
      _ = (x * ((n : ℝ) / V) + y) * u - P := by
        field_simp [hc.ne', hV.ne']
        ring
      _ ≤ _ := (sub_le_iff_le_add).2 (by
        change (x * ((n : ℝ) / V) + y) * u ≤ c * (canonicalFreeEnergy ⟨n, L⟩ w τ / V) + P at h
        simpa only [mul_div_assoc] using h)
  have hF := s.exchangeSupportingLine_freeEnergy_le τ 0
    (base := (y * u - P) * V / c) (slope := x * u / c) (error := 0) (N := 0)
    hE (by simpa only [Nat.cast_zero] using hDev) hDev
    (fun n hn ↦ by simpa only [sub_zero, zero_mul] using hLine n hn)
  simp only [sub_zero, zero_mul] at hF
  apply (le_div_iff₀ hu).2
  have hMul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF hc.le) hV.le
  change (x * (s.meanParticles / V) + y - e / (β * (u * V))) * u ≤
    s.rescaledFreeEnergy hβ / V + P
  calc
    _ = c * ((y * u - P) * V / c + (x * u / c) * s.meanParticles - τ.val * e) / V + P := by
      change _ = c * ((y * u - P) * V / c + (x * u / c) * s.meanParticles - (β * c)⁻¹ * e) / V + P
      field_simp [hβ.ne', hu.ne', hc.ne', hV.ne']
      ring
    _ ≤ _ := add_le_add hMul le_rfl

set_option maxHeartbeats 2200000 in
/-- The sharp lower bound for the actual cold auxiliary Fock trial, with
bounded limiting mean density on tori comparable to the healing length.
No local equilibrium or translation invariance assumption is required. -/
theorem eventually_densityDilation_coldFockFreeEnergy_ge_auxiliary
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (L : ι → SideLength) (K β : ι → ℝ) (hβ : ∀ i, 0 < β i)
    (hCold : Tendsto β l atTop) (hK : Tendsto K l atTop)
    (s : ∀ i, FockSpectralTrial (L i) (v.densityDilation (hρ i)))
    {d R : ℝ} (hd : 0 ≤ d) (hR : 1 ≤ R)
    (hDensity : Tendsto (fun i ↦ (s i).meanParticles / (L i).val ^ 3) l (𝓝 d))
    (hEnergy : ∀ᶠ i in l, Summable (s i).weightedSectorEnergy) :
    let u (i : ι) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    (∀ᶠ i in l, K i ≤ (L i).val ∧ (L i).val ≤ R * K i ∧ u i * K i ^ 2 = 1) →
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, d ^ 2 - ε ≤
      ((s i).rescaledFreeEnergy (hβ i) / (L i).val ^ 3 + idealContinuumLogPressure (β i) / β i) / u i := by
  intro u hScale ε hε
  have hu (i : ι) : 0 < u i := mul_pos (Real.rpow_pos_of_pos (hρ i) _) v.scatteringLength_pos
  have hSide : Tendsto (fun i ↦ (L i).val) l atTop :=
    tendsto_atTop_mono' l (hScale.mono fun _ hi ↦ hi.1) hK
  have hK₁ := hK.eventually_ge_atTop 1
  have hHeal : ∀ᶠ i in l, u i ^ (-(1 / 2 : ℝ)) ≤ (L i).val := by
    filter_upwards [hK₁, hScale] with i hi hs
    have hSquare : (u i ^ (-(1 / 2 : ℝ))) ^ 2 = (u i)⁻¹ := by
      rw [← Real.rpow_mul_natCast (hu i).le]
      norm_num
      exact Real.rpow_neg_one _
    have hKsq : K i ^ 2 = (u i)⁻¹ := by
      rw [← one_div, eq_div_iff (hu i).ne', mul_comm]
      exact hs.2.2
    have hPos := Real.rpow_pos_of_pos (hu i) (-(1 / 2 : ℝ))
    have hEq : u i ^ (-(1 / 2 : ℝ)) = K i := by
      simpa only [Real.sqrt_sq hPos.le, Real.sqrt_sq (zero_le_one.trans hi)] using
        congrArg Real.sqrt (hSquare.trans hKsq.symm)
    rw [hEq]
    exact hs.1
  have hTangent := eventually_auxiliary_coldCanonical_tangent v ρ hρ hρ₀ L hSide β hβ hCold d hd
    (show 0 < ε / 4 by positivity) hHeal
  let C := Real.log (1 + (d + 1)) + 3 * Real.log R + 8 + 2 * Real.log 2
  have hSqrt : Tendsto (fun i ↦ Real.sqrt (K i)) l atTop := Real.tendsto_sqrt_atTop.comp hK
  have hSmall : Tendsto (fun i ↦ C / Real.sqrt (K i)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hSqrt).const_mul C
  have hLimit := (tendsto_order.1 (hDensity.const_mul (2 * d))).1 (2 * d * d - ε / 4)
    (by linarith only [hε])
  let q (i : ι) := (s i).meanParticles
  have hq (i : ι) : 0 ≤ q i :=
    tsum_nonneg fun n ↦ mul_nonneg ((s i).numberWeight_nonneg n) (Nat.cast_nonneg _)
  have hBound := (hDensity.eventually_lt_const (show d < d + 1 by exact lt_add_one d))
  filter_upwards [hTangent, hEnergy, hScale, hK₁, hCold.eventually_ge_atTop 1,
    hSmall.eventually_lt_const (show 0 < ε / 4 by positivity), hLimit, hBound] with
    i hTi hEi hSi hKi hBi hSm hLim hN
  have hCount : q i ≤ (d + 1) * ((1 : ℝ) * (L i).val ^ 3) := by
    simpa only [one_mul] using (div_le_iff₀ (pow_pos (L i).property 3)).mp hN.le
  have hEnt := exchangeFilling_numberEntropy_normalized_le (βstar := 1) one_pos hBi
    (hu i) (le_rfl : (1 : ℝ) ≤ 1) hKi hSi.1 hSi.2.1 hR (add_nonneg hd zero_le_one) (hq i) hCount hSi.2.2
  have hEnt' : (Real.log (1 + q i) + (1 + 2 * Real.log 2)) /
      (β i * (u i * (L i).val ^ 3)) < ε / 4 := by
    have h := hEnt.trans_lt (by simpa only [C, one_mul] using hSm)
    simpa only [one_mul] using h
  have hLo := auxiliaryFock_tangent_le (s i) (hβ i) (hu i) hEi (P := idealContinuumLogPressure (β i) / β i)
    (x := 2 * d) (y := -(d ^ 2) - ε / 4) (fun n hn ↦ by
      have h := hTi n hn
      convert h using 1
      ring)
  change 2 * d * (q i / (L i).val ^ 3) + (-(d ^ 2) - ε / 4) -
    (Real.log (1 + q i) + (1 + 2 * Real.log 2)) / (β i * (u i * (L i).val ^ 3)) ≤ _ at hLo
  change 2 * d * d - ε / 4 < 2 * d * (q i / (L i).val ^ 3) at hLim
  nlinarith only [hLo, hEnt', hLim, hε]

/-- The cold auxiliary states supply the sharp-lower premise of the
physical coarse filling comparison on every ultrafilter refinement. -/
theorem cold_auxiliaryFock_exchangeFillingLower
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ l (𝓝 0)) (L : ι → SideLength) (K β thermal : ι → ℝ) (hβ : ∀ i, 0 < β i)
    (hCold : Tendsto β l atTop) (hThermal : Tendsto thermal l (𝓝 0)) (hK : Tendsto K l atTop)
    (s : ∀ i, FockSpectralTrial (L i) (v.densityDilation (hρ i))) {R : ℝ} (hR : 1 ≤ R)
    (hEnergy : ∀ᶠ i in l, Summable (s i).weightedSectorEnergy) :
    let u (i : ι) := ρ i ^ (1 / 3 : ℝ) * v.scatteringLength
    let d (i : ι) := (s i).meanParticles / (L i).val ^ 3
    let f (i : ι) := ((s i).rescaledFreeEnergy (hβ i) / (L i).val ^ 3 + idealContinuumLogPressure (β i) / β i) / u i
    (∀ᶠ i in l, K i ≤ (L i).val ∧ (L i).val ≤ R * K i ∧ u i * K i ^ 2 = 1) →
    ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ b₀ d₀ : ℝ,
      Tendsto thermal (U : Filter ι) (𝓝 b₀) → Tendsto d (U : Filter ι) (𝓝 d₀) →
      (∃ C : ℝ, ∀ᶠ i in (U : Filter ι), f i ≤ C) →
      ∀ ε > 0, ∀ᶠ i in (U : Filter ι), localScatteringPolynomial b₀ d₀ - ε ≤ f i := by
  intro u d f hScale U hU b₀ d₀ hb hd _ ε hε
  have hb₀ : b₀ = 0 := tendsto_nhds_unique hb (hThermal.mono_left hU)
  have hD (i : ι) : 0 ≤ d i := div_nonneg
    (tsum_nonneg fun n ↦ mul_nonneg ((s i).numberWeight_nonneg n) (Nat.cast_nonneg _))
    (pow_nonneg (L i).property.le 3)
  have hd₀ : 0 ≤ d₀ := ge_of_tendsto hd (Eventually.of_forall hD)
  rw [hb₀, show localScatteringPolynomial 0 d₀ = d₀ ^ 2 by unfold localScatteringPolynomial; ring]
  exact eventually_densityDilation_coldFockFreeEnergy_ge_auxiliary
    v ρ hρ (hρ₀.mono_left hU) L K β hβ (hCold.mono_left hU) (hK.mono_left hU)
    s hd₀ hR hd (hEnergy.filter_mono hU) (hScale.filter_mono hU) ε hε

end
end BoseEinstein
