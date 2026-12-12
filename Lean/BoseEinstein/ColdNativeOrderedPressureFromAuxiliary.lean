import BoseEinstein.ColdNativeOrderedPressureFromCoarse
import BoseEinstein.ColdNativeBoundedPressureFromAuxiliary
import BoseEinstein.ColdNativeHardSpherePressureFromComparisonAuxiliary
import BoseEinstein.ColdNativeComparisonProfile

/-! # Native auxiliary exchange input for the ordered attractive pressure -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere GoodSiteRouting GoodSiteWitness
open scoped Topology

noncomputable section

/-- The native auxiliary estimates on one admissible healing grid for
the exact attractive field of a rounded witness. -/
def ColdRoundedWitnessNativeAuxiliary (D l₀ gain : ℝ) (b : Box) (v : Interaction)
    (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let H := coldExchangeAuxiliarySide (max 1 K) (zero_lt_one.trans_le (le_max_left 1 K))
  let u := v.scatteringLength
  let r := (Real.pi / 2) * torusMeshWidth b.side m
  let f (x : Torus b.side) := (gain / r ^ 2) *
    sparseTorusEnvelopeReal b.side r (fun i : S ↦ torusMeshCenter b.side i.val) x
  ∀ (_ : S.Nonempty), ∃ coarse : ℕ, 0 < coarse ∧
    K ≤ torusMeshWidth b.side coarse ∧ torusMeshWidth b.side coarse ≤ 2 * K ∧
    match v with
    | .hardSphere a => hardSphereColdNativeComparisonAuxiliaryDefectBound b a H T coarse a.property f μ K l₀ D
    | .bounded a => boundedColdNativeAuxiliaryDefectBound b a H T coarse f μ u K l₀ D

set_option maxHeartbeats 2600000 in
private theorem exists_coldNativeUpperSparsePressureBound_densityDilation_of_auxiliary
    (v : Interaction) {ζ M D β₀ : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hM : 0 ≤ M) (hD : 0 ≤ D) (hβ₀ : 0 < β₀) :
    ∃ l₀ uSmall gain mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < uSmall ∧ 0 < gain ∧ 0 ≤ mass ∧
      ∀ {ρ : ℝ} (hρ : 0 < ρ) (b : Box) (T : Temperature) {K μ : ℝ},
      let w := v.densityDilation hρ
      let u := w.scatteringLength
      u ≤ uSmall → 1 ≤ K → 1 ≤ T.val⁻¹ →
      β₀ ≤ T.val⁻¹ / rescaledKineticCoefficient → 4 * K < b.side.val →
      u * K ^ 2 = 1 → 0 ≤ μ → μ * K ^ 2 ≤ M →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) w T) →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b w T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) w T) →
      ∀ {m n N : ℕ} (_hm : 0 < m) (_hMesh : m = n * N)
        (V : Finset GoodSiteWitness.Position),
      BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V →
      ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
      let S := subperiodWitnessSites V hValid
      let R := torusMeshWidth b.side m
      1 ≤ R → (Real.pi / 2) * R ≤ K →
      ColdRoundedWitnessNativeAuxiliary D l₀ gain b w T K μ S →
      coldNativeUpperSparsePressureBound b w T S gain μ mass := by
  cases v with
  | hardSphere a =>
    obtain ⟨l₀, u₀, gain, mass, hl₀, hl₁, hu₀, hGain, hMass, hPressure⟩ :=
      exists_coldNativeHardSphereUpperSparsePressureBound_of_comparisonAuxiliary hζ hζ₁ hM hD hβ₀
    let uSmall := min u₀ (min ((l₀ / 2) ^ 2) (l₀ / 2))
    have huSmall : 0 < uSmall := lt_min hu₀ (lt_min (by positivity) (half_pos hl₀))
    refine ⟨l₀, uSmall, gain, mass, hl₀, hl₁, huSmall, hGain, hMass, ?_⟩
    intro ρ hρ b T K μ w u hu hK hβ hβ' hSide huK hμ hμK hZ hSupport
      m n N hm hMesh V hV hValid S R hR hrK hAux
    let a' : SideLength := ⟨u, w.scatteringLength_pos⟩
    have hw : w = .hardSphere a' := rfl
    have hTiny := hu.trans (min_le_right u₀ _)
    have hu₀' := hu.trans (min_le_left u₀ _)
    have huMesh := hTiny.trans (min_le_left _ (l₀ / 2))
    have huRange : u / 2 ≤ l₀ / 4 := by
      have h := hTiny.trans (min_le_right ((l₀ / 2) ^ 2) _)
      linarith only [h]
    rw [hw] at hZ hSupport hAux ⊢
    refine hPressure b a' T hK hu₀' huMesh huRange hβ hβ' hSide huK hμ hμK hZ hSupport
      hm hMesh V hV hValid hR hrK ?_
    simpa only [ColdRoundedWitnessNativeAuxiliary, max_eq_right hK, Interaction.scatteringLength] using hAux
  | bounded a =>
    obtain ⟨p, C, R₀, hp, hp₀, hC, hSupp, hPos, hProfile⟩ :=
      exists_boundedDensityDilation_scatteringLengthProfile a
    obtain ⟨l₀, u₀, gain, mass, hl₀, hl₁, hu₀, hGain, hMass, hPressure⟩ :=
      exists_coldNativeBoundedUpperSparsePressureBound_of_auxiliary
        p hp hp₀ hC hSupp hPos hζ hζ₁ hM hD hβ₀
    let uSmall := min u₀ (min ((l₀ / 2) ^ 2) (l₀ / (4 * (|R₀| + 1))))
    have huSmall : 0 < uSmall := lt_min hu₀ (lt_min (by positivity) (by positivity))
    refine ⟨l₀, uSmall, gain, mass, hl₀, hl₁, huSmall, hGain, hMass, ?_⟩
    intro ρ hρ b T K μ w u hu hK hβ hβ' hSide huK hμ hμK _ hSupport
      m n N hm hMesh V hV hValid S R hR hrK hAux
    let a' := a.canonicalDilation (densityDilationScale hρ) (canonicalKineticDilationAmplitude (densityDilationScale hρ))
    have hw : w = .bounded a' := rfl
    have huPos := w.scatteringLength_pos
    have hu₀' := hu.trans (min_le_left u₀ _)
    have hTiny := hu.trans (min_le_right u₀ _)
    have huMesh := hTiny.trans (min_le_left _ (l₀ / (4 * (|R₀| + 1))))
    have hTiny' := (le_div_iff₀ (by positivity : 0 < 4 * (|R₀| + 1))).1
      (hTiny.trans (min_le_right ((l₀ / 2) ^ 2) _))
    have huRange : u * R₀ ≤ l₀ / 4 := calc
      _ ≤ u * (|R₀| + 1) := mul_le_mul_of_nonneg_left
        ((le_abs_self R₀).trans (by linarith only)) huPos.le
      _ ≤ _ := by linarith only [hTiny', show u * (4 * (|R₀| + 1)) = 4 * (u * (|R₀| + 1)) by ring]
    have hp' : LocalTorusComparisonProfile w p u R₀ := hProfile hρ
    rw [hw] at hp' hSupport hAux ⊢
    refine hPressure b a' T (u := a'.scatteringLength) hK huPos hu₀' huMesh huRange hβ hβ' hSide huK hμ hμK hp' hSupport
      hm hMesh V hV hValid hR hrK ?_
    simpa only [ColdRoundedWitnessNativeAuxiliary, max_eq_right hK, Interaction.scatteringLength] using hAux

set_option maxHeartbeats 2600000 in
/-- For either original interaction, the physical auxiliary defect and
plateau readout give the exact ordered cold attractive pressure.
All finite auxiliary and scattering scales are fixed before the limits. -/
theorem exists_ordered_coldNativeUpperSparsePressureBound_of_auxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D) (coarseMultiplier : ℝ := 4) :
    ∃ l₀ gain mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ 0 ≤ mass ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (ColdRoundedWitnessNativeAuxiliary D l₀ gain) coarseMultiplier →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b v' τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b v' τ S gain μ mass) coarseMultiplier) := by
  let c := rescaledKineticCoefficient
  let M := 108 / c
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hM : 0 ≤ M := div_nonneg (by norm_num) hc.le
  obtain ⟨l₀, uSmall, gain, mass, hl₀, hl₁, huSmall, hGain, hMass, hPressure⟩ :=
    exists_coldNativeUpperSparsePressureBound_densityDilation_of_auxiliary v hζ hζ₁ hM hD zero_lt_one
  refine ⟨l₀, gain, mass, hl₀, hl₁, hGain, hMass, ?_⟩
  intro hAux
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hβ := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀
    le_rfl zero_lt_one hCold
  have hu₀ : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  unfold EventuallyColdRoundedWitnesses at hAux ⊢
  filter_upwards [hAux, eventually_ge_atTop (1 : ℝ)] with nominal hnAux hNominal
  filter_upwards [hnAux, hPart, hFree, hu₀.eventually_lt_const huSmall,
    hβ.eventually_ge_atTop (max 1 c), hK.eventually_ge_atTop (1 : ℝ),
    hK.eventually_ge_atTop ((Real.pi / 2) * ((base : ℝ) * nominal))]
    with i hiAux hiPart hiFree hiU hiβ hiK hiScale
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiAux, hiPart, hiFree,
    hSide.eventually_gt_atTop (4 * densityDilationHealingLength v (hρ i))]
    with box hbAux hbPart hbFree hbSide
  intro b w τ K μ mesh m R n L V hV hValid
  have hMesh : m = n * L := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hRound : R ∈ Ico nominal ((base : ℝ) * nominal) := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal ((base : ℝ) * nominal)
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hR : (Real.pi / 2) * R ≤ K :=
    (mul_le_mul_of_nonneg_left hRound.2.le (by positivity)).trans hiScale
  have hβ' : 1 ≤ τ.val⁻¹ / c := (le_div_iff₀ hc).2 (by simpa only [one_mul] using (le_max_right 1 c).trans hiβ)
  have hu := w.scatteringLength_pos
  have huK : w.scatteringLength * K ^ 2 = 1 := by
    change w.scatteringLength * (Real.sqrt w.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu.le, mul_inv_cancel₀ hu.ne']
  have hμ : 0 ≤ μ := mul_nonneg hM hu.le
  have hμK : μ * K ^ 2 ≤ M := by
    change (M * w.scatteringLength) * K ^ 2 ≤ M
    rw [mul_assoc, huK, mul_one]
  have hZ (j : ℕ) (hj : j ≤ b.particles) :
      0 < interactionPartitionFunction (b.withParticles j) w τ := by
    have h := (hbPart (b.particles - j) (Nat.sub_le _ _)).1
    rwa [Nat.sub_sub_self hj] at h
  have hSupp (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w τ - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  exact hPressure (hρ i) b τ hiU.le hiK ((le_max_left _ _).trans hiβ) hβ' hbSide huK hμ hμK
    hZ hSupp (mesh.siteCount_pos hBase) hMesh V hV hValid (hNominal.trans hRound.1) hR (hbAux mesh V hV hValid)

end
end BoseEinstein
