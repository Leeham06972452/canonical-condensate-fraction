import BoseEinstein.ColdNativeOrderedPressureFromAuxiliary
import BoseEinstein.WarmSparsePressureFromCoarse

/-! Ordered warm attractive pressure from the physical auxiliary exchange. -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere GoodSiteRouting GoodSiteWitness
open scoped Topology ENNReal
open private continuous_sparseTorusEnvelopeReal_cold from BoseEinstein.SparseFieldBoundedColdUniformSmoothing
open private sparseTorusEnvelopeReal_mem_Icc from BoseEinstein.SparseThinPressureMesh

noncomputable section

set_option maxHeartbeats 2600000 in
-- The hard-sphere auxiliary uses the bounded local comparison form.
theorem exists_warmNativeHardSphereUpperSparsePressureBound_of_comparisonAuxiliary
    {ζ M D β₀ β₁ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) :
    ∃ l₀ u₀ gain mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < u₀ ∧ 0 < gain ∧ 0 ≤ mass ∧
      ∀ (b : Box) (a : SideLength) (T : Temperature) {K μ : ℝ} (hK : 1 ≤ K),
      let H := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
      let u := a.val
      u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u / 2 ≤ l₀ / 4 →
      β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → β₁ ≤ T.val⁻¹ / rescaledKineticCoefficient → 4 * K < b.side.val →
      u * K ^ 2 = 1 → 0 ≤ μ → μ * K ^ 2 ≤ M →
      (∀ j ≤ b.particles,
        0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T) →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      ∀ {m n N : ℕ} (_hm : 0 < m) (_hMesh : m = n * N)
        (V : Finset GoodSiteWitness.Position),
      BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V →
      ∀ hValid : ∀ w ∈ V, ∀ j, w j < m,
      let S := subperiodWitnessSites V hValid
      let R := torusMeshWidth b.side m
      let r := (Real.pi / 2) * R
      max 1 β₀⁻¹ ≤ R → r ≤ K →
      (∀ (_ : S.Nonempty), ∃ coarse : ℕ, 0 < coarse ∧
        K ≤ torusMeshWidth b.side coarse ∧ torusMeshWidth b.side coarse ≤ 2 * K ∧
        hardSphereColdNativeComparisonAuxiliaryDefectBound b a H T coarse a.property
          (fun x ↦ (gain / r ^ 2) *
            sparseTorusEnvelopeReal b.side r (fun i : S ↦ torusMeshCenter b.side i.val) x)
          μ K l₀ D) →
      coldNativeUpperSparsePressureBound b (.hardSphere a) T S gain μ mass := by
  obtain ⟨l₀, C, u₀, hl₀, hl₁, hC, hu₀, hCount⟩ :=
    exists_staticFieldCutOneBodyDensity_attractive_hardSphere_coarse_le_of_comparisonAuxiliaryDefect hβ₁ hD
  obtain ⟨gain, hGain, mass, hMass, hPressure⟩ :=
    exists_warmNativeUpperSparsePressureBound_of_coarse hζ hζ₁ hM hC hβ₀
  refine ⟨l₀, u₀, gain, mass, hl₀, hl₁, hu₀, hGain, hMass, ?_⟩
  intro b a T K μ hK H u huSmall huMesh huRange hβ hPeriod hβNative hSide huK hμ hμK hSectors hSupport
    m n N hm hMesh V hV hValid S R r hR hrK hAux
  refine hPressure b (.hardSphere a) T hK hβ hPeriod hSide a.property huK hμ hμK hSectors hSupport
    hm hMesh V hV hValid hR hrK ?_
  intro hS
  obtain ⟨coarse, hCoarse, hLo, hHi, hAux⟩ := hAux hS
  refine ⟨coarse, hCoarse, hLo, hHi, ?_⟩
  let : NeZero coarse := ⟨hCoarse.ne'⟩
  let z (i : S) := torusMeshCenter b.side i.val
  let f (x : Torus b.side) := (gain / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
  have hr : 0 < r := mul_pos (by positivity) (zero_lt_one.trans_le ((le_max_left _ _).trans hR))
  have hf : Continuous f := (continuous_sparseTorusEnvelopeReal_cold b.side r z).const_mul _
  have hg : 0 ≤ gain / r ^ 2 := div_nonneg hGain.le (sq_nonneg _)
  have hf₀ (x : Torus b.side) : 0 ≤ f x :=
    mul_nonneg hg (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).1
  have hfC (x : Torus b.side) : f x ≤ (gain / r ^ 2) * (Fintype.card S : ℝ) :=
    mul_le_mul_of_nonneg_left (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).2 hg
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a) T := by
    have hSame : b.withParticles b.particles = b := by cases b; rfl
    simpa only [hSame] using hSectors b.particles le_rfl
  have huScale : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  intro j cells _
  exact hCount b a H T hf.measurable (Filter.Eventually.of_forall fun _ ↦ hf.continuousAt) hf₀ hfC
    μ hZ (fun j _ ↦ hSupport j) rfl a.property huSmall huMesh huRange le_rfl
    hβNative hK hLo hHi huScale hAux j cells


set_option maxHeartbeats 2600000 in
-- The bounded-repulsion auxiliary uses the original form and includes the plateau pair energy.
theorem exists_warmNativeBoundedUpperSparsePressureBound_of_auxiliary
    (profile : ℝ → ℝ) (hMeas : Measurable profile) (hNonneg : ∀ r, 0 ≤ profile r)
    {C₀ R₀ : ℝ} (hBound : ∀ r, ‖profile r‖ ≤ C₀) (hSupp : ∀ r, R₀ < r → profile r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, profile (positionDisplacementNorm x))
    {ζ M D β₀ β₁ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) :
    ∃ l₀ u₀ gain mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < u₀ ∧ 0 < gain ∧ 0 ≤ mass ∧
      ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature) {K u μ : ℝ} (hK : 1 ≤ K),
      let H := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
      0 < u → u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u * R₀ ≤ l₀ / 4 →
      β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 → β₁ ≤ T.val⁻¹ / rescaledKineticCoefficient → 4 * K < b.side.val →
      u * K ^ 2 = 1 → 0 ≤ μ → μ * K ^ 2 ≤ M →
      LocalTorusComparisonProfile (.bounded a) profile u R₀ →
      (∀ j : Fin (b.particles + 1),
        canonicalFreeEnergy b (.bounded a) T - μ * ((b.particles : ℝ) - j.val) ≤
          canonicalFreeEnergy (b.withParticles j) (.bounded a) T) →
      ∀ {m n N : ℕ} (_hm : 0 < m) (_hMesh : m = n * N)
        (V : Finset GoodSiteWitness.Position),
      BalancedPeriodicSites n N (4 * K / torusMeshWidth b.side m) ζ V →
      ∀ hValid : ∀ w ∈ V, ∀ j, w j < m,
      let S := subperiodWitnessSites V hValid
      let R := torusMeshWidth b.side m
      let r := (Real.pi / 2) * R
      max 1 β₀⁻¹ ≤ R → r ≤ K →
      (∀ (_ : S.Nonempty), ∃ coarse : ℕ, 0 < coarse ∧
        K ≤ torusMeshWidth b.side coarse ∧ torusMeshWidth b.side coarse ≤ 2 * K ∧
        boundedColdNativeAuxiliaryDefectBound b a H T coarse
          (fun x ↦ (gain / r ^ 2) *
            sparseTorusEnvelopeReal b.side r (fun i : S ↦ torusMeshCenter b.side i.val) x)
          μ u K l₀ D) →
      coldNativeUpperSparsePressureBound b (.bounded a) T S gain μ mass := by
  obtain ⟨l₀, C, u₀, hl₀, hl₁, hC, hu₀, hCount⟩ :=
    exists_staticFieldCutOneBodyDensity_bounded_coarse_le_of_auxiliaryDefect
      profile hMeas hNonneg hBound hSupp hPos hβ₁ hD
  obtain ⟨gain, hGain, mass, hMass, hPressure⟩ :=
    exists_warmNativeUpperSparsePressureBound_of_coarse hζ hζ₁ hM hC hβ₀
  refine ⟨l₀, u₀, gain, mass, hl₀, hl₁, hu₀, hGain, hMass, ?_⟩
  intro b a T K u μ hK H hu huSmall huMesh huRange hβ hPeriod hβNative hSide huK hμ hμK hProfile hSupport
    m n N hm hMesh V hV hValid S R r hR hrK hAux
  have hSectors (j : ℕ) (_ : j ≤ b.particles) :
      0 < interactionPartitionFunction (b.withParticles j) (.bounded a) T :=
    boundedPartitionFunction_pos (b.withParticles j) a T
  refine hPressure b (.bounded a) T hK hβ hPeriod hSide hu huK hμ hμK hSectors hSupport
    hm hMesh V hV hValid hR hrK ?_
  intro hS
  obtain ⟨coarse, hCoarse, hLo, hHi, hAux⟩ := hAux hS
  refine ⟨coarse, hCoarse, hLo, hHi, ?_⟩
  let : NeZero coarse := ⟨hCoarse.ne'⟩
  let z (i : S) := torusMeshCenter b.side i.val
  let f (x : Torus b.side) := (gain / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
  have hr : 0 < r := mul_pos (by positivity) (zero_lt_one.trans_le ((le_max_left _ _).trans hR))
  have hf : Continuous f := (continuous_sparseTorusEnvelopeReal_cold b.side r z).const_mul _
  have hg : 0 ≤ gain / r ^ 2 := div_nonneg hGain.le (sq_nonneg _)
  have hf₀ (x : Torus b.side) : 0 ≤ f x :=
    mul_nonneg hg (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).1
  have hfC (x : Torus b.side) : f x ≤ (gain / r ^ 2) * (Fintype.card S : ℝ) :=
    mul_le_mul_of_nonneg_left (sparseTorusEnvelopeReal_mem_Icc b.side hr z x).2 hg
  have huScale : u * K ^ 3 = K := by rw [pow_succ, ← mul_assoc, huK, one_mul]
  intro j cells _
  exact hCount b a H T hf.measurable (Filter.Eventually.of_forall fun _ ↦ hf.continuousAt) hf₀ hfC
    1 (Or.inl rfl) μ hSupport rfl hu huSmall huMesh huRange
    hβNative hK hLo hHi huScale hProfile hAux j cells


set_option maxHeartbeats 2600000 in
private theorem exists_warmNativeUpperSparsePressureBound_densityDilation_of_auxiliary
    (v : Interaction) {ζ M D β₀ β₁ : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hM : 0 ≤ M) (hD : 0 ≤ D) (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) :
    ∃ l₀ uSmall gain mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < uSmall ∧ 0 < gain ∧ 0 ≤ mass ∧
      ∀ {ρ : ℝ} (hρ : 0 < ρ) (b : Box) (T : Temperature) {K μ : ℝ},
      let w := v.densityDilation hρ
      let u := w.scatteringLength
      u ≤ uSmall → 1 ≤ K → β₀ ≤ T.val⁻¹ → T.val⁻¹ ≤ K ^ 2 →
      β₁ ≤ T.val⁻¹ / rescaledKineticCoefficient → 4 * K < b.side.val →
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
      max 1 β₀⁻¹ ≤ R → (Real.pi / 2) * R ≤ K →
      ColdRoundedWitnessNativeAuxiliary D l₀ gain b w T K μ S →
      coldNativeUpperSparsePressureBound b w T S gain μ mass := by
  cases v with
  | hardSphere a =>
    obtain ⟨l₀, u₀, gain, mass, hl₀, hl₁, hu₀, hGain, hMass, hPressure⟩ :=
      exists_warmNativeHardSphereUpperSparsePressureBound_of_comparisonAuxiliary hζ hζ₁ hM hD hβ₀ hβ₁
    let uSmall := min u₀ (min ((l₀ / 2) ^ 2) (l₀ / 2))
    have huSmall : 0 < uSmall := lt_min hu₀ (lt_min (by positivity) (half_pos hl₀))
    refine ⟨l₀, uSmall, gain, mass, hl₀, hl₁, huSmall, hGain, hMass, ?_⟩
    intro ρ hρ b T K μ w u hu hK hβ hPeriod hβ' hSide huK hμ hμK hZ hSupport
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
    refine hPressure b a' T hK hu₀' huMesh huRange hβ hPeriod hβ' hSide huK hμ hμK hZ hSupport
      hm hMesh V hV hValid hR hrK ?_
    simpa only [ColdRoundedWitnessNativeAuxiliary, max_eq_right hK, Interaction.scatteringLength] using hAux
  | bounded a =>
    obtain ⟨p, C, R₀, hp, hp₀, hC, hSupp, hPos, hProfile⟩ :=
      exists_boundedDensityDilation_scatteringLengthProfile a
    obtain ⟨l₀, u₀, gain, mass, hl₀, hl₁, hu₀, hGain, hMass, hPressure⟩ :=
      exists_warmNativeBoundedUpperSparsePressureBound_of_auxiliary
        p hp hp₀ hC hSupp hPos hζ hζ₁ hM hD hβ₀ hβ₁
    let uSmall := min u₀ (min ((l₀ / 2) ^ 2) (l₀ / (4 * (|R₀| + 1))))
    have huSmall : 0 < uSmall := lt_min hu₀ (lt_min (by positivity) (by positivity))
    refine ⟨l₀, uSmall, gain, mass, hl₀, hl₁, huSmall, hGain, hMass, ?_⟩
    intro ρ hρ b T K μ w u hu hK hβ hPeriod hβ' hSide huK hμ hμK _ hSupport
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
    refine hPressure b a' T (u := a'.scatteringLength) hK huPos hu₀' huMesh huRange hβ hPeriod hβ' hSide huK hμ hμK hp' hSupport
      hm hMesh V hV hValid hR hrK ?_
    simpa only [ColdRoundedWitnessNativeAuxiliary, max_eq_right hK, Interaction.scatteringLength] using hAux

set_option maxHeartbeats 2600000 in
/-- The native auxiliary defect and plateau readout imply the enlarged
attractive pressure on the actual rounded witnesses for every strictly
positive subcritical reduced-temperature limit, in either interaction. -/
theorem exists_ordered_warmNativeUpperSparsePressureBound_of_auxiliary
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D) (coarseMultiplier : ℝ := 4) :
    ∃ l₀ gain mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 < gain ∧ 0 ≤ mass ∧
      (EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessNativeAuxiliary D l₀ gain) coarseMultiplier →
        EventuallyColdRoundedWitnesses v ρ T hρ base ζ
          (fun b v' τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b v' τ S gain μ mass) coarseMultiplier) := by
  let c := rescaledKineticCoefficient
  let M := 108 / c
  have hc : 0 < c := rescaledKineticCoefficient_pos
  have hM : 0 ≤ M := div_nonneg (by norm_num) hc.le
  let β := (idealTemperature 1 * θ)⁻¹
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  let β₀ := β / 2
  let β₁ := β₀ / c
  have hβ₀ : 0 < β₀ := half_pos hβ
  have hβ₁ : 0 < β₁ := div_pos hβ₀ hc
  obtain ⟨l₀, uSmall, gain, mass, hl₀, hl₁, huSmall, hGain, hMass, hPressure⟩ :=
    exists_warmNativeUpperSparsePressureBound_densityDilation_of_auxiliary v hζ hζ₁ hM hD hβ₀ hβ₁
  refine ⟨l₀, gain, mass, hl₀, hl₁, hGain, hMass, ?_⟩
  intro hAux
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPeriod := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).1
  have hPeriodLo := hPeriod.eventually_const_lt (half_lt_self hβ)
  have hPeriodHi := hPeriod.eventually_lt_const (by linarith only [hβ] : β < 2 * β)
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀
    hθ.le hθ₁ hWarm
  have hu₀ : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  unfold EventuallyColdRoundedWitnesses at hAux ⊢
  filter_upwards [hAux, eventually_ge_atTop (max 1 β₀⁻¹)] with nominal hnAux hNominal
  filter_upwards [hnAux, hPart, hFree, hu₀.eventually_lt_const huSmall,
    hPeriodLo, hPeriodHi, hK.eventually_ge_atTop (Real.sqrt (2 * β)),
    hK.eventually_ge_atTop (1 : ℝ), hK.eventually_ge_atTop ((Real.pi / 2) * ((base : ℝ) * nominal))]
    with i hiAux hiPart hiFree hiU hiβLo hiβHi hiRoot hiK hiScale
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
  have hiβLo' : β₀ ≤ τ.val⁻¹ := hiβLo.le
  have hβ' : β₁ ≤ τ.val⁻¹ / c := div_le_div_of_nonneg_right hiβLo' hc.le
  have hPeriodBound : τ.val⁻¹ ≤ K ^ 2 := hiβHi.le.trans
    (by simpa only [Real.sq_sqrt (by positivity : 0 ≤ 2 * β)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hiRoot 2)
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
  exact hPressure (hρ i) b τ hiU.le hiK hiβLo' hPeriodBound hβ' hbSide huK hμ hμK
    hZ hSupp (mesh.siteCount_pos hBase) hMesh V hV hValid (hNominal.trans hRound.1) hR (hbAux mesh V hV hValid)


end
end BoseEinstein
