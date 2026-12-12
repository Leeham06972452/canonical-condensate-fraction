import BoseEinstein.ColdNativePressureFromCoarse
import BoseEinstein.ColdNativeShortageComposition

/-! # The ordered cold reductions on the native rounded witnesses -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere GoodSiteWitness GoodSiteRouting
open scoped Topology

noncomputable section

/-- An estimate on all balanced witnesses in the nominal-mesh, density,
and thermodynamic limits, in that order. The coarse side can grow by a
fixed factor while the sparse radius remains four healing lengths. -/
def EventuallyColdRoundedWitnesses (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature)
    (hρ : ∀ i, 0 < ρ i) (base : ℕ) (ζ : ℝ)
    (P : (b : Box) → Interaction → Temperature → ℝ → ℝ →
      {m : ℕ} → Finset (Child m) → Prop) (coarseMultiplier : ℝ := 4) : Prop :=
  ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
    let b := scaledBox (hρ i) box
    let w := v.densityDilation (hρ i)
    let τ := densityDilationTemperature (hρ i) (T i)
    let K := densityDilationHealingLength v (hρ i)
    let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
    ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
      let m := mesh.siteCount
      let R := torusMeshWidth b.side m
      let n := base ^ mesh.coarseLevel
      let L := base ^ mesh.fineLevel
      ∀ (V : Finset GoodSiteWitness.Position), BalancedPeriodicSites n L (4 * K / R) ζ V →
      ∀ hValid : ∀ x ∈ V, ∀ j, x j < m,
      P b w τ K μ (subperiodWitnessSites V hValid)

/-- Coarse occupancy for the enlarged field of a single rounded witness.
The healing grid may be chosen for that witness. -/
def ColdRoundedWitnessCoarseOccupancy (D gain : ℝ) (b : Box) (w : Interaction)
    (τ : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := (Real.pi / 2) * torusMeshWidth b.side m
  ∀ (_ : S.Nonempty), ∃ coarse : ℕ, 0 < coarse ∧
    K ≤ torusMeshWidth b.side coarse ∧ torusMeshWidth b.side coarse ≤ 2 * K ∧
    ColdSparseCoarseOccupancy b w τ
      (fun x ↦ (gain / r ^ 2) *
        sparseTorusEnvelopeReal b.side r (fun i : S ↦ torusMeshCenter b.side i.val) x)
      μ w.scatteringLength D coarse S.card

set_option maxHeartbeats 2600000 in
/-- The coarse occupancy input on actual cold witnesses supplies their
ordered attractive pressure with all radius and sector conditions discharged. -/
theorem exists_ordered_coldNativeUpperSparsePressureBound_of_coarse
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D) (coarseMultiplier : ℝ := 4) :
    ∃ gain > (0 : ℝ), ∃ mass ≥ (0 : ℝ),
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (ColdRoundedWitnessCoarseOccupancy D gain) coarseMultiplier →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ
        (fun b w τ _ μ _ S ↦ coldNativeUpperSparsePressureBound b w τ S gain μ mass) coarseMultiplier := by
  let M := 108 / rescaledKineticCoefficient
  have hM : 0 ≤ M := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  obtain ⟨gain, hGain, mass, hMass, hPressure⟩ :=
    exists_coldNativeUpperSparsePressureBound_of_coarse hζ hζ₁ hM hD
  refine ⟨gain, hGain, mass, hMass, ?_⟩
  intro hCoarse
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hβ := tendsto_nativeInverseTemperature_atTop_of_reducedTemperature_zero ρ T hρ hCold
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀
    le_rfl zero_lt_one hCold
  unfold EventuallyColdRoundedWitnesses at hCoarse ⊢
  filter_upwards [hCoarse, eventually_ge_atTop (1 : ℝ)] with nominal hnCoarse hNominal
  filter_upwards [hnCoarse, hPart, hFree, hβ.eventually_ge_atTop (1 : ℝ),
    hK.eventually_ge_atTop (1 : ℝ),
    hK.eventually_ge_atTop ((Real.pi / 2) * ((base : ℝ) * nominal))]
    with i hiCoarse hiPart hiFree hiβ hiK hiScale
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiCoarse, hiPart, hiFree,
    hSide.eventually_gt_atTop (4 * densityDilationHealingLength v (hρ i))]
    with box hbCoarse hbPart hbFree hbSide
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
  exact hPressure b w τ hiK hiβ hbSide hu huK hμ hμK hZ hSupp (mesh.siteCount_pos hBase)
    hMesh V hV hValid (hNominal.trans hRound.1) hR (hbCoarse mesh V hV hValid)

/-- Once the ordered coarse occupancy and quarter-cell density inputs
hold, the existing cold endpoint reduction can use their common witnesses. -/
theorem belowCriticalColdSparsePressures_of_orderedCoarse
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0))
    {base : ℕ} (hBase : 0 < base) {ζ D : ℝ}
    (hζ : 0 ≤ ζ) (hζ₁ : ζ < 1) (hD : 0 ≤ D)
    {coarseMultiplier : ℝ}
    (hCoarse : ∀ gain > 0, EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (ColdRoundedWitnessCoarseOccupancy D gain) coarseMultiplier)
    {ε density : ℝ} (hε : 0 < ε) (hDensity : 0 < density)
    (hQuarter : EventuallyColdRoundedWitnesses v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ sparseProbeQuarterActiveDensity b w τ S ε μ density) coarseMultiplier) :
    BelowCriticalColdSparsePressures v ρ T hρ base ζ coarseMultiplier := by
  obtain ⟨gain, hGain, mass, hMass, hPressure⟩ :=
    exists_ordered_coldNativeUpperSparsePressureBound_of_coarse v ρ T hρ hρ₀ hCold hBase hζ hζ₁ hD coarseMultiplier
  refine ⟨gain, mass, ε, density, hGain, hMass, hε, hDensity, ?_⟩
  have h := hPressure (hCoarse gain hGain)
  filter_upwards [h, hQuarter] with nominal hnP hnQ
  filter_upwards [hnP, hnQ] with i hiP hiQ
  filter_upwards [hiP, hiQ] with box hbP hbQ
  intro b w τ K μ mesh m R n L V hV hValid
  exact ⟨hbP mesh V hV hValid, hbQ mesh V hV hValid⟩

end
end BoseEinstein
