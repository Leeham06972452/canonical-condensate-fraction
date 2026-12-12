import BoseEinstein.WarmTransportRoundedRemovalRatio
import BoseEinstein.WarmTransportCanonicalDiameterCostReal
import BoseEinstein.WarmTransportRoundedFreeSegmentDiameter

/-! The whole-period warm diameter loss on the actual rounded mesh. -/

namespace BoseEinstein

open Filter MeasureTheory Set MarkedSegment
open scoped ENNReal Topology Classical

noncomputable section

/-- Uniform diameter cost in every positive-volume terminal region. -/
def RoundedWarmDiameterCostAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) (base : ℕ) (nominal t₀ budget : ℝ) : Prop :=
  ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal b.side.val),
    let r := torusMeshWidth b.side mesh.siteCount
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let R := t₀ ^ (1 / 4 : ℝ) * r / 2
    ∀ {A : Set (Torus b.side)}, MeasurableSet A → 0 < (volume : Measure (Torus b.side)).real A →
      warmTransportCanonicalTerminalDiameterCost b v τ k A R ≤ budget

set_option maxHeartbeats 2000000 in
/-- The exact one-window canonical excision estimate and the Gaussian
free segment estimate give the full rounded warm diameter cost. -/
theorem exists_eventually_roundedWarmDiameterCost_of_excision
    (hCanonical : ∀ (b : Box) (v : Interaction) (T : Temperature) (k : ℕ),
      halfPieces k ≤ b.particles → ∀ {A : Set (Torus b.side)}, MeasurableSet A → ∀ (R : ℝ),
      0 < interactionPartitionFunction b v T →
      0 < interactionPartitionFunction (b.withParticles (b.particles - halfPieces k)) v T →
      let B := b.withParticles (b.particles - halfPieces k)
      let ν := (volume : Measure (Torus b.side))
      let α : Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
      (∑ i : Fin b.particles, canonicalLoopMeasure b v T
        {p | i ∈ canonicalTerminalLargeDiameterLabels b T A (halfPieces k) k R p}) ≤
        (ENNReal.ofReal (interactionPartitionFunction B v T) / ENNReal.ofReal (interactionPartitionFunction b v T)) *
          ((B.particles : ℝ≥0∞) / ν univ) *
            ∫⁻ e, wholePeriodMarkPinnedChainMass b.side T k A R α e ∂EndpointVolume ⟨1, b.side⟩)
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hbase : 1 < base) :
    ∃ (c C : ℝ), 0 < c ∧ 0 ≤ C ∧ ∀ {t₀ : ℝ}, 0 < t₀ →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
        RoundedWarmDiameterCostAt (scaledBox (hρ i) b) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          base nominal t₀ (C * Real.exp (-c / Real.sqrt t₀)) := by
  obtain ⟨c, C, hc, hC, hFree⟩ := exists_lintegral_roundedWarmMarkPinnedChainMass_le
  refine ⟨c, 4 * C.toReal, hc, by positivity, ?_⟩
  intro t₀ ht₀
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  let βMin := β₀ / 2
  let βMax := 2 * β₀
  let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let W (i : ℕ) := v.densityDilation (hρ i)
  let G := Real.exp (-c / Real.sqrt t₀)
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβMin : 0 < βMin := by dsimp only [βMin]; positivity
  have hβMin' : βMin < β₀ := by dsimp only [βMin]; linarith only [hβ₀]
  have hβMax : β₀ < βMax := by dsimp only [βMax]; linarith only [hβ₀]
  have hLimit : Tendsto β atTop (𝓝 β₀) :=
    (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have hBase : 0 < base := zero_lt_one.trans hbase
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (βMax / t₀)]
    with nominal hNom hNomLarge
  have hNom₀ : 0 < nominal := zero_lt_one.trans_le hNom
  let RMax := (base : ℝ) * nominal
  let pMax := halfPieces ⌊t₀ * RMax ^ 2 / βMin⌋₊
  have hRatio := eventually_roundedWarmRemovalRatio v ρ T hρ hρ₀ hθ hθ₁ hWarm hbase
    ht₀ hNom₀ (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [hRatio, hLimit.eventually_const_lt hβMin', hLimit.eventually_lt_const hβMax]
    with i hRatio hβ hβ'
  have hDens := (tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  have hSides := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  have hPart : ∀ᶠ b in thermodynamic (ρ i), pMax ≤ (scaledBox (hρ i) b).particles := by
    filter_upwards [hDens.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
      tendsto_atTop.1 hSides (2 * (pMax : ℝ) + 1)] with box hD hL
    let b := scaledBox (hρ i) box
    change 2 * (pMax : ℝ) + 1 ≤ b.side.val at hL
    have hL₁ : 1 ≤ b.side.val := by linarith only [hL, Nat.cast_nonneg (α := ℝ) pMax]
    have hVolume : b.side.val ≤ b.volume := by
      change b.side.val ≤ b.side.val ^ 3
      have hSq : 1 ≤ b.side.val ^ 2 := one_le_pow₀ hL₁
      nlinarith only [mul_le_mul_of_nonneg_left hSq b.side.property.le]
    have hCount : (1 / 2 : ℝ) * b.volume ≤ (b.particles : ℝ) :=
      (le_div_iff₀ b.volume_pos).mp hD.le
    have hp : (pMax : ℝ) ≤ b.particles := by linarith only [hCount, hL, hVolume]
    exact_mod_cast hp
  filter_upwards [hRatio, hDens.eventually_lt_const (by norm_num : (1 : ℝ) < 2), hPart]
    with box hRatio hDensity hN
  let b := scaledBox (hρ i) box
  intro L mesh r k R A hA hVol
  have hr : r ∈ Ico nominal RMax := by
    change torusMeshWidth b.side mesh.siteCount ∈ Ico nominal RMax
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem
  have hr₀ := hNom₀.trans_le hr.1
  have hK : halfPieces k ≤ pMax := by
    have hT : k ≤ ⌊t₀ * RMax ^ 2 / βMin⌋₊ := by
      apply Nat.floor_mono
      exact (div_le_div_of_nonneg_left (mul_nonneg ht₀.le (sq_nonneg r)) hβMin hβ.le).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr₀.le hr.2.le 2) ht₀.le) hβMin.le)
    dsimp only [pMax, halfPieces]
    omega
  have hP : halfPieces k ≤ b.particles := hK.trans hN
  obtain ⟨hBath, hFull, hRatio⟩ := hRatio L mesh hP
  let B := b.withParticles (b.particles - halfPieces k)
  let ν := (volume : Measure (Torus b.side))
  let α : Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  have hβr : β i ≤ t₀ * r ^ 2 := by
    have hNom' : βMax ≤ t₀ * nominal := by
      simpa only [mul_comm nominal t₀] using (div_le_iff₀ ht₀).1 hNomLarge
    have hrSq : nominal ≤ r ^ 2 := hr.1.trans (by
      nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr (hNom.trans hr.1))])
    exact hβ'.le.trans (hNom'.trans (mul_le_mul_of_nonneg_left hrSq ht₀.le))
  have hMass := hFree (hρ i) (T i) ht₀ hr₀ hβr b.side hA α
  change (∫⁻ e, wholePeriodMarkPinnedChainMass b.side (τ i) k A R α e ∂EndpointVolume ⟨1, b.side⟩) ≤
    (unitInterval.toNNReal α : ℝ≥0∞) * ν A * (C * ENNReal.ofReal G) at hMass
  have hOne : (unitInterval.toNNReal α : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal α]
    exact ENNReal.ofReal_one
  rw [hOne, one_mul] at hMass
  have hBound := (hCanonical b (W i) (τ i) k hP hA R hFull hBath).trans
    (mul_le_mul' le_rfl hMass)
  have hReal := warmTransportCanonicalTerminalDiameterCost_le_of_ennreal b (W i) (τ i) k hFull hBath
    A hVol R (C * ENNReal.ofReal G) (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top) hBound
  have hRatio₂ : interactionPartitionFunction B (W i) (τ i) / interactionPartitionFunction b (W i) (τ i) ≤ 2 :=
    hRatio.trans_eq (by norm_num)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hReal
  refine hReal.trans ?_
  have hDens₀ : 0 ≤ b.density := div_nonneg (Nat.cast_nonneg _) b.volume_pos.le
  have hProd : interactionPartitionFunction B (W i) (τ i) / interactionPartitionFunction b (W i) (τ i) *
      b.density ≤ 2 * 2 :=
    (mul_le_mul_of_nonneg_right hRatio₂ hDens₀).trans
      (mul_le_mul_of_nonneg_left hDensity.le (by norm_num))
  calc
    _ ≤ 2 * 2 * (C.toReal * G) :=
      mul_le_mul_of_nonneg_right hProd
        (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    _ = _ := by dsimp only [G]; ring

end
end BoseEinstein
