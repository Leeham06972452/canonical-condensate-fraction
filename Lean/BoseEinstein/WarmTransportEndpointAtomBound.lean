import BoseEinstein.WarmTransportAcceptedMeasure
import BoseEinstein.CanonicalDeletionTerminalCube
import BoseEinstein.MarkedSegmentCutBuffers

/-! A unit-probability terminal hit and the rounded marking scale bound every endpoint atom. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped Classical

noncomputable section

variable {I X : Type*} [DecidableEq I] [MeasurableSpace X] {μ : Measure X}

/-- A normalized unary's terminal probability is at most one. The actual
terminal intensity lower bound therefore controls every label atom. -/
theorem deletionEndpointLabelProbability_le_of_unitMass (labels : Finset I) (U : Set X) (f : I → X → ℝ)
    {α δ r c : ℝ} (hc : 0 < c) (hr : 0 < r) (hδ : 0 < δ) (hScale : c * r ≤ α * μ.real U)
    (hf : ∀ i ∈ labels, Integrable (f i) μ)
    (hNonneg : ∀ i ∈ labels, ∀ᵐ x ∂μ, 0 ≤ f i x)
    (hUnit : ∀ i ∈ labels, (∫ x, f i x ∂μ) = 1)
    (hL : δ / 2 ≤ deletionEndpointIntensity (μ := μ) labels U α f) (i : I) :
    deletionEndpointLabelProbability (μ := μ) labels U f i ≤ (2 / (δ * c)) / r := by
  have hD := (mul_pos hc hr).trans_le hScale
  have hLower := (le_div_iff₀ hD).mp hL
  have hD' : 0 < δ / 2 * (α * μ.real U) := mul_pos (half_pos hδ) hD
  have hMass : 0 < ∑ j ∈ labels, ∫ x in U, f j x ∂μ := hD'.trans_le hLower
  by_cases hi : i ∈ labels
  · have hHit : (∫ x in U, f i x ∂μ) ≤ 1 := by
      rw [← hUnit i hi]
      exact setIntegral_le_integral (hf i hi) (hNonneg i hi)
    rw [deletionEndpointLabelProbability, ite_eq_left hi]
    calc
      _ ≤ 1 / (∑ j ∈ labels, ∫ x in U, f j x ∂μ) := div_le_div_of_nonneg_right hHit hMass.le
      _ ≤ 1 / ((δ / 2) * (c * r)) := one_div_le_one_div_of_le (by positivity)
        ((mul_le_mul_of_nonneg_left hScale (half_pos hδ).le).trans hLower)
      _ = _ := by field_simp
  · rw [deletionEndpointLabelProbability, ite_eq_right hi]
    positivity

variable {L : SideLength} {m n : ℕ}

set_option maxHeartbeats 900000 in
/-- The odd whole-period marking rate and the rounded terminal volume
provide the inverse-mesh-width cap for actual weighted endpoint sampling. -/
theorem warmTransportRoundedEndpointLabelProbability_le (hm : 0 < m) (hn : 0 < n)
    (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n) {w : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1 / 2)
    {t₀ β βMin η δ : ℝ} (ht : 0 < t₀) (hβMin : 0 < βMin) (hβ : βMin ≤ β)
    (hη : 0 < η) (hδ : 0 < δ) (hr : 1 ≤ torusMeshWidth L m)
    (hWidth : (t₀ ^ 2 * torusMeshWidth L m / 4) ^ 3 ≤ torusTerminalCubeWidth L m n w ^ 3)
    (labels : Finset I) (f : I → Torus L → ℝ)
    (hf : ∀ i ∈ labels, Integrable (f i)) (hNonneg : ∀ i ∈ labels, ∀ᵐ x, 0 ≤ f i x)
    (hUnit : ∀ i ∈ labels, (∫ x, f i x) = 1) (i : I) :
    let r := torusMeshWidth L m
    let α := η / (halfPieces ⌊t₀ * r ^ 2 / β⌋₊ : ℝ)
    let U := torusTerminalCube L site w cell
    let c := η / (2 * t₀ / βMin + 1) * (t₀ ^ 2 / 4) ^ 3
    δ / 2 ≤ deletionEndpointIntensity (μ := volume) labels U α f →
      deletionEndpointLabelProbability (μ := volume) labels U f i ≤ (2 / (δ * c)) / r := by
  intro r α U c hL
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let P := halfPieces ⌊t₀ * r ^ 2 / β⌋₊
  let D := 2 * t₀ / βMin + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < (P : ℝ) := by dsimp [P, halfPieces]; positivity
  have hβ₀ := hβMin.trans_le hβ
  have hFloor : (⌊t₀ * r ^ 2 / β⌋₊ : ℝ) ≤ t₀ * r ^ 2 / β := Nat.floor_le (by positivity)
  have hInv := div_le_div_of_nonneg_left (by positivity : 0 ≤ t₀ * r ^ 2) hβMin hβ
  have hR : 1 ≤ r ^ 2 := by nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r + 1 by positivity)]
  have hExpand : 2 * (t₀ * r ^ 2 / βMin) = (2 * t₀ / βMin) * r ^ 2 := by ring
  have hPUpper : (P : ℝ) ≤ D * r ^ 2 := by
    dsimp only [P, halfPieces, D]
    push_cast
    calc
      _ ≤ 2 * (t₀ * r ^ 2 / βMin) + 1 := by linarith only [hFloor, hInv]
      _ ≤ (2 * t₀ / βMin + 1) * r ^ 2 := by linarith only [hR, hExpand]
  have hVol : (volume : Measure (Torus L)).real U = torusTerminalCubeWidth L m n w ^ 3 := by
    rw [Measure.real_def, volume_torusTerminalCube L hm hn site cell hw hw₁,
      ENNReal.toReal_ofReal (by linarith only [hWidth, (show 0 ≤ (t₀ ^ 2 * r / 4) ^ 3 by positivity)])]
  have hScale : c * r ≤ α * (volume : Measure (Torus L)).real U := by
    have hRate : η / (D * r ^ 2) ≤ α := div_le_div_of_nonneg_left hη.le hP hPUpper
    have hWidth₀ : 0 ≤ (t₀ ^ 2 * r / 4) ^ 3 := by positivity
    calc
      _ = (η / (D * r ^ 2)) * (t₀ ^ 2 * r / 4) ^ 3 := by
        change η / D * (t₀ ^ 2 / 4) ^ 3 * r = _
        field_simp
      _ ≤ _ := by rw [hVol]; exact mul_le_mul hRate hWidth hWidth₀ (div_nonneg hη.le hP.le)
  exact deletionEndpointLabelProbability_le_of_unitMass labels U f (by dsimp [c]; positivity) hr₀ hδ hScale
    hf hNonneg hUnit hL i

end
end BoseEinstein
