import BoseEinstein.CanonicalShortProbePhysicalTimeMoment
import BoseEinstein.CanonicalWarmShortProbeThermalReturn

/-! The canonical short-cycle moment with a uniform thermal density and sparse probes. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

/-- The moment estimate for all sparse probe lists in a given box. The field
cap is in units of inverse squared probe radius and the clock cap controls
the product of the canonical removal slope and the squared healing length. -/
def CanonicalWarmShortProbeMomentBound (b : Box) (v : Interaction) (T : Temperature)
    (C : ℝ≥0∞) (ν κ density slope clockCap fieldCap thermal : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (z : I → Torus b.side)
    {D : Set (Torus b.side)}, MeasurableSet D →
    ∀ {r K : ℝ}, 0 < r → r ≤ K → 4 * K < b.side.val →
    SparseTorusGrowth b.side z r K C ν →
    (∀ x ∈ D, ∃ i, torusDistance b.side (z i) x ≤ κ * r) →
    slope * K ^ 2 ≤ clockCap →
    ∀ (Q : ℕ), (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2 →
    ∀ {field : ℝ}, 0 ≤ field → field * T.val * r ^ 2 ≤ fieldCap →
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
      Real.exp (field * (thermal * (density * (volume : Measure (Torus b.side)).real D)))

/-- The exact removal bound and sparse bridge estimate give a uniform
positive field cap for any fixed tolerance above the continuum thermal density. -/
theorem exists_eventually_canonicalWarmShortProbeMoment_of_support
    {ι σ : Type*} {f : Filter ι} (g : ι → Filter σ)
    (B : ι → σ → Box) (v : ι → Interaction) (T : ι → Temperature)
    (ρ μ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hμ : ∀ i, 0 < μ i)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) (κ : ℝ)
    {clockCap β₀ ε : ℝ} (hClockCap : 0 ≤ clockCap) (hβ₀ : 0 < β₀) (hε : 0 < ε)
    (hβ : Tendsto (fun i ↦ scaledInverseTemperature (ρ i) (T i)) f (𝓝 β₀))
    (hRate : Tendsto (fun i ↦ (T i).val⁻¹ * μ i) f (𝓝 0))
    (hSide : ∀ i, Tendsto (fun b ↦ (B i b).side.val ^ 2 * (T i).val) (g i) atTop)
    (hZ : ∀ᶠ i in f, ∀ᶠ b in g i, 0 < interactionPartitionFunction (B i b) (v i) (T i))
    (hSupport : ∀ᶠ i in f, ∀ᶠ b in g i, ∀ k ≤ (B i b).particles,
      canonicalFreeEnergy (B i b) (v i) (T i) - μ i * k ≤
        canonicalFreeEnergy ((B i b).withParticles ((B i b).particles - k)) (v i) (T i)) :
    ∃ fieldCap > 0, ∀ᶠ i in f, ∀ᶠ b in g i,
      CanonicalWarmShortProbeMomentBound (B i b) (v i) (T i) C ν κ (ρ i) (μ i) clockCap
        fieldCap (zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) + ε) := by
  let thermal := zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ))
  let budget := thermal + ε / 2
  have hThermal : 0 ≤ thermal := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ₀.le _)
  have hBudget : 0 < budget := by dsimp only [budget]; linarith
  let η := min (1 / 2) (ε / (4 * budget))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hCorrected : (1 + 2 * η) * budget ≤ thermal + ε := by
    have h : η * (4 * budget) ≤ ε :=
      (le_div_iff₀ (show 0 < 4 * budget by positivity)).1
        (min_le_right (1 / 2) (ε / (4 * budget)))
    dsimp only [budget] at h ⊢
    linarith only [h]
  obtain ⟨A, hAfin, hMoment⟩ := exists_sparseSites_shortCycleThermalMoment hC hν κ
  let fieldCap := η / (A.toReal + 1)
  have hDen : 0 < A.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  have hFieldCap : 0 < fieldCap := div_pos hη hDen
  have hSmall : A * ENNReal.ofReal fieldCap ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal hAfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have h := (div_mul_cancel₀ η hDen.ne' : fieldCap * (A.toReal + 1) = η)
    linarith only [h, hFieldCap]
  let rate (i : ι) := (T i).val⁻¹ * μ i
  let cutoff (i : ι) := ⌊4 * clockCap / rate i⌋₊
  have hRatePos (i : ι) : 0 < rate i := mul_pos (inv_pos.mpr (T i).property) (hμ i)
  have hCap : ∀ᶠ i in f, 0 ≤ rate i ∧ rate i * (cutoff i : ℝ) ≤ 4 * clockCap := by
    apply Eventually.of_forall
    intro i
    refine ⟨(hRatePos i).le, ?_⟩
    rw [mul_comm]
    apply (le_div_iff₀ (hRatePos i)).1
    exact Nat.floor_le (div_nonneg (by positivity) (hRatePos i).le)
  have hReturn := eventually_uniform_canonicalWarmShortProbeReturn_le g B T ρ hρ cutoff rate
    (show 0 ≤ 4 * clockCap by positivity) hβ₀ (half_pos hε) hβ hRate hCap hSide
  refine ⟨fieldCap, hFieldCap, ?_⟩
  filter_upwards [hReturn, hZ, hSupport] with i hRet hZi hSup
  filter_upwards [hRet, hZi, hSup] with b hRet hZb hSup
  intro I _ z D hD r K hr hrK hSideK hGrowth hCover hK Q hQ field hfield hField
  have hCutoff : Q ≤ cutoff i := by
    apply Nat.le_floor
    apply (le_div_iff₀ (hRatePos i)).2
    calc
      (Q : ℝ) * rate i = ((Q : ℝ) * (T i).val⁻¹) * μ i := by
        dsimp only [rate]
        rw [mul_assoc]
      _ ≤ (4 * K ^ 2) * μ i := mul_le_mul_of_nonneg_right hQ (hμ i).le
      _ ≤ 4 * clockCap := by linarith only [hK]
  have hReturn' := (div_le_iff₀ (hρ i)).1 (hRet Q hCutoff)
  rw [canonicalWarmShortProbeReturn_eq_sum] at hReturn'
  have hRatio := canonical_shortProbe_partitionRatio_of_support (B i b) (v i) (T i) hZb hSup
  have hMoment' := hMoment (B i b) (v i) (T i) hZb z hD hr hrK hSideK hGrowth hCover
    Q hfield hRatio hReturn' hη.le (min_le_left _ _)
    ((mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hField)).trans hSmall) hQ
  refine hMoment'.trans (Real.exp_le_exp.mpr ?_)
  let vol := (volume : Measure (Torus (B i b).side)).real D
  calc
    _ = field * (((1 + 2 * η) * budget) * (ρ i * vol)) := by dsimp only [vol, budget, thermal]; ring
    _ ≤ field * ((thermal + ε) * (ρ i * vol)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hCorrected (mul_nonneg (hρ i).le measureReal_nonneg)) hfield

end
end BoseEinstein
