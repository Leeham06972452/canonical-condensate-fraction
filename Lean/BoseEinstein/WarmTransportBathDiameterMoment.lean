import BoseEinstein.WarmTransportBathCenteredSegment
import BoseEinstein.WarmTransportFreeSegmentDiameter
import BoseEinstein.WarmTransportBathKernelSum

/-! The canonical one-segment diameter first moment with its sector ratio. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment
open scoped ENNReal Classical

noncomputable section

open private canonicalWholePeriodMarkPieceWeight_eq_ae from BoseEinstein.CanonicalWholePeriodMarkDiameterTail
open private measurableSet_canonicalTerminalLongLabel from BoseEinstein.CanonicalTerminalLongMarkMass

/-- Mark every admissible center to read the unmarked first moment. -/
def warmTransportFullRecording : Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩

@[simp] theorem warmTransportFullRecording_toNNReal : (unitInterval.toNNReal warmTransportFullRecording : ℝ≥0∞) = 1 := by
  rfl

set_option maxHeartbeats 1200000 in
/-- A bad centered diameter mark on an actual long closing cycle costs
the physical bath-to-full partition ratio, bath density, and the integrated
free segment mass. The deleted segment has exactly `halfPieces k` legs. -/
theorem sum_canonicalTerminalLargeDiameter_measure_le_bath (b : Box) (v : Interaction) (T : Temperature)
    (k : ℕ) (hN : halfPieces k ≤ b.particles) {A : Set (Torus b.side)} (hA : MeasurableSet A) (R : ℝ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - halfPieces k)) v T) :
    let m := halfPieces k
    let B := b.withParticles (b.particles - m)
    let ν := (volume : Measure (Torus b.side))
    (∑ i : Fin b.particles, canonicalLoopMeasure b v T
      {p | i ∈ canonicalTerminalLargeDiameterLabels b T A m k R p}) ≤
      (ENNReal.ofReal (interactionPartitionFunction B v T) / ENNReal.ofReal (interactionPartitionFunction b v T)) *
        ((B.particles : ℝ≥0∞) / ν univ) * ∫⁻ x, ∫⁻ y, wholePeriodCenteredPinMass b.side T k A R warmTransportFullRecording x y := by
  intro m B ν
  let t := T.val⁻¹ / 2
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let Y := ENNReal.ofReal (interactionPartitionFunction B v T)
  let Nf := (b.particles.factorial : ℝ≥0∞)
  let Bf := (B.particles.factorial : ℝ≥0∞)
  let Df := (b.particles.descFactorial m : ℝ≥0∞)
  let D := (B.particles : ℝ≥0∞) / ν univ
  let P := Equiv.Perm (Fin b.particles)
  let L := {q : P × Fin b.particles // m < rootedCycleLength q.1 q.2}
  let S := WholePeriodOpenSegment b.particles m
  let E (i : Fin b.particles) : Set (CanonicalLoopSample b) := {p | i ∈ canonicalTerminalLargeDiameterLabels b T A m k R p}
  let W (σ : P) := fixedPermutationLoopMeasure b v t σ
  let V (σ : P) (i : Fin b.particles) (q : LoopPathSample b) :=
    wholePeriodMarkPieceWeight b.side k A R warmTransportFullRecording (canonicalWholePeriodMarkPieces b T k i (σ, q))
  let g := wholePeriodCenteredPinMass b.side T k A R warmTransportFullRecording
  let G (j : Fin B.particles) (τ : Equiv.Perm (Fin B.particles)) := ∫⁻ x, ∫⁻ y,
    openRootDensity B v t j τ y x * g x y
  have hg := measurable_wholePeriodCenteredPinMass b.side T k hA R warmTransportFullRecording
  have hE (i : Fin b.particles) : MeasurableSet (E i) := by
    simpa only [E, canonicalTerminalLargeDiameterLabels, Finset.mem_filter, ofPred_and] using
      (measurableSet_canonicalTerminalLongLabel b hA m i).inter (measurableSet_canonicalWholePeriodDiameterFail b T k R i)
  have hPair (σ : P) : Measurable (fun q : LoopPathSample b ↦ (σ, q)) := measurable_const.prodMk measurable_id
  have hNfnz : Nf ≠ 0 := by dsimp [Nf]; positivity
  have hNfinv : Nf⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top b.particles.factorial)
  have hZinv : (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ ≠ 0 := by
    rw [← ENNReal.ofReal_inv_of_pos hZ]
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZ)).ne'
  have hCoeff : ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) = Nf⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hAE (σ : P) : ∀ᵐ q ∂W σ, ∀ i : Fin b.particles, V σ i q =
      if canonicalPhaseZeroPosition b i (σ, q) ∈ A ∧ canonicalWholePeriodDiameterFail b T k R i (σ, q) then 1 else 0 := by
    have h := canonicalWholePeriodMarkPieceWeight_eq_ae b v T k A R warmTransportFullRecording
    simp only [warmTransportFullRecording_toNNReal, canonicalLoopMeasure, permutationLoopMeasure, hCoeff,
      Measure.ae_ennreal_smul_measure_eq hZinv, Measure.ae_ennreal_smul_measure_eq hNfinv,
      ae_finsetSum_measure_iff] at h
    have hp : MeasurePreserving (fun q : LoopPathSample b ↦ (σ, q)) (W σ)
        ((W σ).map (fun q : LoopPathSample b ↦ (σ, q))) := ⟨hPair σ, rfl⟩
    exact hp.quasiMeasurePreserving.ae (h σ (Finset.mem_univ _))
  have hEvent (σ : P) (i : Fin b.particles) : W σ ((fun q : LoopPathSample b ↦ (σ, q)) ⁻¹' E i) =
      if m < rootedCycleLength σ i then (∫⁻ q, V σ i q ∂W σ) else 0 := by
    let U := (fun q : LoopPathSample b ↦ (σ, q)) ⁻¹' E i
    have hU : MeasurableSet U := hPair σ (hE i)
    have hU_iff (q : LoopPathSample b) : q ∈ U ↔
        (canonicalPhaseZeroPosition b i (σ, q) ∈ A ∧ m < rootedCycleLength σ i) ∧
          canonicalWholePeriodDiameterFail b T k R i (σ, q) := by
      change i ∈ canonicalTerminalLargeDiameterLabels b T A m k R (σ, q) ↔ _
      simp only [canonicalTerminalLargeDiameterLabels, canonicalTerminalLongLabels, Finset.mem_filter,
        Finset.mem_univ, true_and]
    change W σ U = _
    have hUIntegral : (∫⁻ q, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂W σ) = W σ U := by
      rw [lintegral_indicator_const hU, one_mul]
    rw [← hUIntegral]
    by_cases hi : m < rootedCycleLength σ i
    · rw [ite_eq_left hi]
      apply lintegral_congr_ae
      filter_upwards [hAE σ] with q hq
      change U.indicator (fun _ ↦ (1 : ℝ≥0∞)) q = V σ i q
      rw [hq i]
      simp only [indicator_apply, hU_iff, hi, and_true]
    · rw [ite_eq_right hi]
      have hEmpty : U = ∅ := by
        ext q
        simp only [hU_iff, hi, and_false, false_and, notMem_empty]
      simp [hEmpty]
  have hCanonical (i : Fin b.particles) : canonicalLoopMeasure b v T (E i) = Z⁻¹ * Nf⁻¹ *
      ∑ σ : P, if m < rootedCycleLength σ i then (∫⁻ q, V σ i q ∂W σ) else 0 := by
    rw [canonicalLoopMeasure, permutationLoopMeasure, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, hCoeff, ← mul_assoc, Measure.finsetSum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [Measure.map_apply (hPair σ) (hE i)]
    exact hEvent σ i
  have hCentered : (∑ i : Fin b.particles, ∑ σ : P,
       if m < rootedCycleLength σ i then (∫⁻ q, V σ i q ∂W σ) else 0) =
       ∑ p : L, ∫⁻ q, V p.val.1 p.val.2 q ∂W p.val.1 := by
    let F (q : P × Fin b.particles) := ∫⁻ z, V q.1 q.2 z ∂W q.1
    let H (q : P × Fin b.particles) := m < rootedCycleLength q.1 q.2
    change (∑ i : Fin b.particles, ∑ σ : P, if H (σ, i) then F (σ, i) else 0) = ∑ p : L, F p.val
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun q ↦ if H q then F q else 0)]
    have hUniv : (Finset.univ : Finset L) = (Finset.univ : Finset (P × Fin b.particles)).subtype H := by
      ext; simp
    rw [show (∑ p : L, F p.val) = ∑ q ∈ Finset.univ.filter H, F q from by
      rw [hUniv, Finset.sum_subtype_eq_sum_filter], Finset.sum_filter]
  have hm : 0 < m := by unfold m halfPieces; omega
  let I (p : L) := centeredOpenSegment p.val.1 k p.val.2 p.property
  have hSum : (∑ p : L, ∫⁻ q, V p.val.1 p.val.2 q ∂W p.val.1) ≤ Df * ∑ j, ∑ τ, G j τ := by
    calc
      _ ≤ ∑ p : S, G (p.encoding hm).2.1 (p.encoding hm).2.2 :=
        Finset.sum_le_sum_of_injOn I centeredOpenSegment_injective.injOn (Finset.subset_univ _)
          (fun p _ ↦ lintegral_fixedPermutationLoopMeasure_centeredMark_le_openBath b v T p.val.1 k p.val.2
            p.property hA R warmTransportFullRecording) (fun _ _ _ ↦ bot_le)
      _ ≤ _ := WholePeriodOpenSegment.sum_le_bath hm _ G (fun _ ↦ le_rfl)
  have hFac : Bf * Df = Nf := by
    change ((b.particles - halfPieces k).factorial : ℝ≥0∞) *
      (b.particles.descFactorial (halfPieces k) : ℝ≥0∞) = (b.particles.factorial : ℝ≥0∞)
    exact_mod_cast Nat.factorial_mul_descFactorial hN
  have hScale : Z⁻¹ * Nf⁻¹ * Df * (Bf * Y * D) = Y / Z * D := by
    rw [show Z⁻¹ * Nf⁻¹ * Df * (Bf * Y * D) = (Nf⁻¹ * (Bf * Df)) * (Y * Z⁻¹ * D) by ac_rfl,
      hFac, ENNReal.inv_mul_cancel hNfnz (ENNReal.natCast_ne_top _), one_mul, div_eq_mul_inv]
  change (∑ i, canonicalLoopMeasure b v T (E i)) ≤ Y / Z * D * ∫⁻ x, ∫⁻ y, g x y
  simp_rw [hCanonical]
  rw [← Finset.mul_sum, hCentered]
  calc
    _ ≤ Z⁻¹ * Nf⁻¹ * (Df * ∑ j, ∑ τ, G j τ) := mul_le_mul' le_rfl hSum
    _ ≤ Z⁻¹ * Nf⁻¹ * (Df * (Bf * Y * D * ∫⁻ x, ∫⁻ y, g x y)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (sum_openBath_integrated_mark_le B v T hBath hg))
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hScale]

end
end BoseEinstein
