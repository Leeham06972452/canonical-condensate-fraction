import BoseEinstein.FockSelectedHusimiPOVM
import BoseEinstein.FockModeEntropy

/-!
# The incident spectral law and measured cell weights on periodic Fock
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

variable {L : SideLength} {v : Interaction}

/-- Global physical spectral indices over all positive-weight particle sectors. -/
abbrev FockSpectralTrial.FullSpectralIndex (s : FockSpectralTrial L v) :=
  Σ n : {n : ℕ // 0 < s.numberWeight n}, (s.sector n.1 n.2).Index

/-- The actual canonical wave in its periodic Fock sector. -/
def FockSpectralTrial.fullSpectralVector (s : FockSpectralTrial L v) (i : s.FullSpectralIndex) :
    PeriodicBosonicFock L :=
  lp.single 2 i.1.1 (formEmbedding ⟨i.1.1, L⟩ v ((s.sector i.1.1 i.1.2).state i.2))

/-- Global eigenvalue of the number-diagonal physical trial. -/
def FockSpectralTrial.fullSpectralWeight (s : FockSpectralTrial L v) (i : s.FullSpectralIndex) : ℝ :=
  s.numberWeight i.1.1 * (s.sector i.1.1 i.1.2).weight i.2

theorem FockSpectralTrial.fullSpectralWeight_nonneg (s : FockSpectralTrial L v) (i : s.FullSpectralIndex) :
    0 ≤ s.fullSpectralWeight i :=
  mul_nonneg (s.numberWeight_nonneg _) ((s.sector i.1.1 i.1.2).weight_nonneg _)

private theorem numberWeight_hasSum_positive (s : FockSpectralTrial L v) :
    HasSum (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ s.numberWeight n) 1 := by
  have hKeep : Function.support s.numberWeight ⊆ range (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ n.1) := by
    intro n hn
    exact ⟨⟨n, lt_of_le_of_ne (s.numberWeight_nonneg n) (Ne.symm hn)⟩, rfl⟩
  have hs := s.numberWeight_sum.summable.subtype (fun n ↦ 0 < s.numberWeight n)
  exact ((Subtype.val_injective (p := fun n ↦ 0 < s.numberWeight n)).tsum_eq hKeep |>.trans
    s.numberWeight_sum.tsum_eq) ▸ hs.hasSum

theorem FockSpectralTrial.fullSpectralWeight_hasSum (s : FockSpectralTrial L v) :
    HasSum s.fullSpectralWeight 1 := by
  refine hasSum_sigma_of_nonneg_rows s.fullSpectralWeight_nonneg
    (fun n ↦ ?_) (numberWeight_hasSum_positive s)
  simpa only [FockSpectralTrial.fullSpectralWeight, mul_one] using
    ((s.sector n.1 n.2).weight_sum.mul_left (s.numberWeight n))

set_option maxHeartbeats 600000 in
theorem FockSpectralTrial.orthonormal_fullSpectralVector (s : FockSpectralTrial L v) :
    Orthonormal ℂ s.fullSpectralVector := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, i⟩ ⟨m, j⟩
  rw [FockSpectralTrial.fullSpectralVector, lp.inner_single_left]
  by_cases hn : n = m
  · subst m
    rw [FockSpectralTrial.fullSpectralVector, lp.single_apply_self]
    simpa only [Function.comp_apply, Sigma.mk.injEq, heq_eq_eq, true_and] using
      (orthonormal_iff_ite.mp ((s.sector n.1 n.2).orthonormal_state) i j)
  · have hnm : n.1 ≠ m.1 := fun h ↦ hn (Subtype.ext h)
    rw [FockSpectralTrial.fullSpectralVector, lp.single_apply_ne _ _ _ hnm, inner_zero_right,
      ite_eq_right (fun h ↦ hn (congrArg Sigma.fst h))]

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem coe_finiteSectorHusimiCell (b : Box) (S : Finset Mode)
    {D : (S → ℂ) → X} (x : X) (ψ : BosonicL2 b) :
    (∫⁻ z in D ⁻¹' {x}, selectedHusimiVectorDensity b S ψ z) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [lintegral_selectedHusimiVectorDensity b S ψ]; exact ENNReal.ofReal_ne_top)
    (lintegral_mono' Measure.restrict_le_self le_rfl)

private theorem SectorSpectralTrial.selectedHusimiMeasure_cell_eq
    {b : Box} (s : SectorSpectralTrial b v) (S : Finset Mode)
    {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    (s.selectedHusimiMeasure S).real (D ⁻¹' {x}) =
      ∑' i, s.weight i * (⟪formEmbedding b v (s.state i),
        selectedHusimiPartitionEffect b S hD x (formEmbedding b v (s.state i))⟫_ℂ).re := by
  let Q := D ⁻¹' {x}
  let ψ (i : s.Index) := formEmbedding b v (s.state i)
  let g (i : s.Index) := (∫⁻ z in Q, selectedHusimiVectorDensity b S (ψ i) z)
  let : Countable (Function.support s.weight) := s.weight_sum.summable.countable_support.to_subtype
  simp only [measureReal_def, SectorSpectralTrial.selectedHusimiMeasure,
    withDensity_apply _ (hD (measurableSet_singleton x))]
  change (∫⁻ z in Q, s.selectedHusimiDensity S z).toReal = _
  simp_rw [s.selectedHusimiDensity_eq_support]
  rw [lintegral_tsum (β := Function.support s.weight)
    (f := fun i z ↦ ENNReal.ofReal (s.weight i) * selectedHusimiVectorDensity b S (ψ i) z)
    (fun i ↦ (measurable_const.mul (measurable_selectedHusimiVectorDensity b S (ψ i))).aemeasurable)]
  simp_rw [lintegral_const_mul'' _ (measurable_selectedHusimiVectorDensity b S _).aemeasurable]
  change (∑' i : Function.support s.weight, ENNReal.ofReal (s.weight i) * g i).toReal = _
  have hCell (i : Function.support s.weight) : ENNReal.ofReal (s.weight i) * g i ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (coe_finiteSectorHusimiCell b S (D := D) x (ψ i))
  rw [ENNReal.tsum_toReal_eq hCell]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (s.weight_nonneg _), selectedHusimiPartitionEffect_probability]
  apply (Subtype.val_injective (p := fun i ↦ i ∈ Function.support s.weight)).tsum_eq
    (f := fun i : s.Index ↦ s.weight i * (g i).toReal)
  intro i hi
  exact ⟨⟨i, fun h ↦ hi (show s.weight i * (g i).toReal = 0 by rw [h, zero_mul])⟩, rfl⟩

open private summable_spectralPOVMWeight from BoseEinstein.CountableQuantumPOVM

set_option maxHeartbeats 1000000 in
/-- The probability of an actual Fock Husimi readout cell equals the
spectral expectation of the corresponding bounded effect. -/
theorem FockSpectralTrial.selectedHusimiMeasure_cell_eq_spectralPOVMWeight
    (s : FockSpectralTrial L v) (S : Finset Mode) {D : (S → ℂ) → X} (hD : Measurable D) (x : X) :
    (s.selectedHusimiMeasure S).real (D ⁻¹' {x}) =
      spectralPOVMWeight (fockSelectedHusimiPartitionEffect L S hD x) s.fullSpectralVector s.fullSpectralWeight := by
  let Q := D ⁻¹' {x}
  let A := fockSelectedHusimiPartitionEffect L S hD x
  let P (n : ℕ) := if h : 0 < s.numberWeight n then ENNReal.ofReal (s.numberWeight n) •
    (s.sector n h).selectedHusimiMeasure S else (0 : Measure (S → ℂ))
  have hPFin (n : ℕ) : P n Q ≠ ⊤ := by
    by_cases hn : 0 < s.numberWeight n
    · simp only [P, dite_eq_left hn, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · simp [P, hn]
  rw [measureReal_def, FockSpectralTrial.selectedHusimiMeasure, Measure.sum_apply _ (hD (measurableSet_singleton x))]
  change (∑' n, P n Q).toReal = _
  rw [ENNReal.tsum_toReal_eq hPFin]
  symm
  unfold spectralPOVMWeight
  have hSum := summable_spectralPOVMWeight A s.fullSpectralVector s.fullSpectralWeight
    s.fullSpectralWeight_nonneg s.fullSpectralWeight_hasSum.summable s.orthonormal_fullSpectralVector.norm_eq_one
  change (∑' i : s.FullSpectralIndex, s.fullSpectralWeight i * (⟪s.fullSpectralVector i, A (s.fullSpectralVector i)⟫_ℂ).re) = _
  rw [hSum.tsum_sigma']
  · have hPoint (n : {n : ℕ // 0 < s.numberWeight n}) :
        (∑' i : (s.sector n.1 n.2).Index, s.fullSpectralWeight ⟨n, i⟩ *
          (⟪s.fullSpectralVector ⟨n, i⟩, A (s.fullSpectralVector ⟨n, i⟩)⟫_ℂ).re) = (P n Q).toReal := by
      simp only [P, dite_eq_left n.2, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (s.numberWeight_nonneg _)]
      change _ = s.numberWeight n * ((s.sector n n.2).selectedHusimiMeasure S).real (D ⁻¹' {x})
      rw [(s.sector n n.2).selectedHusimiMeasure_cell_eq S hD x, ← tsum_mul_left]
      refine tsum_congr (fun i ↦ ?_)
      rw [FockSpectralTrial.fullSpectralWeight, mul_assoc]
      congr 2
      dsimp only [A]
      rw [FockSpectralTrial.fullSpectralVector, fockSelectedHusimiPartitionEffect_single,
        selectedHusimiPartitionEffect_probability]
    simp_rw [hPoint]
    apply (Subtype.val_injective (p := fun n ↦ 0 < s.numberWeight n)).tsum_eq
      (f := fun n : ℕ ↦ (P n Q).toReal)
    intro n hn
    have h : 0 < s.numberWeight n := by
      by_contra! h
      exact hn (by simp [P, not_lt_of_ge h])
    exact ⟨⟨n, h⟩, rfl⟩
  · intro n
    exact hSum.sigma_factor n

end
end BoseEinstein
