import BoseEinstein.CanonicalTerminalLongCycleMass
import BoseEinstein.CanonicalClosedTwoCutLaw

/-! # Eligible terminal marks under the independently marked canonical law -/

namespace BoseEinstein

open Classical MeasureTheory Set
open BoseEinstein.MarkedSegment
open private measurable_canonicalPhaseZeroPosition from BoseEinstein.CanonicalTerminalCountMean

noncomputable section

abbrev CanonicalMarkedLoopSample (b : Box) := CanonicalLoopSample b × (Fin b.particles → Bool)

/-- The physically marked candidates that pass the two-sided eligibility
test for the prescribed number of whole periods. -/
def canonicalTerminalEligibleCount (b : Box) (A : Set (Torus b.side)) (Q periods : ℕ)
    (p : CanonicalMarkedLoopSample b) : ℝ :=
  ∑ j ∈ canonicalTerminalLongLabels b A Q p.1,
    ({m | Eligible p.1.1 periods m j} : Set (Fin b.particles → Bool)).indicator 1 p.2

private theorem not_pow_apply_eq_of_lt_rootedCycleLength {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N)
    {k : ℕ} (hk₀ : 0 < k) (hk : k < rootedCycleLength σ i) : (σ ^ k) i ≠ i := by
  have hNonfixed : σ i ≠ i := by
    intro h
    have hLength : rootedCycleLength σ i = 1 := by simp [rootedCycleLength, rootedCycleWord, h]
    omega
  have hk' : k < (σ.toList i).length := by simpa only [rootedCycleLength, rootedCycleWord, ite_eq_right hNonfixed] using hk
  have h₀ := Equiv.Perm.length_toList_pos_of_mem_support σ i (Equiv.Perm.mem_support.mpr hNonfixed)
  intro h
  have hEq : (σ.toList i)[k] = (σ.toList i)[0] := by
    rw [Equiv.Perm.getElem_toList σ i k hk', Equiv.Perm.toList_getElem_zero σ i (Equiv.Perm.mem_support.mpr hNonfixed)]
    exact h
  exact hk₀.ne' ((Equiv.Perm.nodup_toList σ i).getElem_inj.mp hEq)

private theorem measurableSet_canonicalTerminalLongLabel (b : Box) {A : Set (Torus b.side)}
    (hA : MeasurableSet A) (Q : ℕ) (j : Fin b.particles) :
    MeasurableSet {p : CanonicalLoopSample b | j ∈ canonicalTerminalLongLabels b A Q p} := by
  have hSet : {p : CanonicalLoopSample b | j ∈ canonicalTerminalLongLabels b A Q p} =
      canonicalPhaseZeroPosition b j ⁻¹' A ∩ Prod.fst ⁻¹' {σ | Q < rootedCycleLength σ j} := by
    ext p
    simp [canonicalTerminalLongLabels]
  rw [hSet]
  exact (measurable_canonicalPhaseZeroPosition b j hA).inter (measurable_fst MeasurableSet.of_discrete)

private theorem measurable_canonicalTerminalEligibleCount (b : Box) {A : Set (Torus b.side)}
    (hA : MeasurableSet A) (Q periods : ℕ) : Measurable (canonicalTerminalEligibleCount b A Q periods) := by
  have hMeas (j : Fin b.particles) :
      Measurable (fun p : CanonicalMarkedLoopSample b ↦
        if j ∈ canonicalTerminalLongLabels b A Q p.1 ∧ Eligible p.1.1 periods p.2 j then (1 : ℝ) else 0) := by
    have hC : MeasurableSet {p : CanonicalMarkedLoopSample b | j ∈ canonicalTerminalLongLabels b A Q p.1} :=
      measurable_fst (measurableSet_canonicalTerminalLongLabel b hA Q j)
    have hE : MeasurableSet {p : CanonicalMarkedLoopSample b | Eligible p.1.1 periods p.2 j} :=
      (measurable_fst.fst.prodMk measurable_snd)
        (MeasurableSet.of_discrete (s := {q : Equiv.Perm (Fin b.particles) × (Fin b.particles → Bool) |
          Eligible q.1 periods q.2 j}))
    exact measurable_const.ite (hC.inter hE) measurable_const
  have hCount (p : CanonicalMarkedLoopSample b) : canonicalTerminalEligibleCount b A Q periods p =
      ∑ j, if j ∈ canonicalTerminalLongLabels b A Q p.1 ∧ Eligible p.1.1 periods p.2 j then (1 : ℝ) else 0 := by
    unfold canonicalTerminalEligibleCount
    rw [show canonicalTerminalLongLabels b A Q p.1 =
      Finset.univ.filter (fun j ↦ j ∈ canonicalTerminalLongLabels b A Q p.1) from by simp]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hC : j ∈ canonicalTerminalLongLabels b A Q p.1 <;>
      by_cases hE : Eligible p.1.1 periods p.2 j <;> simp [hC, hE, Set.indicator]
  rw [show canonicalTerminalEligibleCount b A Q periods = _ from funext hCount]
  exact Finset.measurable_fun_sum _ fun j _ ↦ hMeas j

private theorem measurable_canonicalTerminalMarkedCount (b : Box) {A : Set (Torus b.side)}
    (hA : MeasurableSet A) (Q : ℕ) : Measurable (fun p : CanonicalMarkedLoopSample b ↦
      terminalMarkedCount (canonicalTerminalLongLabels b A Q p.1) p.2) := by
  have hEq (p : CanonicalMarkedLoopSample b) : terminalMarkedCount (canonicalTerminalLongLabels b A Q p.1) p.2 =
      ∑ j, if j ∈ canonicalTerminalLongLabels b A Q p.1 then terminalMarkIndicator j p.2 else 0 := by
    unfold terminalMarkedCount
    rw [← Finset.sum_filter]
    congr 1
    simp
  simp_rw [hEq]
  apply Finset.measurable_fun_sum
  intro j _
  exact ((measurable_of_countable (terminalMarkIndicator j)).comp measurable_snd).ite
    (measurable_fst (measurableSet_canonicalTerminalLongLabel b hA Q j)) measurable_const

private theorem canonicalTerminalEligibleCount_le_marked (b : Box) (A : Set (Torus b.side))
    (Q periods : ℕ) (p : CanonicalMarkedLoopSample b) :
    canonicalTerminalEligibleCount b A Q periods p ≤ terminalMarkedCount (canonicalTerminalLongLabels b A Q p.1) p.2 := by
  apply Finset.sum_le_sum
  intro j _
  by_cases h : p.2 ∈ ({m | Eligible p.1.1 periods m j} : Set (Fin b.particles → Bool))
  · have hMark : p.2 j = true := (show Eligible p.1.1 periods p.2 j from h).1
    simp only [Set.indicator_of_mem h, Pi.one_apply, terminalMarkIndicator, hMark, ite_true, le_rfl]
  · rw [Set.indicator_of_notMem h]
    exact ite_nonneg zero_le_one le_rfl

/-- The physical eligible terminal count has the error of the actual
unmarked long count plus the Bernoulli fluctuation and eligibility loss.
The latter two terms use only the bulk particle density and cell volume. -/
theorem integral_abs_canonicalTerminalEligibleDensity_sub_le
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hVol : 0 < (volume : Measure (Torus b.side)).real A)
    {Q periods : ℕ} (hPeriods : periods ≤ Q) (α : Set.Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (e : ℝ) :
    let μ := canonicalLoopMeasure b v T
    let V := (volume : Measure (Torus b.side)).real A
    let ρ := (b.particles : ℝ) / b.volume
    (∫ p, |canonicalTerminalEligibleCount b A Q periods p / ((α : ℝ) * V) - e|
        ∂canonicalMarkedLoopMeasure b v T α) ≤
      (∫ p, |((canonicalTerminalLongLabels b A Q p).card : ℝ) / V - e| ∂μ) +
        Real.sqrt (ρ / ((α : ℝ) * V)) + 2 * (periods : ℝ) * (α : ℝ) * ρ := by
  intro μ V ρ
  let C := canonicalTerminalLongLabels b A Q
  let η := markLaw (ι := Fin b.particles) α
  let ν := μ.prod η
  let d := (α : ℝ) * V
  let L (p : CanonicalLoopSample b) := (C p).card / V
  let M (p : CanonicalMarkedLoopSample b) := terminalMarkedCount (C p.1) p.2 / d
  let E (p : CanonicalMarkedLoopSample b) := canonicalTerminalEligibleCount b A Q periods p / d
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  have hd : 0 < d := mul_pos hα hVol
  have hL : Integrable L μ := (canonicalTerminalLongLabels_integrable b hA Q μ).div_const _
  have hD : (∫ p, L p ∂μ) ≤ ρ := integral_canonicalTerminalLongDensity_le b v T hZ hA hVol Q
  have hFst : MeasurePreserving (Prod.fst : CanonicalMarkedLoopSample b → CanonicalLoopSample b) ν μ :=
    measurePreserving_fst
  have hLL : Integrable (L ∘ Prod.fst) ν := (hFst.integrable_comp hL.aestronglyMeasurable).mpr hL
  have hMMeas : Measurable M := (measurable_canonicalTerminalMarkedCount b hA Q).div_const _
  have hEMeas : Measurable E := (measurable_canonicalTerminalEligibleCount b hA Q periods).div_const _
  have hC₀ (p : CanonicalLoopSample b) : 0 ≤ L p := div_nonneg (Nat.cast_nonneg _) hVol.le
  have hCBound (p : CanonicalLoopSample b) : L p ≤ (b.particles : ℝ) / V := by
    apply div_le_div_of_nonneg_right _ hVol.le
    exact_mod_cast (Finset.card_le_univ (C p)).trans_eq (Fintype.card_fin b.particles)
  have hM₀ (p : CanonicalMarkedLoopSample b) : 0 ≤ M p := by
    apply div_nonneg _ hd.le
    exact Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  have hMBound (p : CanonicalMarkedLoopSample b) : M p ≤ (b.particles : ℝ) / d := by
    apply div_le_div_of_nonneg_right _ hd.le
    calc
      _ ≤ ∑ _j ∈ C p.1, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        unfold terminalMarkIndicator
        split <;> norm_num
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_univ (C p.1)).trans_eq (Fintype.card_fin b.particles)
  have hE₀ (p : CanonicalMarkedLoopSample b) : 0 ≤ E p := by
    apply div_nonneg _ hd.le
    exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p.2
  have hEM (p : CanonicalMarkedLoopSample b) : E p ≤ M p :=
    div_le_div_of_nonneg_right (canonicalTerminalEligibleCount_le_marked b A Q periods p) hd.le
  have hM : Integrable M ν := Integrable.of_bound hMMeas.aestronglyMeasurable _
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hM₀ p)]; exact hMBound p)
  have hE : Integrable E ν := hM.mono' hEMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hE₀ p)]; exact hEM p)
  have hSq : Integrable (fun p : CanonicalMarkedLoopSample b ↦ (M p - L p.1) ^ 2) ν := by
    have hDiff : Integrable (fun p : CanonicalMarkedLoopSample b ↦ M p - L p.1) ν := hM.sub hLL
    apply Integrable.of_bound (hDiff.aestronglyMeasurable.pow 2) (((b.particles : ℝ) / d + b.particles / V) ^ 2)
    filter_upwards with p
    change ‖(M p - L p.1) ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (hM₀ p)]; exact hMBound p)
      (by rw [abs_of_nonneg (hC₀ p.1)]; exact hCBound p.1))
  have hBin : (∫ p, |M p - L p.1| ∂ν) ≤ Real.sqrt (ρ / d) :=
    integral_abs_terminalMarkingError_le α hα C hVol (hM.sub hLL) hSq hL hD
  have hFix (p : CanonicalLoopSample b) :
      (∫ m, M (p, m) - E (p, m) ∂η) ≤ 2 * (periods : ℝ) * (α : ℝ) * L p := by
    have hLong (i) (hi : i ∈ C p) (k : ℕ) (hk : 0 < k) (hkP : k ≤ periods) : (p.1 ^ k) i ≠ i := by
      have hi' := (Finset.mem_filter.mp hi).2.2
      exact not_pow_apply_eq_of_lt_rootedCycleLength p.1 i hk ((hkP.trans hPeriods).trans_lt hi')
    have hEq (m : Fin b.particles → Bool) :
        M (p, m) - E (p, m) = (∑ i ∈ C p, (terminalMarkIndicator i m -
          ({m | Eligible p.1 periods m i} : Set (Fin b.particles → Bool)).indicator (fun _ ↦ (1 : ℝ)) m)) / d := by
      unfold M E terminalMarkedCount canonicalTerminalEligibleCount
      rw [Finset.sum_sub_distrib, sub_div]
      rfl
    refine (integral_congr_ae (Filter.Eventually.of_forall hEq)).trans_le ?_
    rw [integral_div]
    calc
      _ ≤ 2 * (periods : ℝ) * (α : ℝ) ^ 2 * (C p).card / d :=
        div_le_div_of_nonneg_right (integral_terminalEligibilityLoss_le α p.1 periods (C p) hLong) hd.le
      _ = _ := by dsimp only [d, L]; field_simp
  have hLoss : (∫ p, M p - E p ∂ν) ≤ 2 * (periods : ℝ) * (α : ℝ) * ρ := by
    have hInt : Integrable (fun p ↦ M p - E p) ν := hM.sub hE
    rw [integral_prod _ hInt]
    calc
      _ ≤ ∫ p, (2 * (periods : ℝ) * (α : ℝ)) * L p ∂μ :=
        integral_mono hInt.integral_prod_left (hL.const_mul _) hFix
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hD (by positivity)
  have hLE : Integrable (fun p : CanonicalMarkedLoopSample b ↦ |L p.1 - e|) ν :=
    (hLL.sub (integrable_const e)).abs
  have hMLE : Integrable (fun p : CanonicalMarkedLoopSample b ↦ |M p - L p.1|) ν := (hM.sub hLL).abs
  have hME : Integrable (fun p : CanonicalMarkedLoopSample b ↦ M p - E p) ν := hM.sub hE
  change (∫ p, |E p - e| ∂ν) ≤ (∫ p, |L p - e| ∂μ) + Real.sqrt (ρ / d) + _
  calc
    _ ≤ ∫ p, |L p.1 - e| + |M p - L p.1| + (M p - E p) ∂ν := by
      apply integral_mono (hE.sub (integrable_const e)).abs ((hLE.add hMLE).add hME)
      intro p
      change |E p - e| ≤ |L p.1 - e| + |M p - L p.1| + (M p - E p)
      have h := abs_sub_le (E p) (M p) e
      rw [abs_of_nonpos (sub_nonpos.mpr (hEM p)), neg_sub] at h
      linarith only [h, abs_sub_le (M p) (L p.1) e]
    _ = (∫ p, |L p - e| ∂μ) + (∫ p, |M p - L p.1| ∂ν) + ∫ p, M p - E p ∂ν := by
      have hAdd := integral_add (hLE.add hMLE) hME
      simp only [Pi.add_apply] at hAdd
      rw [hAdd, integral_add hLE hMLE, integral_prod _ hLE]
      simp only [integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add (add_le_add le_rfl hBin) hLoss

end
end BoseEinstein
