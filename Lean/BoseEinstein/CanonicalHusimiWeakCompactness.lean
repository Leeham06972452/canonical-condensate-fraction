import BoseEinstein.CanonicalHusimiLowFieldKinetic
import BoseEinstein.HusimiWeylRadial
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak compactness of the physical low-field Husimi laws -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal Topology
open private norm_husimiFieldPhase from BoseEinstein.HusimiWeylRadial

noncomputable section

/-- The full complex low-field measurement as a probability measure with
the topology of weak convergence. -/
def SectorSpectralTrial.husimiLowFieldProbability {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (S T : Finset Mode) : ProbabilityMeasure ℂ :=
  ⟨s.husimiLowFieldMeasure S T, inferInstance⟩

private theorem tight_of_secondMoment_bound {ι : Type*} (P : ι → ProbabilityMeasure ℂ) (C : ℝ)
    (h₀ : 0 ≤ C) (h₂ : ∀ n, Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (P n : Measure ℂ))
    (hBound : ∀ n, (∫ z : ℂ, ‖z‖ ^ 2 ∂(P n : Measure ℂ)) ≤ C) :
    IsTightMeasureSet ((fun p : ProbabilityMeasure ℂ ↦ (p : Measure ℂ)) '' range P) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases hTop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ hTop ▸ le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hTop
  let R := C / ε.toReal + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (div_nonneg h₀ he.le) one_pos
  let K := {z : ℂ | ‖z‖ ^ 2 ≤ R}
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) (Real.sqrt R)).of_isClosed_subset
      (isClosed_le (continuous_norm.pow 2) continuous_const)
    intro z hz
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Real.le_sqrt (norm_nonneg _) hR.le).mpr hz)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  have hMeas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)) := (continuous_norm.pow 2).measurable.ennreal_ofReal
  have hKsub : Kᶜ ⊆ {z | ENNReal.ofReal R ≤ ENNReal.ofReal (‖z‖ ^ 2)} :=
    fun z hz ↦ ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_not_ge hz))
  have hUpper := (mul_le_mul_right (measure_mono (μ := (P n : Measure ℂ)) hKsub) (ENNReal.ofReal R)).trans
    (mul_meas_ge_le_lintegral hMeas (ENNReal.ofReal R))
  rw [← ofReal_integral_eq_lintegral_ofReal (h₂ n) (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hUpper
  have hC : C ≤ R * ε.toReal := by
    unfold R
    rw [add_mul, div_mul_cancel₀ _ he.ne', one_mul]
    exact le_add_of_nonneg_right he.le
  have hRε : ENNReal.ofReal C ≤ ENNReal.ofReal R * ε := by
    rw [← ENNReal.ofReal_toReal hTop, ← ENNReal.ofReal_mul hR.le]
    exact ENNReal.ofReal_le_ofReal hC
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top).mp
  simpa only [mul_comm] using hUpper.trans ((ENNReal.ofReal_le_ofReal (hBound n)).trans hRε)

/-- A common second moment bounds the moments of all weak cluster laws.
This uses the positive continuous square norm in the Portmanteau inequality. -/
theorem exists_weak_subsequence_of_secondMoment_bound (P : ℕ → ProbabilityMeasure ℂ) (C : ℝ)
    (h₀ : 0 ≤ C) (h₂ : ∀ n, Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (P n : Measure ℂ))
    (hBound : ∀ n, (∫ z : ℂ, ‖z‖ ^ 2 ∂(P n : Measure ℂ)) ≤ C) :
    ∃ (Q : ProbabilityMeasure ℂ) (a : ℕ → ℕ), StrictMono a ∧ Tendsto (P ∘ a) atTop (𝓝 Q) ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (Q : Measure ℂ) := by
  have hCompact : IsCompact (closure (range P)) :=
    isCompact_closure_of_isTightMeasureSet (tight_of_secondMoment_bound P C h₀ h₂ hBound)
  obtain ⟨Q, _, a, ha, hConv⟩ := hCompact.isSeqCompact.subseq_of_frequently_in
    (Frequently.of_forall fun n ↦ subset_closure (mem_range_self n))
  have hLow : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(Q : Measure ℂ)) ≤ ENNReal.ofReal C := by
    have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μ := (Q : Measure ℂ)) (μs := fun n ↦ (P (a n) : Measure ℂ)) (f := fun z ↦ ‖z‖ ^ 2)
      (continuous_norm.pow 2) (fun _ ↦ sq_nonneg _) (fun G hG ↦
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hConv hG)
    refine h.trans (liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩ (fun c hc ↦ ?_))
    obtain ⟨n, hn⟩ := hc.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (h₂ (a n)) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hBound (a n))
  refine ⟨Q, a, ha, hConv, (continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hLow.trans_lt ENNReal.ofReal_lt_top

/-- A second-moment bound gives a weak limit along any ultrafilter,
including refinements of the successive thermodynamic and dilute limits. -/
theorem exists_weak_ultrafilterLimit_of_secondMoment_bound {ι : Type*} (U : Ultrafilter ι)
    (P : ι → ProbabilityMeasure ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hI : ∀ i, Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (P i : Measure ℂ))
    (hBound : ∀ᶠ i in (U : Filter ι), (∫ z : ℂ, ‖z‖ ^ 2 ∂(P i : Measure ℂ)) ≤ C) :
    ∃ Q : ProbabilityMeasure ℂ, Tendsto P (U : Filter ι) (𝓝 Q) ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (Q : Measure ℂ) := by
  let S : Set ι := {i | (∫ z : ℂ, ‖z‖ ^ 2 ∂(P i : Measure ℂ)) ≤ C}
  let P' (i : S) := P i.val
  have hCompact : IsCompact (closure (range P')) := isCompact_closure_of_isTightMeasureSet
    (tight_of_secondMoment_bound P' C hC (fun i ↦ hI i.val) (fun i ↦ i.property))
  have hMem : closure (range P') ∈ U.map P :=
    hBound.mono fun i hi ↦ subset_closure (mem_range_self (⟨i, hi⟩ : S))
  obtain ⟨Q, _, hQ⟩ := hCompact.ultrafilter_le_nhds' (U.map P) hMem
  have hConv : Tendsto P (U : Filter ι) (𝓝 Q) := hQ
  let f (n : ℕ) (z : ℂ) := min (‖z‖ ^ 2) (n : ℝ)
  have hf (n : ℕ) : Continuous (f n) := (continuous_norm.pow 2).min continuous_const
  have hf₀ (n : ℕ) (z : ℂ) : 0 ≤ f n z := le_min (sq_nonneg _) (Nat.cast_nonneg _)
  have hTruncated (n : ℕ) : (∫⁻ z, ENNReal.ofReal (f n z) ∂(Q : Measure ℂ)) ≤ ENNReal.ofReal C := by
    let g : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.mkOfBound ⟨f n, hf n⟩ n (fun z w ↦ by
      change dist (f n z) (f n w) ≤ n
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [hf₀ n z, min_le_right (‖w‖ ^ 2) (n : ℝ)],
        by linarith only [hf₀ n w, min_le_right (‖z‖ ^ 2) (n : ℝ)]⟩)
    have hInt (M : ProbabilityMeasure ℂ) : Integrable (f n) (M : Measure ℂ) := g.integrable (μ := (M : Measure ℂ))
    have hLimit : Tendsto (fun i ↦ ∫ z, f n z ∂(P i : Measure ℂ)) (U : Filter ι)
        (𝓝 (∫ z, f n z ∂(Q : Measure ℂ))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hConv g
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt Q) (Eventually.of_forall (hf₀ n))]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto hLimit (hBound.mono fun i hi ↦
      (integral_mono (hInt (P i)) (hI i) (fun z ↦ min_le_left _ _)).trans hi))
  have hLow : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(Q : Measure ℂ)) ≤ ENNReal.ofReal C := by
    have hSup (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ⨆ n, ENNReal.ofReal (f n z) := by
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖ ^ 2)
      calc
        _ = ENNReal.ofReal (f n z) := by rw [show f n z = ‖z‖ ^ 2 from min_eq_left hn.le]
        _ ≤ _ := le_iSup (fun k : ℕ ↦ ENNReal.ofReal (f k z)) n
    simp_rw [hSup]
    rw [lintegral_iSup (fun n ↦ (hf n).measurable.ennreal_ofReal)
      (fun n m hnm z ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hnm)))]
    exact iSup_le hTruncated
  refine ⟨Q, hConv, (continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hLow.trans_lt ENNReal.ofReal_lt_top

/-- Identification of the weak limits of all ultrafilter refinements gives
weak convergence in the original ordered filter. -/
theorem tendsto_of_unique_weak_ultrafilterLimit_of_secondMoment_bound {ι : Type*} {F : Filter ι}
    (P : ι → ProbabilityMeasure ℂ) (Q : ProbabilityMeasure ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hI : ∀ i, Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (P i : Measure ℂ))
    (hBound : ∀ᶠ i in F, (∫ z : ℂ, ‖z‖ ^ 2 ∂(P i : Measure ℂ)) ≤ C)
    (hUnique : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ F → ∀ R : ProbabilityMeasure ℂ,
      Tendsto P (U : Filter ι) (𝓝 R) → Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (R : Measure ℂ) → R = Q) :
    Tendsto P F (𝓝 Q) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hUF ↦ ?_
  obtain ⟨R, hR, hIR⟩ := exists_weak_ultrafilterLimit_of_secondMoment_bound U P C hC hI
    (hBound.filter_mono hUF)
  rwa [hUnique U hUF R hR hIR] at hR

theorem SectorSpectralTrial.exists_husimiLowField_weak_subsequence
    {b : ℕ → Box} {v : ℕ → Interaction} (s : ∀ n, SectorSpectralTrial (b n) (v n))
    (S T : ℕ → Finset Mode) (C : ℝ) (h₀ : 0 ≤ C)
    (hBound : ∀ n, (∫ z : ℂ, ‖z‖ ^ 2 ∂(s n).husimiLowFieldMeasure (S n) (T n)) ≤ C) :
    ∃ (Q : ProbabilityMeasure ℂ) (a : ℕ → ℕ), StrictMono a ∧
      Tendsto (fun n ↦ (s (a n)).husimiLowFieldProbability (S (a n)) (T (a n))) atTop (𝓝 Q) ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (Q : Measure ℂ) :=
  exists_weak_subsequence_of_secondMoment_bound (fun n ↦ (s n).husimiLowFieldProbability (S n) (T n)) C h₀
    (fun n ↦ (s n).integrable_husimiLowField_norm_sq (S n) (T n)) hBound

/-- The exact low-field second moment stays bounded as the box grows and
the momentum cutoff shrinks, for arbitrary filters of physical boxes. -/
theorem eventually_husimiLowField_norm_sq_le_of_density_and_cutoff
    {ι : Type*} {F : Filter ι} {b : ι → Box} {v : ι → Interaction} (s : ∀ i, SectorSpectralTrial (b i) (v i))
    (hStat : ∀ᶠ i in F, (s i).selectedHusimiWaveStationary)
    {ρ : ℝ} (hρ : ∀ᶠ i in F, (b i).density ≤ ρ)
    (hL : Tendsto (fun i ↦ (b i).side.val) F atTop)
    {r : ι → ℝ} (hr : Tendsto r F (𝓝 0)) (T : ι → Finset Mode) :
    ∀ᶠ i in F, (∫ z : ℂ, ‖z‖ ^ 2 ∂(s i).husimiLowFieldMeasure (weylLowModes (b i).side (r i)) (T i)) ≤ ρ + 1 := by
  let L (i : ι) := (b i).side
  have hMesh : Tendsto (fun i ↦ thermalMomentumMesh (L i)) F (𝓝 0) := by
    simpa only [thermalMomentumMesh, div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hL).const_mul (2 * Real.pi)
  have hNoise : Tendsto (fun i ↦ (5 * max (r i) (thermalMomentumMesh (L i)) / (2 * Real.pi)) ^ 3) F (𝓝 0) := by
    simpa only [max_self, mul_zero, zero_div, zero_pow (by decide : (3 : ℕ) ≠ 0)] using
      (((hr.max hMesh).const_mul 5).div_const (2 * Real.pi)).pow 3
  filter_upwards [hStat, hρ, hNoise.eventually_lt_const one_pos] with i hi hρi hN
  let S := weylLowModes (L i) (r i)
  have h := (s i).integral_husimiLowField_norm_sq_le hi S (T i)
  rw [add_div] at h
  exact h.trans (add_le_add hρi ((weylLowModes_card_div_volume_le (L i) (r i)).trans hN.le))

/-- The actual growing boxes have tight low-field laws when the particle
density is bounded and the momentum threshold shrinks. -/
theorem exists_husimiLowField_weak_subsequence_of_density_and_cutoff
    {b : ℕ → Box} {v : ℕ → Interaction} (s : ∀ n, SectorSpectralTrial (b n) (v n))
    (hStat : ∀ᶠ n in atTop, (s n).selectedHusimiWaveStationary)
    {ρ : ℝ} (hρ : ∀ᶠ n in atTop, (b n).density ≤ ρ)
    (hL : Tendsto (fun n ↦ (b n).side.val) atTop atTop)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (T : ℕ → Finset Mode) :
    let S (n : ℕ) := weylLowModes (b n).side (r n)
    ∃ (Q : ProbabilityMeasure ℂ) (a : ℕ → ℕ), StrictMono a ∧
      Tendsto (fun n ↦ (s (a n)).husimiLowFieldProbability (S (a n)) (T (a n))) atTop (𝓝 Q) ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (Q : Measure ℂ) := by
  intro S
  let F (n : ℕ) := ∫ z : ℂ, ‖z‖ ^ 2 ∂(s n).husimiLowFieldMeasure (S n) (T n)
  have hF₀ (n : ℕ) : 0 ≤ F n := integral_nonneg fun _ ↦ sq_nonneg _
  have hBound : ∀ᶠ n in atTop, F n ≤ ρ + 1 :=
    eventually_husimiLowField_norm_sq_le_of_density_and_cutoff s hStat hρ hL hr T
  obtain ⟨N, hN⟩ := eventually_atTop.mp hBound
  let C := max (ρ + 1) (∑ n ∈ Finset.range N, F n)
  refine SectorSpectralTrial.exists_husimiLowField_weak_subsequence s S T C
    ((Finset.sum_nonneg fun n _ ↦ hF₀ n).trans (le_max_right _ _)) ?_
  intro n
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left _ _)
  · exact (Finset.single_le_sum (fun k _ ↦ hF₀ k) (Finset.mem_range.mpr (lt_of_not_ge hn))).trans
      (le_max_right _ _)

/-- Rotation invariance survives weak convergence of the measured low field. -/
theorem measure_map_rotation_eq_of_husimi_weak_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {b : ι → Box} {v : ι → Interaction} (s : ∀ i, SectorSpectralTrial (b i) (v i))
    (S T : ι → Finset Mode) {Q : ProbabilityMeasure ℂ}
    (h : Tendsto (fun i ↦ (s i).husimiLowFieldProbability (S i) (T i)) l (𝓝 Q)) (u : Circle) :
    (Q : Measure ℂ).map ((u : ℂ) * ·) = Q := by
  let P (i : ι) := (s i).husimiLowFieldProbability (S i) (T i)
  let F (z : ℂ) := (u : ℂ) * z
  have hF : Continuous F := continuous_const.mul continuous_id
  have hEq (i : ι) : ProbabilityMeasure.map (P i) F = P i := by
    apply Subtype.ext
    exact (s i).husimiLowFieldMeasure_map_rotate (S i) (T i) (Circle.norm_coe u)
  have hMap := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp h
  have hT : Tendsto P l (𝓝 (ProbabilityMeasure.map Q F)) :=
    hMap.congr' (Eventually.of_forall hEq)
  exact congrArg (fun P' : ProbabilityMeasure ℂ ↦ (P' : Measure ℂ)) (tendsto_nhds_unique hT h)

theorem tendsto_integral_husimiFieldPhase_of_weak {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure ℂ} {Q : ProbabilityMeasure ℂ} (h : Tendsto P l (𝓝 Q)) (a : ℂ) :
    Tendsto (fun i ↦ ∫ z, husimiFieldPhase a z ∂(P i : Measure ℂ)) l
      (𝓝 (∫ z, husimiFieldPhase a z ∂(Q : Measure ℂ))) := by
  have hCont : Continuous (husimiFieldPhase a) := by unfold husimiFieldPhase; fun_prop
  let c : BoundedContinuousFunction ℂ ℂ := BoundedContinuousFunction.mkOfBound ⟨husimiFieldPhase a, hCont⟩ 2
    (fun z w ↦ by
      change dist (husimiFieldPhase a z) (husimiFieldPhase a w) ≤ 2
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_husimiFieldPhase, norm_husimiFieldPhase]; norm_num))
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h c

end
end BoseEinstein
