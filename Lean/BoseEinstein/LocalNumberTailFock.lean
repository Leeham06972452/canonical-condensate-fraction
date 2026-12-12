import BoseEinstein.LocalNumberTail
import BoseEinstein.SpectralObservableExpectation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Local particle-number tails in a Fock spectral trial
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

noncomputable section

/-- The local number-tail mean in the physical position law of a particle sector. -/
def SectorSpectralTrial.localNumberTailMean {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (Q : Set (Torus b.side)) (M : ℕ) : ℝ :=
  ∑' i, s.weight i * ∫ X, numberTail M (localNumber Q X) * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2

/-- The position number-tail mean after mixing over all particle sectors. -/
def FockSpectralTrial.localNumberTailMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (Q : Set (Torus L)) (M : ℕ) : ℝ :=
  ∑' n, s.weightedSectorObservable (fun _ t ↦ t.localNumberTailMean Q M) n

private theorem numberTail_mono_count (M : ℕ) : Monotone (numberTail M) := by
  intro a b hab
  by_cases h : M < a
  · simp only [numberTail, ite_eq_left h, ite_eq_left (h.trans_le hab)]
    exact_mod_cast hab
  · rw [numberTail, ite_eq_right h]
    exact numberTail_nonneg _ _

private theorem integral_sectorWave_norm_sq {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (i : s.Index) : (∫ X, ‖(formEmbedding b v (s.state i)).val X‖ ^ 2) = 1 := by
  let ψ := (formEmbedding b v (s.state i)).val
  have hψ : ‖ψ‖ = 1 := s.orthonormal_state.norm_eq_one i
  calc
    (∫ X, ‖ψ X‖ ^ 2) = ∫ X, (⟪ψ X, ψ X⟫_ℂ).re :=
      integral_congr_ae (Eventually.of_forall (fun X ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ X)).symm))
    _ = (⟪ψ, ψ⟫_ℂ).re := by
      rw [L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)
    _ = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    _ = 1 := by rw [hψ, one_pow]

private theorem integrable_sectorWave_norm_sq {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (i : s.Index) : Integrable (fun X ↦ ‖(formEmbedding b v (s.state i)).val X‖ ^ 2) :=
  (Lp.memLp (formEmbedding b v (s.state i)).val).integrable_norm_pow (by norm_num)

theorem SectorSpectralTrial.localNumberTailMean_hasSum {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) (M : ℕ) :
    HasSum (fun i ↦ s.weight i * ∫ X,
      numberTail M (localNumber Q X) * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2)
      (s.localNumberTailMean Q M) ∧ 0 ≤ s.localNumberTailMean Q M ∧
      s.localNumberTailMean Q M ≤ numberTail M b.particles := by
  let N (i : s.Index) := ∫ X, numberTail M (localNumber Q X) * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2
  have hNonneg (i : s.Index) : 0 ≤ N i := integral_nonneg (fun X ↦ mul_nonneg (numberTail_nonneg _ _) (sq_nonneg _))
  have hLe (i : s.Index) : N i ≤ numberTail M b.particles := by
    let w (X : Configuration b) := ‖(formEmbedding b v (s.state i)).val X‖ ^ 2
    have hw : Integrable w := integrable_sectorWave_norm_sq s i
    calc
      N i ≤ ∫ X, numberTail M b.particles * w X :=
        integral_mono (integrable_numberTail_localNumber_mul hQ hw M) (hw.const_mul _)
          (fun X ↦ mul_le_mul_of_nonneg_right (numberTail_mono_count M
            ((localNumber_le_card Q X).trans_eq (Fintype.card_fin b.particles))) (sq_nonneg _))
      _ = numberTail M b.particles := by rw [integral_const_mul, integral_sectorWave_norm_sq s i, mul_one]
  have hB := s.weight_sum.mul_right (numberTail M b.particles)
  have h₀ (i : s.Index) : 0 ≤ s.weight i * N i := mul_nonneg (s.weight_nonneg i) (hNonneg i)
  have hBound (i : s.Index) : s.weight i * N i ≤ s.weight i * numberTail M b.particles :=
    mul_le_mul_of_nonneg_left (hLe i) (s.weight_nonneg i)
  have hS := hB.summable.of_nonneg_of_le h₀ hBound
  exact ⟨hS.hasSum, tsum_nonneg h₀, (hS.tsum_le_tsum hBound hB.summable).trans_eq (hB.tsum_eq.trans (one_mul _))⟩

theorem FockSpectralTrial.localNumberTailMean_hasSum {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {Q : Set (Torus L)} (hQ : MeasurableSet Q) (M : ℕ) :
    HasSum (s.weightedSectorObservable (fun _ t ↦ t.localNumberTailMean Q M))
      (s.localNumberTailMean Q M) :=
  (s.weightedSectorObservable_summable_of_le s.number_summable
    (fun n ↦ mul_nonneg (s.numberWeight_nonneg n) (Nat.cast_nonneg _))
    (fun n hn ↦ ((s.sector n hn).localNumberTailMean_hasSum hQ M).2.1)
    (fun n hn ↦ mul_le_mul_of_nonneg_left
      (((s.sector n hn).localNumberTailMean_hasSum hQ M).2.2.trans (numberTail_le_coe _ _)) hn.le)).hasSum

theorem SectorSpectralTrial.localNumberTailMean_antitone {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    Antitone (s.localNumberTailMean Q) := by
  intro M M' hMM'
  refine (s.localNumberTailMean_hasSum hQ M').1.summable.tsum_le_tsum (fun i ↦ ?_)
    (s.localNumberTailMean_hasSum hQ M).1.summable
  have hw := integrable_sectorWave_norm_sq s i
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_numberTail_localNumber_mul hQ hw M')
    (integrable_numberTail_localNumber_mul hQ hw M) (fun X ↦
      mul_le_mul_of_nonneg_right (numberTail_antitone (localNumber Q X) hMM') (sq_nonneg _))) (s.weight_nonneg i)

theorem FockSpectralTrial.localNumberTailMean_antitone {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {Q : Set (Torus L)} (hQ : MeasurableSet Q) :
    Antitone (s.localNumberTailMean Q) := by
  intro M M' hMM'
  refine (s.localNumberTailMean_hasSum hQ M').summable.tsum_le_tsum (fun n ↦ ?_)
    (s.localNumberTailMean_hasSum hQ M).summable
  by_cases hn : 0 < s.numberWeight n
  · simpa only [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn] using
      mul_le_mul_of_nonneg_left ((s.sector n hn).localNumberTailMean_antitone hQ hMM') hn.le
  · simp only [FockSpectralTrial.weightedSectorObservable, dite_eq_right hn, le_rfl]

/-- Finite mean total particle number controls the tails of any one Fock position law. -/
theorem FockSpectralTrial.tendsto_localNumberTailMean {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {Q : Set (Torus L)} (hQ : MeasurableSet Q) :
    Tendsto (s.localNumberTailMean Q) atTop (𝓝 0) := by
  let F (M n : ℕ) := s.weightedSectorObservable (fun _ t ↦ t.localNumberTailMean Q M) n
  have hLim (n : ℕ) : Tendsto (fun M ↦ F M n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with M hnM
    by_cases hn : 0 < s.numberWeight n
    · have h := (s.sector n hn).localNumberTailMean_hasSum hQ M
      have hZero : (s.sector n hn).localNumberTailMean Q M = 0 :=
        le_antisymm (h.2.2.trans_eq (by simp [numberTail, not_lt_of_ge hnM])) h.2.1
      simp [F, FockSpectralTrial.weightedSectorObservable, hn, hZero]
    · simp [F, FockSpectralTrial.weightedSectorObservable, hn]
  have hBound (M n : ℕ) : ‖F M n‖ ≤ s.numberWeight n * (n : ℝ) := by
    by_cases hn : 0 < s.numberWeight n
    · have h := (s.sector n hn).localNumberTailMean_hasSum hQ M
      dsimp only [F]
      rw [FockSpectralTrial.weightedSectorObservable, dite_eq_left hn,
        Real.norm_of_nonneg (mul_nonneg hn.le h.2.1)]
      exact mul_le_mul_of_nonneg_left (h.2.2.trans (numberTail_le_coe _ _)) hn.le
    · simp only [F, FockSpectralTrial.weightedSectorObservable, dite_eq_right hn, norm_zero]
      exact mul_nonneg (s.numberWeight_nonneg n) (Nat.cast_nonneg _)
  change Tendsto (fun M ↦ ∑' n, F M n) atTop (𝓝 0)
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence s.number_summable hLim (Eventually.of_forall hBound)

/-- The fixed-mesh estimates imply uniform tails for a sequence of Fock spectral trials.
Finite mean particle number controls the finitely many trials preceding a mesh estimate. -/
theorem exists_uniform_fock_localNumberTailMean_lt_of_mesh
    (L : ℕ → SideLength) (v : ℕ → Interaction) (s : ∀ n, FockSpectralTrial (L n) (v n))
    (Q : ∀ n, Set (Torus (L n))) (hQ : ∀ n, MeasurableSet (Q n))
    (cutoff : ℕ → ℕ) (bound : ℕ → ℝ) (hBound : Tendsto bound atTop (𝓝 0))
    (hMesh : ∀ m, ∀ᶠ n in atTop, (s n).localNumberTailMean (Q n) (cutoff m) ≤ bound m) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n, (s n).localNumberTailMean (Q n) M < ε := by
  intro ε hε
  obtain ⟨m, hm⟩ := (hBound.eventually_lt_const hε).exists
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hMesh m)
  have hIndividual (n : ℕ) : ∃ M : ℕ, (s n).localNumberTailMean (Q n) M < ε :=
    (((s n).tendsto_localNumberTailMean (hQ n)).eventually_lt_const hε).exists
  choose prefixCutoff hPrefixCutoff using hIndividual
  refine ⟨max (cutoff m) (∑ n ∈ Finset.range K, prefixCutoff n), fun n ↦ ?_⟩
  by_cases hn : K ≤ n
  · exact (((s n).localNumberTailMean_antitone (hQ n) (le_max_left _ _)).trans (hK n hn)).trans_lt hm
  · have hCut : prefixCutoff n ≤ max (cutoff m) (∑ j ∈ Finset.range K, prefixCutoff j) :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_of_not_ge hn))).trans
        (le_max_right _ _)
    exact ((s n).localNumberTailMean_antitone (hQ n) hCut).trans_lt (hPrefixCutoff n)

end
end BoseEinstein
