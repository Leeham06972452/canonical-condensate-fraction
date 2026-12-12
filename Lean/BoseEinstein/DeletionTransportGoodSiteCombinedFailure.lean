import BoseEinstein.DeletionTransportGoodSiteSelectionLoss
import BoseEinstein.OpenArmConditionalGoodSites

/-! # Combining neighborhood failures with post-selection losses -/

namespace BoseEinstein.GoodSiteWitness

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A nonempty balanced sublist preserves the separated coarse placements
and the periodic growth bound. -/
theorem BalancedPeriodicSites.mono_balanced {n L : ℕ} {R ν : ℝ} {S T : Finset Position}
    (hS : BalancedPeriodicSites n L R ν S) (hTS : T ⊆ S) (hT : T.Nonempty)
    (hBal : OpenArmBalanced T (blockAt L)) : BalancedPeriodicSites n L R ν T := by
  classical
  obtain ⟨_, hIn, _, hParents, hGrowth⟩ := hS
  refine ⟨hT, (fun v hv ↦ hIn v (hTS hv)), hBal, ?_, ?_⟩
  · obtain ⟨C, hSep, hc⟩ := hParents
    exact ⟨C, hSep, fun v hv ↦ hc v (hTS hv)⟩
  · intro center r hr hR
    have hSub : T.filter (PeriodicBox (n * L) center r) ⊆ S.filter (PeriodicBox (n * L) center r) :=
      Finset.filter_subset_filter _ hTS
    exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (hGrowth center r hr hR)

/-- The two sources of badness give a single joint bound on the actual
post-selection bad-site predicate. The factor sixteen is the loss from
retaining a balanced monochromatic sublist for two failure types. -/
theorem measure_all_bad_le_of_test_and_selection_failures {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n L : ℕ} {R ν : ℝ} (S : Finset Position)
    (hS : BalancedPeriodicSites n L R ν S) (pass bad : Ω → Position → Prop) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hTest : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T →
      μ {ω | ∀ j ∈ T, ¬ pass ω j} ≤ p ^ (16 * T.card))
    (hLoss : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T →
      μ {ω | ∀ j ∈ T, pass ω j ∧ bad ω j} ≤ p ^ (16 * T.card)) :
    μ {ω | ∀ j ∈ S, bad ω j} ≤ (4 * p) ^ S.card := by
  classical
  let failure (t : Bool) (v : Position) : Set Ω :=
    if t then {ω | ¬ pass ω v} else {ω | pass ω v ∧ bad ω v}
  have hCover : {ω | ∀ j ∈ S, bad ω j} ⊆ {ω | ∀ j ∈ S, ∃ b, ω ∈ failure b j} := by
    intro ω hω j hj
    by_cases hP : pass ω j
    · exact ⟨false, by simpa only [failure, Bool.false_eq_true, ite_false, mem_ofPred_eq] using ⟨hP, hω j hj⟩⟩
    · exact ⟨true, by simpa only [failure, ite_true, mem_ofPred_eq] using hP⟩
  have hTypes (T : Finset Position) (hTS : T ⊆ S) (hBal : OpenArmBalanced T (blockAt L)) (b : Bool) :
      μ {ω | ∀ j ∈ T, ω ∈ failure b j} ≤ p ^ ((4 * (Fintype.card Bool) ^ 2) * T.card) := by
    by_cases hT : T.Nonempty
    · have hTP := hS.mono_balanced hTS hT hBal
      cases b
      · simpa only [failure, Bool.false_eq_true, ite_false, mem_ofPred_eq, Fintype.card_bool,
          show (4 : ℕ) * 2 ^ 2 = 16 by decide] using hLoss T hTP
      · simpa only [failure, ite_true, mem_ofPred_eq, Fintype.card_bool,
          show (4 : ℕ) * 2 ^ 2 = 16 by decide] using hTest T hTP
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp
  calc
    _ ≤ μ {ω | ∀ j ∈ S, ∃ b, ω ∈ failure b j} := measure_mono hCover
    _ ≤ (2 : ℝ≥0∞) * (2 * p) ^ S.card := by
      simpa only [Fintype.card_bool, Nat.cast_ofNat] using
        measure_openArm_allBad_le μ S (blockAt L) hS.2.2.1 failure (by decide) hp hTypes
    _ ≤ (2 : ℝ≥0∞) ^ S.card * (2 * p) ^ S.card := by
      have hPow : (2 : ℝ≥0∞) ≤ 2 ^ S.card := by
        simpa only [pow_one] using (pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (Finset.one_le_card.mpr hS.1))
      exact mul_le_mul' hPow le_rfl
    _ = _ := by rw [← mul_pow, show (2 : ℝ≥0∞) * (2 * p) = 4 * p by ring]

end
end BoseEinstein.GoodSiteWitness
