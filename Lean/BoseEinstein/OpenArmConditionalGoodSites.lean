import BoseEinstein.OpenArmConditionalBalance
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Combining site failure bounds

The probability that every site is bad is controlled once each type of
failure has a bound on balanced sublists. In the open-arm construction
the two types are failure of the neighborhood tests and loss of an arm
at a site that passed the tests.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ENNReal

variable {Ω I J B : Type*} [MeasurableSpace Ω] [DecidableEq I] [DecidableEq J] [Fintype B]

/-- A union bound over monochromatic balanced sublists combines the
individual failure estimates, with the balanced-sublist exponent loss
included in the assumed base. -/
theorem measure_openArm_allBad_le (μ : Measure Ω) (S : Finset J) (parent : J → I)
    (hS : OpenArmBalanced S parent) (bad : B → J → Set Ω)
    (hB : 0 < Fintype.card B) {p : ℝ≥0∞} (hp : p ≤ 1)
    (hBad : ∀ T ⊆ S, OpenArmBalanced T parent → ∀ b,
      μ {ω | ∀ j ∈ T, ω ∈ bad b j} ≤ p ^ ((4 * (Fintype.card B) ^ 2) * T.card)) :
    μ {ω | ∀ j ∈ S, ∃ b, ω ∈ bad b j} ≤
      (Fintype.card B : ℝ≥0∞) * (2 * p) ^ S.card := by
  classical
  let _ : Nonempty B := Fintype.card_pos_iff.mp hB
  let Choice := B × ↥(S.powerset)
  let cover (a : Choice) : Set Ω :=
    if OpenArmBalanced a.2.val parent ∧
        S.card ≤ (4 * (Fintype.card B) ^ 2) * a.2.val.card then
      {ω | ∀ j ∈ a.2.val, ω ∈ bad a.1 j}
    else ∅
  have hCover : {ω | ∀ j ∈ S, ∃ b, ω ∈ bad b j} ⊆ ⋃ a : Choice, cover a := by
    intro ω hω
    let color (j : J) : B :=
      if hj : j ∈ S then (hω j hj).choose else Classical.choice inferInstance
    have hColor (j : J) (hj : j ∈ S) : ω ∈ bad (color j) j := by
      simpa only [color, dite_eq_left hj] using (hω j hj).choose_spec
    obtain ⟨b, T, hTS, hBal, hMono, hCard⟩ :=
      exists_openArmBalanced_subset_of_color S parent hS color hB
    refine Set.mem_iUnion.mpr ⟨(b, ⟨T, Finset.mem_powerset.mpr hTS⟩), ?_⟩
    rw [show cover (b, ⟨T, Finset.mem_powerset.mpr hTS⟩) =
      {ω | ∀ j ∈ T, ω ∈ bad b j} from ite_eq_left ⟨hBal, hCard⟩]
    exact fun j hj ↦ hMono j hj ▸ hColor j (hTS hj)
  have hTerm (a : Choice) : μ (cover a) ≤ p ^ S.card := by
    unfold cover
    split
    next ha =>
      refine (hBad _ (Finset.mem_powerset.mp a.2.property) ha.1 a.1).trans ?_
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ha.2
      rw [hn, pow_add]
      exact mul_le_of_le_one_right' (pow_le_one₀ (show 0 ≤ p from zero_le) hp)
    next _ => simp
  calc
    _ ≤ μ (⋃ a : Choice, cover a) := measure_mono hCover
    _ ≤ ∑' a : Choice, μ (cover a) := measure_iUnion_le _
    _ = ∑ a : Choice, μ (cover a) := tsum_fintype _
    _ ≤ ∑ _a : Choice, p ^ S.card := Finset.sum_le_sum fun a _ ↦ hTerm a
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hCard : Fintype.card Choice = Fintype.card B * 2 ^ S.card := by
        simp [Choice, Fintype.card_prod]
      rw [hCard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, mul_assoc]

end BoseEinstein
