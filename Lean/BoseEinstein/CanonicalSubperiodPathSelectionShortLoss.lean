import BoseEinstein.CanonicalSubperiodPathSelectionCells

/-! # The measured loss of local short terminal paths -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

open private measurableSet_mem_shortMarks from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "Label" => Fin b.particles
local notation "Paths" => CanonicalSubperiodPathSelectionSample b
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "closed" => canonicalSubperiodLiftedMeasure b v T l hr
local notation "path" => canonicalSubperiodPathSelectionPath b
local notation "short[" A "]" => canonicalSubperiodShortTerminalMarks b D A

/-- The actual short paths based in the terminal region whose positive
selection records at least one arm. -/
def canonicalSubperiodPathSelectionShortLoss (A : Set (Torus b.side)) (p : Paths) : Finset Label :=
  (short[A] (path p)).filter (fun i ↦ canonicalSubperiodPathSelectionLost b i p)

theorem measurable_canonicalSubperiodPathSelectionShortLoss {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    Measurable (fun p ↦ (canonicalSubperiodPathSelectionShortLoss b (r := r) radius regularity clearance
      anchorCap visitorCap A p).card) := by
  apply measurable_openArmFinsetCount _
  intro i
  simp only [canonicalSubperiodPathSelectionShortLoss, Finset.mem_filter, ofPred_and]
  exact ((measurable_canonicalSubperiodPathSelectionPath b)
    (measurableSet_mem_shortMarks b r radius regularity clearance anchorCap visitorCap hA i)).inter
      (measurableSet_canonicalSubperiodPathSelectionLost b i)

/-- The whole normalized sample loses at most six times q times its
local short-path population to selection. The terminal test uses the
original full trajectories. -/
theorem lintegral_canonicalSubperiodPathSelectionShortLoss_le
    (P : Measure Paths) {q : ℝ} {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (hLoss : ∀ i : Label, (P.restrict {p | canonicalSubperiodPathSelectionLost b i p}).map path ≤
      ENNReal.ofReal (6 * q) • closed) :
    (∫⁻ p, ((canonicalSubperiodPathSelectionShortLoss b (r := r) radius regularity clearance
      anchorCap visitorCap A p).card : ℝ≥0∞) ∂P) ≤
      ENNReal.ofReal (6 * q) * ∫⁻ p : Lift, ((short[A] p).card : ℝ≥0∞) ∂closed := by
  let E (i : Label) := {p : Lift | i ∈ short[A] p}
  let L (i : Label) := {p : Paths | canonicalSubperiodPathSelectionLost b i p}
  let S (i : Label) := path ⁻¹' E i ∩ L i
  have hE (i : Label) : MeasurableSet (E i) :=
    measurableSet_mem_shortMarks b r radius regularity clearance anchorCap visitorCap hA i
  have hL (i : Label) : MeasurableSet (L i) := measurableSet_canonicalSubperiodPathSelectionLost b i
  have hf := measurable_canonicalSubperiodPathSelectionPath b
  have hSm (i : Label) : MeasurableSet (S i) := (hf (hE i)).inter (hL i)
  have hCount (p : Lift) : ((short[A] p).card : ℝ≥0∞) =
      ∑ i, (E i).indicator (fun _ ↦ 1) p := by
    have he : short[A] p = Finset.univ.filter (fun i ↦ p ∈ E i) := by ext i; simp [E]
    conv_lhs => rw [he, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : p ∈ E i <;> simp [hp]
  have hLostCount (p : Paths) :
      ((canonicalSubperiodPathSelectionShortLoss b (r := r) radius regularity clearance anchorCap visitorCap A p).card :
        ℝ≥0∞) = ∑ i, (S i).indicator (fun _ ↦ 1) p := by
    have he : canonicalSubperiodPathSelectionShortLoss b (r := r) radius regularity clearance
        anchorCap visitorCap A p = Finset.univ.filter (fun i ↦ p ∈ S i) := by
      ext i
      simp [canonicalSubperiodPathSelectionShortLoss, S, E, L]
    rw [he, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : p ∈ S i <;> simp [hp]
  simp_rw [hCount, hLostCount]
  rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (hSm i)),
    lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (hE i)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_indicator (hSm i), lintegral_indicator (hE i), setLIntegral_one, setLIntegral_one]
  have h := (Measure.le_iff.mp (hLoss i)) (E i) (hE i)
  rw [Measure.map_apply hf (hE i), Measure.restrict_apply (hf (hE i)), Measure.smul_apply, smul_eq_mul] at h
  exact h

end
end BoseEinstein
