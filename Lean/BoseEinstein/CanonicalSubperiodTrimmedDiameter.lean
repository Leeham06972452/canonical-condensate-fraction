import BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

/-! # The lifted-arm diameter screen at an arbitrary terminal margin -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

open private subperiodDiameterEvent measurableSet_subperiodDiameterEvent
  canonicalSubperiodLiftedBranch_diameterEvent_le from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

variable (b : Box)

local notation "X" => Torus b.side
local notation "Label" => Fin b.particles
local notation "Arm" => Label × Fin 2
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "Perm" => Equiv.Perm Label

/-- The short-path threshold preserves the cutoff used by the freezing
proof and leaves half the trimming margin for each endpoint. -/
def subperiodTerminalTrimDiameter (radius w : ℝ) : ℝ := min (radius / 8) (w * radius / 2)

theorem subperiodTerminalTrimDiameter_quarter (radius : ℝ) :
    subperiodTerminalTrimDiameter radius (1 / 4) = radius / 8 := by
  have h : (1 / 4 : ℝ) * radius / 2 = radius / 8 := by ring
  rw [subperiodTerminalTrimDiameter, h, min_self]

/-- Local phase-zero marks whose two actual lifted arms both pass the
specified diameter test. -/
def canonicalSubperiodShortTerminalMarksAt (r a : ℝ) (Q : Set X) (p : Lift) : Finset Label :=
  (localCellLabels Q p.1.1.2).filter (fun i ↦ ∀ d : Fin 2, (p.2 (i, d)).2 ∉ openArmPinnedDiameterFail r a)

theorem canonicalSubperiodShortTerminalMarksAt_subset (r a : ℝ) (Q : Set X) (p : Lift) :
    canonicalSubperiodShortTerminalMarksAt b r a Q p ⊆ localCellLabels Q p.1.1.2 :=
  Finset.filter_subset _ _

theorem measurableSet_mem_canonicalSubperiodShortTerminalMarksAt (r a : ℝ)
    {Q : Set X} (hQ : MeasurableSet Q) (i : Label) :
    MeasurableSet {p | i ∈ canonicalSubperiodShortTerminalMarksAt b r a Q p} := by
  simp only [canonicalSubperiodShortTerminalMarksAt, Finset.mem_filter, mem_localCellLabels, ofPred_and]
  have he : {p : Lift | ∀ d : Fin 2, (p.2 (i, d)).2 ∉ openArmPinnedDiameterFail r a} =
      ⋂ d : Fin 2, {p : Lift | (p.2 (i, d)).2 ∉ openArmPinnedDiameterFail r a} := by
    ext p
    simp
  rw [he]
  have hm (d : Fin 2) : Measurable (fun p : Lift ↦ (p.2 (i, d)).2) :=
    measurable_snd.comp ((measurable_pi_apply (i, d)).comp measurable_snd)
  exact (((measurable_pi_apply i).comp measurable_fst.fst.snd) hQ).inter
    (MeasurableSet.iInter fun d ↦ (((measurableSet_openArmPinnedDiameterFail r a).preimage (hm d))).compl)

theorem canonicalSubperiodShortTerminalMarksAt_eq (r radius regularity clearance : ℝ)
    (anchorCap visitorCap : ℕ) (Q : Set X) (p : Lift) :
    canonicalSubperiodShortTerminalMarksAt b r (radius / 8) Q p =
      canonicalSubperiodShortTerminalMarks b (canonicalSubperiodFreezeData b r radius
        regularity clearance anchorCap visitorCap) Q p := by
  ext i
  simp only [canonicalSubperiodShortTerminalMarksAt, canonicalSubperiodShortTerminalMarks, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  simp only [openArmPinnedDiameterFail, mem_ofPred_eq, not_exists, not_lt, shortArmPair]
  rfl

/-- The exact number of local phase-zero marks rejected by the diameter
screen. Multiple failing arms of one mark count once. -/
def canonicalSubperiodTerminalDiameterLossAt (r a : ℝ) (Q : Set X) (p : Lift) : ℕ :=
  (localCellLabels Q p.1.1.2 \ canonicalSubperiodShortTerminalMarksAt b r a Q p).card

theorem canonicalSubperiodTerminalDiameterLossAt_eq (r radius regularity clearance : ℝ)
    (anchorCap visitorCap : ℕ) (Q : Set X) (p : Lift) :
    canonicalSubperiodTerminalDiameterLossAt b r (radius / 8) Q p =
      canonicalSubperiodDiameterLoss b r radius regularity clearance anchorCap visitorCap Q p := by
  unfold canonicalSubperiodTerminalDiameterLossAt canonicalSubperiodDiameterLoss
  rw [canonicalSubperiodShortTerminalMarksAt_eq b r radius regularity clearance anchorCap visitorCap]
  rfl

theorem measurable_canonicalSubperiodTerminalDiameterLossAt (r a : ℝ) {Q : Set X}
    (hQ : MeasurableSet Q) :
    Measurable (canonicalSubperiodTerminalDiameterLossAt b r a Q) := by
  apply measurable_openArmFinsetCount _
  intro i
  simp only [Finset.mem_sdiff, mem_localCellLabels, ofPred_and]
  exact (((measurable_pi_apply i).comp measurable_fst.fst.snd) hQ).inter
    (measurableSet_mem_canonicalSubperiodShortTerminalMarksAt b r a hQ i).compl

theorem subperiodTerminalDiameterLossAt_eq_filter (r a : ℝ) (Q : Set X) (p : Lift) :
    canonicalSubperiodTerminalDiameterLossAt b r a Q p =
      ((localCellLabels Q p.1.1.2).filter
        (fun i ↦ ∃ d : Fin 2, (p.2 (i, d)).2 ∈ openArmPinnedDiameterFail r a)).card := by
  unfold canonicalSubperiodTerminalDiameterLossAt
  congr 1
  ext i
  simp only [canonicalSubperiodShortTerminalMarksAt, Finset.mem_sdiff, Finset.mem_filter]
  by_cases hi : i ∈ localCellLabels Q p.1.1.2 <;>
    simp only [hi, true_and, false_and, not_forall, not_not]

theorem canonicalSubperiodTerminalDiameterLossAt_le_armCount (r a : ℝ) (Q : Set X) (p : Lift) :
    canonicalSubperiodTerminalDiameterLossAt b r a Q p ≤
      (Finset.univ.filter (fun j : Arm ↦ p ∈ subperiodDiameterEvent b r a Q j)).card := by
  rw [subperiodTerminalDiameterLossAt_eq_filter]
  let F := Finset.univ.filter (fun j : Arm ↦ p ∈ subperiodDiameterEvent b r a Q j)
  refine (Finset.card_le_card (t := F.image Prod.fst) ?_).trans Finset.card_image_le
  intro i hi
  obtain ⟨hQ, d, hD⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_image.mpr ⟨(i, d), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (mem_localCellLabels _ _ _).mp hQ, hD⟩, rfl⟩

variable (v : Interaction)

/-- The expected physical diameter loss has the one-arm Gaussian
majorant at the specified cutoff, with the exterior interaction kept. -/
theorem exists_lintegral_canonicalSubperiodTerminalDiameterLossAt_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ {l r : ℝ} (_hl : 0 < l) (hr : 0 < r)
      (τ σ : Perm) {a : ℝ} (_ha : 0 ≤ a) {Q : Set X} (_hQ : MeasurableSet Q),
      (∫⁻ p, (canonicalSubperiodTerminalDiameterLossAt b r a Q p : ℝ≥0∞)
        ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) ≤
        C * ENNReal.ofReal (Real.exp (-c * a ^ 2 / r)) *
          ∑ j : Arm, canonicalSubperiodBroadenedArmMass b v l r τ σ Q j := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_openArmLiftedPinnedKernel_diameter_tail
  refine ⟨c, C, hc, hC, ?_⟩
  intro l r hl hr τ σ a ha Q hQ
  let μ := canonicalSubperiodLiftedBranchMeasure b v l hr τ σ
  let E (j : Arm) := subperiodDiameterEvent b r a Q j
  have hE (j : Arm) : MeasurableSet (E j) := measurableSet_subperiodDiameterEvent b r a hQ j
  let f (j : Arm) := (E j).indicator (1 : Lift → ℝ≥0∞)
  have hf (j : Arm) : Measurable (f j) := measurable_const.indicator (hE j)
  have hBound (p : Lift) :
      (canonicalSubperiodTerminalDiameterLossAt b r a Q p : ℝ≥0∞) ≤ ∑ j, f j p := by
    apply le_trans (Nat.cast_le.mpr (canonicalSubperiodTerminalDiameterLossAt_le_armCount b r a Q p))
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : p ∈ subperiodDiameterEvent b r a Q j <;> simp [f, E, h]
  calc
    _ ≤ ∫⁻ p, ∑ j, f j p ∂μ := lintegral_mono hBound
    _ = ∑ j : Arm, μ (E j) := by
      rw [lintegral_finsetSum _ (fun j _ ↦ hf j)]
      exact Finset.sum_congr rfl fun j _ ↦ lintegral_indicator_one (hE j)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ canonicalSubperiodLiftedBranch_diameterEvent_le b v hl hr τ σ hQ j
        (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top) (hTail b.side hr ha)

/-- The Gaussian bound applies to the exact normalized branch-average
diameter count at the terminal margin. -/
theorem exists_canonicalSubperiodBranchAverage_TerminalDiameterLossAt_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ (T : Temperature) {l r : ℝ}
      (_hl : 0 < l) (hr : 0 < r) {a : ℝ} (_ha : 0 ≤ a)
      {Q : Set X} (_hQ : MeasurableSet Q) (_hVol : 0 < (volume : Measure X).real Q),
      let V := (volume : Measure X).real Q
      canonicalSubperiodBranchAverage b v T l hr (fun _ _ p ↦
          (canonicalSubperiodTerminalDiameterLossAt b r a Q p : ℝ) / V) ≤
        (canonicalSubperiodLiftedNormalization b v T).toReal *
          ∑ τ : Perm, ∑ σ : Perm,
            (C * ENNReal.ofReal (Real.exp (-c * a ^ 2 / r)) *
              ∑ j : Arm, canonicalSubperiodBroadenedArmMass b v l r τ σ Q j).toReal / V := by
  obtain ⟨c, C, hc, hC, hBranch⟩ := exists_lintegral_canonicalSubperiodTerminalDiameterLossAt_le b v
  refine ⟨c, C, hc, hC, ?_⟩
  intro T l r hl hr a ha Q hQ hVol V
  let f := canonicalSubperiodTerminalDiameterLossAt b r a Q
  have hf : Measurable (fun p ↦ (f p : ℝ≥0∞)) := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
    (measurable_canonicalSubperiodTerminalDiameterLossAt b r a hQ)
  unfold canonicalSubperiodBranchAverage
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun σ _ ↦ ?_) ENNReal.toReal_nonneg
  let μ := canonicalSubperiodLiftedBranchMeasure b v l hr τ σ
  have hReal := integral_toReal (μ := μ) hf.aemeasurable
    (Filter.Eventually.of_forall fun p ↦ ENNReal.natCast_lt_top (n := f p))
  have hFin : C * ENNReal.ofReal (Real.exp (-c * a ^ 2 / r)) *
      ∑ j : Arm, canonicalSubperiodBroadenedArmMass b v l r τ σ Q j ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr fun j _ ↦ canonicalSubperiodBroadenedArmMass_ne_top b v hl hr τ σ Q j)
  change (∫ p, (f p : ℝ) / V ∂μ) ≤ _
  rw [integral_div, show (∫ p, (f p : ℝ) ∂μ) = (∫⁻ p, (f p : ℝ≥0∞) ∂μ).toReal from
    by simpa only [ENNReal.toReal_natCast] using hReal]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hFin (hBranch hl hr τ σ ha hQ)) hVol.le

end
end BoseEinstein
