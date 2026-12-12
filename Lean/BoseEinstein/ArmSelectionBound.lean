import BoseEinstein.ArmInteractionExpansion
import BoseEinstein.ComponentPartition

/-!
# Joint inclusions in a reweighted Bernoulli selection

The ratio bound from the component expansion controls the cost of
retaining a specified label with the rest of the selection fixed.
Summing under single-label flips gives the joint bound.
-/

namespace BoseEinstein

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def selectedArmLabels (s : V → Bool) : Finset V :=
  Finset.univ.filter fun i ↦ s i = true

private def flipArmLabel (i : V) : Equiv.Perm (V → Bool) where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := funext fun j ↦ by
    by_cases h : j = i <;> simp [h]
  right_inv s := funext fun j ↦ by
    by_cases h : j = i <;> simp [h]

private theorem selectedArmLabels_flip (s : V → Bool) (i : V) (hi : s i = true) :
    selectedArmLabels (flipArmLabel i s) = (selectedArmLabels s).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [selectedArmLabels, flipArmLabel, hi]
  · simp [selectedArmLabels, flipArmLabel, h]

private def armSelectionWeight (q : ℝ) (W : Finset V → ℝ) (s : V → Bool) : ℝ :=
  cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s)

omit [DecidableEq V] in
private theorem armSelectionWeight_nonneg {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (W : Finset V → ℝ) (hW : ∀ S, 0 ≤ W S) (s : V → Bool) : 0 ≤ armSelectionWeight q W s :=
  mul_nonneg (cuttingLabelProbability_nonneg _ (fun _ ↦ hq₀) (fun _ ↦ hq₁) _) (hW _)

private theorem armSelectionWeight_le_flip {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (W : Finset V → ℝ) (hW : ∀ S, 0 ≤ W S)
    (hStep : ∀ S i, i ∈ S → W S ≤ (3 / 2) * W (S.erase i))
    (s : V → Bool) (i : V) (hi : s i = true) :
    armSelectionWeight q W s ≤ 3 * q * armSelectionWeight q W (flipArmLabel i s) := by
  let I : Finset V := Finset.univ.erase i
  let P := ∏ j ∈ I, if s j then q else 1 - q
  let t := flipArmLabel i s
  have hPi : (∏ j ∈ I, if t j then q else 1 - q) = P := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    simp [t, flipArmLabel, hji]
  have hSi : i ∈ selectedArmLabels s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have ht : t i = false := by simp [t, flipArmLabel, hi]
  have hP : 0 ≤ P := Finset.prod_nonneg (fun j _ ↦ by split <;> linarith)
  have hPq : 0 ≤ P * q := mul_nonneg hP hq₀
  have hB : (3 / 2 : ℝ) ≤ 3 * (1 - q) := by linarith
  have hSel := selectedArmLabels_flip s i hi
  change selectedArmLabels t = (selectedArmLabels s).erase i at hSel
  simp only [armSelectionWeight, cuttingLabelProbability]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j ↦ if t j then q else 1 - q) (Finset.mem_univ i)]
  change (P * (if s i then q else 1 - q)) * W (selectedArmLabels s) ≤
    (3 * q) * (((∏ j ∈ I, if t j then q else 1 - q) * (if t i then q else 1 - q)) * W (selectedArmLabels t))
  rw [hi, ht, hPi, hSel]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  calc
    _ ≤ (P * q) * ((3 / 2) * W ((selectedArmLabels s).erase i)) :=
      mul_le_mul_of_nonneg_left (hStep _ i hSi) hPq
    _ ≤ (P * q) * ((3 * (1 - q)) * W ((selectedArmLabels s).erase i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (hW _)) hPq
    _ = _ := by ring

private def armSelectionInclusionMass (q : ℝ) (W : Finset V → ℝ) (R : Finset V) : ℝ :=
  ∑ s : V → Bool, if ∀ i ∈ R, s i = true then armSelectionWeight q W s else 0

private theorem armSelectionInclusionMass_insert_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (W : Finset V → ℝ) (hW : ∀ S, 0 ≤ W S)
    (hStep : ∀ S i, i ∈ S → W S ≤ (3 / 2) * W (S.erase i))
    (R : Finset V) (i : V) (hi : i ∉ R) :
    armSelectionInclusionMass q W (insert i R) ≤ 3 * q * armSelectionInclusionMass q W R := by
  let f (s : V → Bool) := if ∀ j ∈ R, s j = true then armSelectionWeight q W s else 0
  have hf (s : V → Bool) : 0 ≤ f s := by
    dsimp only [f]
    split
    · exact armSelectionWeight_nonneg hq₀ (by linarith) W hW s
    · rfl
  unfold armSelectionInclusionMass
  calc
    _ ≤ ∑ s, (3 * q) * f (flipArmLabel i s) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : ∀ j ∈ insert i R, s j = true
      · have hSi := hs i (Finset.mem_insert_self i R)
        have hRest : ∀ j ∈ R, flipArmLabel i s j = true := by
          intro j hj
          have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
          simpa [flipArmLabel, hji] using hs j (Finset.mem_insert_of_mem hj)
        rw [ite_eq_left hs, show f (flipArmLabel i s) = armSelectionWeight q W (flipArmLabel i s) from
          ite_eq_left hRest]
        exact armSelectionWeight_le_flip hq₀ hq₁ W hW hStep s i hSi
      · rw [ite_eq_right hs]
        exact mul_nonneg (by positivity) (hf _)
    _ = 3 * q * ∑ s, f s := by
      rw [← Finset.mul_sum, Equiv.sum_comp (flipArmLabel i) f]

/-- The simultaneous inclusion of any set of labels has probability at
most the corresponding power of the one-label bound. -/
theorem armSelection_inclusionProbability_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (W : Finset V → ℝ) (hW : ∀ S, 0 < W S)
    (hStep : ∀ S i, i ∈ S → W S ≤ (3 / 2) * W (S.erase i))
    (R : Finset V) :
    (∑ s : V → Bool, if ∀ i ∈ R, s i = true then
      cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s) else 0) /
      (∑ s : V → Bool, cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s)) ≤
      (3 * q) ^ R.card := by
  let Z := ∑ s : V → Bool, armSelectionWeight q W s
  have hZ : 0 < Z := by
    let s₀ : V → Bool := fun _ ↦ false
    have hW₀ : 0 < armSelectionWeight q W s₀ := by
      apply mul_pos _ (hW _)
      apply Finset.prod_pos
      intro j _
      change 0 < 1 - q
      linarith
    exact hW₀.trans_le (Finset.single_le_sum
      (fun s _ ↦ armSelectionWeight_nonneg hq₀ (by linarith) W (fun S ↦ (hW S).le) s)
      (Finset.mem_univ s₀))
  apply (div_le_iff₀ hZ).mpr
  change armSelectionInclusionMass q W R ≤ (3 * q) ^ R.card * Z
  induction R using Finset.induction_on with
  | empty =>
    simp [armSelectionInclusionMass, Z]
  | insert i R hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ']
    have h := armSelectionInclusionMass_insert_le hq₀ hq₁ W (fun S ↦ (hW S).le) hStep R i hi
    exact h.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by ring))

/-- The joint inclusion bound for a positive component expansion with
the small-activity hypothesis. -/
theorem armSelection_inclusionProbability_le_of_componentExpansion {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (W w : Finset V → ℝ) (hEmpty : W ∅ = 1)
    (hRecur : ∀ D i, i ∈ D →
      W D - W (D.erase i) = ∑ S ∈ componentSupports D i, w S * W (D \ S))
    (hSmall : ∀ D i, i ∈ D →
      (∑ S ∈ componentSupports D i, |w S| * (2 : ℝ) ^ (S.card - 1)) ≤ 1 / 2)
    (R : Finset V) :
    (∑ s : V → Bool, if ∀ i ∈ R, s i = true then
      cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s) else 0) /
      (∑ s : V → Bool, cuttingLabelProbability (fun _ ↦ q) s * W (selectedArmLabels s)) ≤
      (3 * q) ^ R.card := by
  have h := componentPartition_pos_and_deletion_bound W w hEmpty hRecur hSmall
  apply armSelection_inclusionProbability_le hq₀ hq₁ W (fun S ↦ (h S).1) _ R
  intro S i hi
  linarith [(abs_le.mp ((h S).2 i hi)).2]

end
end BoseEinstein
