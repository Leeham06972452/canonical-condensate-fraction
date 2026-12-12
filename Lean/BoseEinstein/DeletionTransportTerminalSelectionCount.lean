import BoseEinstein.OpenArmAugmentedSelectionEvent
import BoseEinstein.OpenArmCanonicalSubperiodCutoffPositiveLaw

/-! # Local mark-count loss in the physical positive expansion -/

namespace BoseEinstein.OpenArmEndpointModel

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

variable {Z I X V E : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [Fintype V] [DecidableEq V] {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- Two possible selected arms account for the loss of one candidate.
The loss is relative to the mass of that very candidate event in the
original marginal. -/
theorem augmentedExteriorMeasure_pairSelection_apply_le
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X)))
    (q : ℝ) (hq : 0 ≤ q) (base : Z × (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (hSel : ∀ s, Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2))
    (hNonneg : ∀ p, base p ≠ 0 → ∀ s, 0 ≤ (m p.1).selectionWeight q s p.2)
    (hSingle : ∀ p, base p ≠ 0 → ∀ j : V,
      (∑ s : V → Bool with s j = true, (m p.1).selectionWeight q s p.2) ≤
        3 * q * ∑ s : V → Bool, (m p.1).selectionWeight q s p.2)
    (C : Set (Z × (I → X))) (hC : MeasurableSet C) (j₀ j₁ : V) :
    let μ := augmentedExteriorMeasure m ν q base
    let forget (p : Z × ((V → Bool) × (I → X))) := (p.1, p.2.2)
    μ {p | forget p ∈ C ∧ (p.2.1 j₀ = true ∨ p.2.1 j₁ = true)} ≤
      ENNReal.ofReal (6 * q) * (μ.map forget) C := by
  intro μ forget
  let S := {p | forget p ∈ C ∧ (p.2.1 j₀ = true ∨ p.2.1 j₁ = true)}
  have hForget : Measurable forget := measurable_fst.prodMk measurable_snd.snd
  have hEvent (j : V) : MeasurableSet {p : Z × ((V → Bool) × (I → X)) | p.2.1 j = true} :=
    measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd.fst) measurable_const
  have hS : MeasurableSet S := (hForget hC).inter ((hEvent j₀).union (hEvent j₁))
  change μ S ≤ _
  rw [Measure.map_apply hForget hC, augmentedExteriorMeasure_apply_eq_lintegral m ν q base hBase hSel S hS,
    augmentedExteriorMeasure_apply_eq_lintegral m ν q base hBase hSel _ (hForget hC),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro p
  by_cases hB : base p = 0
  · simp [hB]
  by_cases hp : p ∈ C
  · let w (s : V → Bool) := (m p.1).selectionWeight q s p.2
    have hw (s : V → Bool) : 0 ≤ w s := hNonneg p hB s
    have hSelected : (∑ s : V → Bool, if s j₀ = true ∨ s j₁ = true then w s else 0) ≤
        6 * q * ∑ s : V → Bool, w s := by
      calc
        _ ≤ (∑ s : V → Bool with s j₀ = true, w s) +
            ∑ s : V → Bool with s j₁ = true, w s := by
          simp only [Finset.sum_filter]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro s _
          split_ifs <;> first | linarith [hw s] | tauto
        _ ≤ _ := by linarith only [hSingle p hB j₀, hSingle p hB j₁]
    simp only [S, mem_ofPred_eq, forget, mem_preimage, hp, true_and, ite_true]
    have hOf (s : V → Bool) :
        (if s j₀ = true ∨ s j₁ = true then ENNReal.ofReal (w s) else 0) =
          ENNReal.ofReal (if s j₀ = true ∨ s j₁ = true then w s else 0) := by split_ifs <;> simp
    simp_rw [show ∀ s, (m p.1).selectionWeight q s p.2 = w s from fun _ ↦ rfl, hOf]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ ite_nonneg (hw s) le_rfl),
      ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hw s), mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hSelected)
  · simp [S, forget, hp]

variable [Fintype I]

/-- Localized loss: sum over the actual terminal candidates and charge
only the original marginal mass on which each candidate is present. -/
theorem lintegral_augmentedExteriorMeasure_pairSelectionCount_le
    (m : Z → OpenArmEndpointModel I X V E A) (ν : Measure (Z × (I → X)))
    (q : ℝ) (hq : 0 ≤ q) (base : Z × (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (hSel : ∀ s, Measurable (fun p : Z × (I → X) ↦ (m p.1).selectionWeight q s p.2))
    (hNonneg : ∀ p, base p ≠ 0 → ∀ s, 0 ≤ (m p.1).selectionWeight q s p.2)
    (hSingle : ∀ p, base p ≠ 0 → ∀ j : V,
      (∑ s : V → Bool with s j = true, (m p.1).selectionWeight q s p.2) ≤
        3 * q * ∑ s : V → Bool, (m p.1).selectionWeight q s p.2)
    (C : I → Set (Z × (I → X))) (hC : ∀ i, MeasurableSet (C i)) (arm : I → Fin 2 → V) :
    let μ := augmentedExteriorMeasure m ν q base
    let forget (p : Z × ((V → Bool) × (I → X))) := (p.1, p.2.2)
    (∫⁻ p, ∑ i, ({p | forget p ∈ C i ∧
      (p.2.1 (arm i 0) = true ∨ p.2.1 (arm i 1) = true)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ) ≤
      ENNReal.ofReal (6 * q) *
        ∫⁻ p, ∑ i, (C i).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ.map forget := by
  intro μ forget
  let S (i : I) := {p | forget p ∈ C i ∧ (p.2.1 (arm i 0) = true ∨ p.2.1 (arm i 1) = true)}
  have hForget : Measurable forget := measurable_fst.prodMk measurable_snd.snd
  have hEvent (j : V) : MeasurableSet {p : Z × ((V → Bool) × (I → X)) | p.2.1 j = true} :=
    measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd.fst) measurable_const
  have hS (i : I) : MeasurableSet (S i) :=
    (hForget (hC i)).inter ((hEvent (arm i 0)).union (hEvent (arm i 1)))
  change (∫⁻ p, ∑ i, (S i).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μ) ≤ _
  rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (hS i)),
    lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (hC i)), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [lintegral_indicator (hS i), lintegral_indicator (hC i), setLIntegral_one, setLIntegral_one]
  exact augmentedExteriorMeasure_pairSelection_apply_le m ν q hq base
    hBase hSel hNonneg hSingle (C i) (hC i) (arm i 0) (arm i 1)

end
end BoseEinstein.OpenArmEndpointModel
