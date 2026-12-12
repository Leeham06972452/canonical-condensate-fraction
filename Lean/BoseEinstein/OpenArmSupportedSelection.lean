import BoseEinstein.OpenArmRecordedPositiveLaw

/-! # The arm expansion on admissible endpoint configurations -/

namespace BoseEinstein.OpenArmEndpointModel

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {I X V E : Type*} [MeasurableSpace X] [Fintype V] [DecidableEq V] [DecidableEq E]
  {A : V → Type*} [∀ v, MeasurableSpace (A v)] (m : OpenArmEndpointModel I X V E A)

local instance : IsMarkovKernel m.sample := m.markov

omit [Fintype V] [DecidableEq E] in
theorem measurable_interactionWeight : Measurable m.interactionWeight := by
  have h : Measurable (fun a : (v : V) → A v ↦
      ∏ e ∈ m.edges, (1 - m.deficit e (fun v ↦ a v.val))) :=
    Finset.measurable_prod _ fun e _ ↦ measurable_const.sub
      ((m.measurable_deficit e).comp (measurable_pi_iff.mpr fun v ↦ measurable_pi_apply v.val))
  exact ((h.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ := m.sample)).measurable

omit [DecidableEq E] in
/-- Selecting any family of arm choices and forgetting the selection adds
their endpoint densities. -/
theorem augmentedClosedMeasure_restrict_selection_map_snd (ν : Measure (I → X))
    (q : ℝ) (base : (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (keep : (V → Bool) → Prop) [DecidablePred keep] :
    ((m.augmentedClosedMeasure ν q base).restrict {p | keep p.1}).map Prod.snd =
      ν.withDensity (fun u ↦ ∑ s : V → Bool,
        if keep s then base u * ENNReal.ofReal (m.selectionWeight q s u) else 0) := by
  classical
  let f (s : V → Bool) (u : I → X) :=
    if keep s then base u * ENNReal.ofReal (m.selectionWeight q s u) else 0
  let B : Set ((V → Bool) × (I → X)) := {p | keep p.1}
  have hB : MeasurableSet B := measurable_fst ((to_countable {s | keep s}).measurableSet)
  have hf (s : V → Bool) : Measurable (f s) := by
    by_cases hs : keep s <;> simp only [f, hs, ite_true, ite_false]
    · exact hBase.mul (m.measurable_selectionWeight q s).ennreal_ofReal
    · exact measurable_const
  have hDense : ν.withDensity (fun u ↦ ∑ s : V → Bool, f s u) = ∑ s : V → Bool, ν.withDensity (f s) := by
    rw [← Measure.sum_fintype, ← withDensity_tsum hf]
    simp only [tsum_fintype]
    congr 1
    funext u
    simp only [Finset.sum_apply]
  rw [show (fun u ↦ ∑ s : V → Bool,
      if keep s then base u * ENNReal.ofReal (m.selectionWeight q s u) else 0) = _ from rfl, hDense]
  change ((m.augmentedClosedMeasure ν q base).restrict B).map Prod.snd = _
  ext T hT
  rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)]
  unfold augmentedClosedMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  have hs : Measurable (fun u : I → X ↦ (s, u)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hs ((measurable_snd hT).inter hB)]
  by_cases hk : keep s
  · have hT' : (fun u : I → X ↦ (s, u)) ⁻¹' (Prod.snd ⁻¹' T ∩ B) = T := by
      ext u
      simp [B, hk]
    rw [hT']
    simp only [f, hk, ite_true]
  · have hT' : (fun u : I → X ↦ (s, u)) ⁻¹' (Prod.snd ⁻¹' T ∩ B) = ∅ := by
      ext u
      simp [B, hk]
    rw [hT']
    simp [f, hk]

/-- The positivity and inclusion estimates only need to hold where the
endpoint weight is nonzero. Invalid pins and zero-mass bridges impose
no requirement on the normalized fallback kernel. -/
theorem augmentedClosedMeasure_marginal_and_selection_bound (ν : Measure (I → X))
    (base : (I → X) → ℝ≥0∞) (hBase : Measurable base)
    (Δ : ℕ) (hEnds : ∀ e ∈ m.edges, (m.ends e).card = 2)
    (hDegree : ∀ a, (m.edges.filter fun e ↦ a ∈ m.ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hMean : ∀ u, base u ≠ 0 → ∀ e ∈ m.edges,
      (∫ a, m.deficit e (fun v ↦ a v.val) ∂m.sample u) ≤ ε) :
    let η := m.augmentedClosedMeasure ν q base
    let closed := ν.withDensity (fun u ↦ base u * ENNReal.ofReal (m.interactionWeight u))
    η.map Prod.snd = closed ∧ ∀ R : Finset V,
      ((η.restrict {p | ∀ j ∈ R, p.1 j = true}).map Prod.snd) ≤
        ENNReal.ofReal ((3 * q) ^ R.card) • closed := by
  classical
  intro η closed
  have hPoint (u : I → X) (hu : base u ≠ 0) :=
    openArmInteractionExpansion_positive_and_joint_inclusion m.ends m.edges hEnds Δ hDegree
      m.deficit m.measurable_deficit (fun v (a : (i : V) → A i) ↦ a v)
      (fun v ↦ measurable_pi_apply v) (m.independent u)
      (fun e a ↦ m.deficit_nonneg e _) (fun e a ↦ m.deficit_le_one e _)
      hε hq hq₁ hScale hqSmall (hMean u hu)
  have hSum (u : I → X) (hu : base u ≠ 0) :
      (∑ s, m.selectionWeight q s u) = m.interactionWeight u := (hPoint u hu).1
  have hNonneg (u : I → X) (hu : base u ≠ 0) (s : V → Bool) : 0 < m.selectionWeight q s u := by
    unfold selectionWeight cuttingLabelProbability
    refine mul_pos (Finset.prod_pos fun j _ ↦ ?_) ((hPoint u hu).2.1 s)
    split_ifs
    · exact hq
    · linarith
  constructor
  · have hAll := m.augmentedClosedMeasure_restrict_selection_map_snd ν q base hBase (fun _ ↦ True)
    change (η.restrict univ).map Prod.snd = _ at hAll
    simp only [Measure.restrict_univ, ite_true] at hAll
    rw [hAll]
    change ν.withDensity _ = ν.withDensity _
    congr 1
    funext u
    by_cases hu : base u = 0
    · simp [hu]
    · rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ (hNonneg u hu s).le), hSum u hu]
  · intro R
    rw [m.augmentedClosedMeasure_restrict_selection_map_snd ν q base hBase (fun s ↦ ∀ j ∈ R, s j = true)]
    change ν.withDensity _ ≤ _ • ν.withDensity _
    have hClosed : Measurable (fun u ↦ base u * ENNReal.ofReal (m.interactionWeight u)) :=
      hBase.mul m.measurable_interactionWeight.ennreal_ofReal
    rw [← withDensity_smul _ hClosed]
    apply withDensity_mono
    refine Eventually.of_forall fun u ↦ ?_
    by_cases hu : base u = 0
    · simp [hu]
    let keep (s : V → Bool) := ∀ j ∈ R, s j = true
    let T := ∑ s, if keep s then m.selectionWeight q s u else 0
    have hS : 0 < ∑ s, m.selectionWeight q s u := Finset.sum_pos (fun s _ ↦ hNonneg u hu s) Finset.univ_nonempty
    have hRatio : T / (∑ s, m.selectionWeight q s u) ≤ (3 * q) ^ R.card := (hPoint u hu).2.2 R
    have hBound := (div_le_iff₀ hS).mp hRatio
    rw [hSum u hu] at hBound
    have hTerm (s : V → Bool) :
        (if keep s then base u * ENNReal.ofReal (m.selectionWeight q s u) else 0) =
          base u * ENNReal.ofReal (if keep s then m.selectionWeight q s u else 0) := by
      by_cases hs : keep s <;> simp [hs]
    have hTNonneg (s : V → Bool) : 0 ≤ (if keep s then m.selectionWeight q s u else 0) :=
      ite_nonneg (hNonneg u hu s).le le_rfl
    change (∑ s, if keep s then base u * ENNReal.ofReal (m.selectionWeight q s u) else 0) ≤ _
    simp_rw [hTerm]
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hTNonneg s)]
    calc
      _ ≤ base u * ENNReal.ofReal ((3 * q) ^ R.card * m.interactionWeight u) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hBound)
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (3 * q) ^ R.card)]
        change _ = ENNReal.ofReal ((3 * q) ^ R.card) * (base u * ENNReal.ofReal (m.interactionWeight u))
        ac_rfl

end
end BoseEinstein.OpenArmEndpointModel
