import BoseEinstein.ExchangeFillingManyChartIdealBoundedPairBudget

/-! The independent bounded input pair energy of the native lower product. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private boundedTorusPairWeight measurable_boundedTorusPairWeight from BoseEinstein.ExchangeFillingNativeManyChartInteractions
open private integral_extendInputSpecies_position from BoseEinstein.ExchangeFillingManyChartInputGridCount
open private measurePreserving_inputLabelReindex from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength}

local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "wL" v => boundedTorusPairWeight v L
local notation "wM" v => boundedTorusPairWeight v M

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private def inputOrderedSameSpeciesPairs {J : Type*} [Fintype J] [DecidableEq J]
    (v : BoundedRepulsion) (x : J → X) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (inputLivePairWeight (wL v) (wM v) (x i) (x j)).toReal

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputOrderedSameSpeciesPairs_comp {J K : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (v : BoundedRepulsion) (e : J ≃ K) (x : K → X) :
    inputOrderedSameSpeciesPairs v (x ∘ e) = inputOrderedSameSpeciesPairs v x := by
  unfold inputOrderedSameSpeciesPairs
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  simp [e.injective.eq_iff]

private theorem measurable_inputOrderedSameSpeciesPairs {J : Type*} [Fintype J] [DecidableEq J]
    (v : BoundedRepulsion) : Measurable (inputOrderedSameSpeciesPairs (C := C) (L := L) (M := M) (J := J) v) := by
  have hTag : Measurable (tagRoute false : X → ExchangeFillingManyChartPoint C L M) :=
    Measurable.sumElim measurable_inl (measurable_inr.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd)))
  have hPair := measurable_livePairWeight (C := C) (wL v) (wM v)
    (measurable_boundedTorusPairWeight v L) (measurable_boundedTorusPairWeight v M)
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  by_cases hij : i = j
  · simp [hij]
  simp only [hij, ite_false]
  have hEval (i : J) : Measurable (fun z : J → X ↦ tagRoute false (z i)) := hTag.comp (measurable_pi_apply i)
  exact ENNReal.measurable_toReal.comp (hPair.comp ((hEval i).prodMk (hEval j)))

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputOrderedSameSpeciesPairs_embed (q : Option C → ℕ) (v : BoundedRepulsion)
    (x : InputSpeciesConfigurations L M q) :
    inputOrderedSameSpeciesPairs v (embedInputSpecies L M q x) =
      ∑ s : Option C, 2 * (Interaction.bounded v).pairEnergy (inputSpeciesBox L M q s) (x s) := by
  unfold inputOrderedSameSpeciesPairs
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  let b := inputSpeciesBox L M q s
  let G (i : Fin (q s)) (j : Fin (q s)) := if i = j then (0 : ℝ) else v.periodize b.side (x s i - x s j)
  have hRow (i : Fin (q s)) : (∑ j : Σ t, Fin (q t), if (⟨s, i⟩ : Σ t, Fin (q t)) = j then (0 : ℝ)
      else (inputLivePairWeight (wL v) (wM v) (embedInputSpecies L M q x ⟨s, i⟩)
        (embedInputSpecies L M q x j)).toReal) = ∑ j : Fin (q s), G i j := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single s _ (fun h ↦ (h (Finset.mem_univ s)).elim)]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j <;> cases s <;> simp [embedInputSpecies, insertSpecies, inputLivePairWeight,
        tagRoute, livePairWeight, G, b, hij, inputSpeciesBox, inputSpeciesSide, boundedTorusPairWeight,
        ENNReal.toReal_ofReal (v.periodize_nonneg _ _)] <;> rfl
    · intro t _ hts
      apply Finset.sum_eq_zero
      intro j _
      have hne : (⟨s, i⟩ : Σ t, Fin (q t)) ≠ ⟨t, j⟩ := fun h ↦ hts (congrArg Sigma.fst h).symm
      rw [ite_eq_right hne]
      rcases s with (_ | s) <;> rcases t with (_ | t)
      · exact (hts rfl).elim
      · rfl
      · rfl
      · have hst : s ≠ t := fun h ↦ hts (h ▸ rfl)
        simp [embedInputSpecies, insertSpecies, inputLivePairWeight, tagRoute, livePairWeight, hst]
  rw [Finset.sum_congr rfl (fun i _ ↦ hRow i)]
  exact exchangeFillingOrderedPairs_periodize_eq_twice b v (x s)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The simultaneous normalized input product reads the sum of the full
pair energies of its actual independent factors. -/
theorem integral_symmetricProductInput_orderedSameSpeciesPairs {m : ℕ}
    (q : Option C → ℕ) (E : (Σ t, Fin (q t)) ≃ Fin (m + 1)) (u : ∀ t, Jet (inputSpeciesBox L M q t))
    (hu : ∀ t, IsBosonic (inputSpeciesBox L M q t) (u t).1) (hNorm : ∀ t, ‖(u t).1‖ = 1)
    (v : BoundedRepulsion) :
    (∫ z, nativeOrderedLivePairEnergy (wL v) (wM v) (tagRoute false ∘ z) *
      ‖(symmetricProductJetAt L M q E u).1 z‖ ^ 2 ∂Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)) =
      ∑ s : Option C, 2 * ∫ x : Configuration (inputSpeciesBox L M q s),
        (Interaction.bounded v).pairEnergy (inputSpeciesBox L M q s) x * ‖(u s).1 x‖ ^ 2 := by
  let Idx := Fin (m + 1)
  let J := Σ t, Fin (q t)
  let Z := InputSpeciesConfigurations L M q
  let μ₀ := Measure.pi (fun _ : J ↦ inputVolume C L M)
  let ν := Measure.pi (fun _ : Idx ↦ inputVolume C L M)
  let G := inputOrderedSameSpeciesPairs (C := C) (L := L) (M := M) (J := Idx) v
  let g := inputOrderedSameSpeciesPairs (C := C) (L := L) (M := M) (J := J) v
  let f (x : Z) : ℂ := ∏ t, (u t).1 (x t)
  obtain ⟨DL, hDL, hWL⟩ := v.periodize_bounded L
  obtain ⟨DM, hDM, hWM⟩ := v.periodize_bounded M
  let D := max DL DM
  have hD : 0 ≤ D := hDL.trans (le_max_left _ _)
  have hB (x y : X) : (inputLivePairWeight (wL v) (wM v) x y).toReal ≤ D := by
    rcases x with (x | ⟨c, x⟩) <;> rcases y with (y | ⟨d, y⟩)
    · exact ((ENNReal.toReal_ofReal (v.periodize_nonneg _ _)).le.trans (hWL _)).trans (le_max_left _ _)
    · exact hD
    · exact hD
    · by_cases hcd : c = d
      · simp only [inputLivePairWeight, tagRoute, livePairWeight, hcd, ite_true, boundedTorusPairWeight,
          ENNReal.toReal_ofReal (v.periodize_nonneg _ _)]
        exact (hWM _).trans (le_max_right _ _)
      · simpa only [inputLivePairWeight, tagRoute, livePairWeight, hcd, ite_false, ENNReal.toReal_zero] using hD
  have hG₀ (z : Idx → X) : 0 ≤ G z := by
    exact Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ by split <;> positivity))
  have hG₁ (z : Idx → X) : G z ≤ ∑ _ : Idx, ∑ _ : Idx, D := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · simp [hij, hD]
    · simp only [hij, ite_false]
      exact hB _ _
  have hG : Measurable G := measurable_inputOrderedSameSpeciesPairs v
  have hGmem : MemLp (fun z ↦ (G z : ℂ)) ∞ ν := MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp hG).aestronglyMeasurable _
    (Eventually.of_forall (fun z ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ z)]; exact hG₁ z))
  have hg : Measurable g := measurable_inputOrderedSameSpeciesPairs v
  have hf : Measurable f := Finset.measurable_prod _ (fun t _ ↦
    (Lp.stronglyMeasurable (u t).1).measurable.comp (measurable_pi_apply t))
  have hExt : Measurable (extendInputSpecies L M q f) :=
    (hf.comp (measurePreserving_projectInputSpecies L M q).measurable).indicator (measurableSet_inputSpeciesBranch L M q)
  let P (t : Option C) := (Interaction.bounded v).pairEnergy (inputSpeciesBox L M q t)
  let A (s t : Option C) (x : Configuration (inputSpeciesBox L M q t)) :=
    if t = s then (2 * P t x) * ‖(u t).1 x‖ ^ 2 else ‖(u t).1 x‖ ^ 2
  have hTerm (s : Option C) : Integrable (fun x : Z ↦ ∏ t, A s t (x t)) (inputSpeciesConfigurationVolume L M q) := by
    refine Integrable.fintype_prod_dep (μ := fun t ↦ (volume : Measure (Configuration (inputSpeciesBox L M q t)))) ?_
    intro t
    by_cases h : t = s
    · obtain ⟨D', _, hD'⟩ := (Interaction.bounded v).pairEnergy_bounded (inputSpeciesBox L M q t)
      simpa only [A, ite_eq_left h, mul_assoc] using (integrable_weighted_norm_sq (P t)
        ((Interaction.bounded v).measurable_pairEnergy _) ((Interaction.bounded v).pairEnergy_nonneg _) hD' (u t).1).const_mul 2
    · simpa only [A, ite_eq_right h] using (Lp.memLp (u t).1).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hTermEq (s : Option C) (x : Z) :
      (2 * P s (x s)) * ‖f x‖ ^ 2 = ∏ t, A s t (x t) := by
    have hRest : (∏ t ∈ Finset.univ.erase s, ‖(u t).1 (x t)‖ ^ 2) = ∏ t ∈ Finset.univ.erase s, A s t (x t) := by
      exact Finset.prod_congr rfl (fun t ht ↦ (ite_eq_right (Finset.ne_of_mem_erase ht)).symm)
    calc
      _ = (2 * P s (x s)) * ∏ t : Option C, ‖(u t).1 (x t)‖ ^ 2 := by
        rw [show ‖f x‖ = ∏ t, ‖(u t).1 (x t)‖ from norm_prod _ _, ← Finset.prod_pow]
      _ = A s s (x s) * ∏ t ∈ Finset.univ.erase s, A s t (x t) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), hRest,
          show A s s (x s) = (2 * P s (x s)) * ‖(u s).1 (x s)‖ ^ 2 from ite_eq_left rfl]
        ring
      _ = _ := Finset.mul_prod_erase _ (fun t ↦ A s t (x t)) (Finset.mem_univ s)
  calc
    _ = ∫ z, G z * ‖orderedProductInputRep L M q E u z‖ ^ 2 ∂ν :=
      integral_symmetricProductJetAt_weightedPosition_eq L M q E u hu G hGmem (inputOrderedSameSpeciesPairs_comp v)
    _ = ∫ z, g z * ‖extendInputSpecies L M q f z‖ ^ 2 ∂μ₀ := by
      have hE := measurePreserving_inputLabelReindex L M q E
      simp_rw [← show ∀ z : Idx → X, g (z ∘ E) = G z from inputOrderedSameSpeciesPairs_comp v E, orderedProductInputRep]
      exact (integral_map hE.measurable.aemeasurable (hg.mul (hExt.norm.pow_const 2)).aestronglyMeasurable).symm.trans
        (congrArg (fun μ : Measure (J → X) ↦ ∫ z, g z * ‖extendInputSpecies L M q f z‖ ^ 2 ∂μ) hE.map_eq)
    _ = ∫ x : Z, g (embedInputSpecies L M q x) * ‖f x‖ ^ 2 ∂inputSpeciesConfigurationVolume L M q :=
      integral_extendInputSpecies_position L M q f hf g hg
    _ = ∫ x : Z, ∑ s : Option C, ∏ t, A s t (x t) ∂inputSpeciesConfigurationVolume L M q := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x ↦ by
        change g (embedInputSpecies L M q x) * ‖f x‖ ^ 2 = ∑ s, ∏ t, A s t (x t)
        rw [show g (embedInputSpecies L M q x) = _ from inputOrderedSameSpeciesPairs_embed q v x, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun s _ ↦ hTermEq s x))
    _ = ∑ s : Option C, ∏ t, ∫ x : Configuration (inputSpeciesBox L M q t), A s t x := by
      rw [integral_finsetSum _ (fun s _ ↦ hTerm s)]
      exact Finset.sum_congr rfl (fun s _ ↦ integral_fintype_prod_eq_prod (A s))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      have hOther : (∏ t ∈ Finset.univ.erase s, ∫ x : Configuration (inputSpeciesBox L M q t), A s t x) = 1 := by
        apply Finset.prod_eq_one
        intro t ht
        simp only [A, ite_eq_right (Finset.ne_of_mem_erase ht), integral_lp_norm_sq, hNorm t, one_pow]
      rw [hOther, mul_one]
      simp only [A, ite_eq_left rfl, mul_assoc, integral_const_mul, P]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
