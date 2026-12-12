import BoseEinstein.DeletionTransportGibbsSiteSlice
import BoseEinstein.DeletionTransportSectionProducts
import BoseEinstein.DeletionTransportSiteFubini

/-!
# One-edge Gibbs losses on a conditional section

Apply the single-site estimate at a selected endpoint, then integrate over
the other selected positions. An edge between two fixed positions leaves
the section unchanged whenever those positions satisfy the exclusion.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- A hard-exclusion Gibbs weight on a section is integrable when each
selected site weight is integrable. -/
theorem integrable_deletionPositionGibbsSectionWeight
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset I) (u : I → X)
    (T : Finset (I × I)) (f : I → X → ℝ) (bad : X → X → Prop) [DecidableRel bad]
    (hf : ∀ a ∈ S, Integrable (f a) μ)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) :
    Integrable (fun v ↦ deletionPositionGibbsWeight T f
        (fun x y ↦ if bad x y then 0 else 1) (deletionSectionUpdate S u v))
      (Measure.pi fun _ : S ↦ μ) := by
  let P (v : S → X) := (∏ a ∈ Finset.univ \ S, f a (u a)) * ∏ a : S, f a (v a)
  have hP : Integrable P (Measure.pi fun _ : S ↦ μ) :=
    (Integrable.fintype_prod_dep (fun a : S ↦ hf a a.property)).const_mul _
  let A : Set (S → X) := {v | ∀ e ∈ T,
    ¬ bad (deletionSectionUpdate S u v e.1) (deletionSectionUpdate S u v e.2)}
  have hU : Measurable (deletionSectionUpdate S u) := by
    change Measurable (Function.updateFinset u S)
    exact measurable_updateFinset
  have hA : MeasurableSet A := by
    have hEq : A = ⋂ e ∈ T, {v | ¬ bad (deletionSectionUpdate S u v e.1)
        (deletionSectionUpdate S u v e.2)} := by
      ext v
      simp [A]
    rw [hEq]
    refine MeasurableSet.biInter T.countable_toSet fun e _ ↦ ?_
    exact (((measurable_pi_apply e.1).comp hU).prodMk
      ((measurable_pi_apply e.2).comp hU)) hBad.compl
  convert hP.indicator hA using 1
  funext v
  have hProd : (∏ a, f a (deletionSectionUpdate S u v a)) = P v := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    change _ = (∏ a ∈ Finset.univ \ S, f a (u a)) * ∏ a : S, f a (v a)
    congr 1
    · exact Finset.prod_congr rfl fun a ha ↦ by
        rw [deletionSectionUpdate_exterior S u v (Finset.mem_sdiff.mp ha).2]
    · rw [← Finset.prod_attach S]
      exact Finset.prod_congr rfl fun a _ ↦ by rw [deletionSectionUpdate_selected]
  rw [deletionPositionGibbsWeight, hProd]
  by_cases hv : v ∈ A
  · rw [Set.indicator_of_mem hv, Finset.prod_eq_one (fun e he ↦ ite_eq_right (hv e he)), mul_one]
  · have hex : ∃ e ∈ T, bad (deletionSectionUpdate S u v e.1)
        (deletionSectionUpdate S u v e.2) := by
      by_contra! h
      exact hv h
    obtain ⟨e, he, hbad⟩ := hex
    have hZero : (if bad (deletionSectionUpdate S u v e.1)
        (deletionSectionUpdate S u v e.2) then (0 : ℝ) else 1) = 0 := ite_eq_left hbad
    rw [Set.indicator_of_notMem hv, Finset.prod_eq_zero he hZero, mul_zero]

omit [Fintype I] [MeasurableSpace X] in
private theorem deletionSectionUpdate_siteInsert (S : Finset I) (u : I → X) (a : S)
    (rest : {b : S // b ≠ a} → X) (x y : X) :
    deletionSectionUpdate S u (deletionSiteInsert a rest y) =
      Function.update (deletionSectionUpdate S u (deletionSiteInsert a rest x)) a.val y := by
  funext b
  by_cases hb : b = a.val
  · subst b
    rw [Function.update_self, deletionSectionUpdate_selected S u _ a, deletionSiteInsert_self]
  · rw [Function.update_of_ne hb]
    by_cases hS : b ∈ S
    · have hne : (⟨b, hS⟩ : S) ≠ a := fun h ↦ hb (congrArg Subtype.val h)
      simp [deletionSectionUpdate, hS, deletionSiteInsert_of_ne a _ _ hne]
    · simp [deletionSectionUpdate, hS]

omit [Fintype I] in
private theorem deletionSectionPartition_ge_of_site
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset I) (u : I → X) (a : S)
    {F G : (I → X) → ℝ} {c : ℝ}
    (hF : Integrable (fun v ↦ F (deletionSectionUpdate S u v)) (Measure.pi fun _ : S ↦ μ))
    (hG : Integrable (fun v ↦ G (deletionSectionUpdate S u v)) (Measure.pi fun _ : S ↦ μ))
    (hStep : ∀ w : I → X, c * (∫ x, F (Function.update w a.val x) ∂μ) ≤
      ∫ x, G (Function.update w a.val x) ∂μ) :
    c * deletionSectionPartition (fun _ : I ↦ μ) S F u ≤
      deletionSectionPartition (fun _ : I ↦ μ) S G u := by
  let split := deletionSiteSplit (X := X) a
  have hInv := (measurePreserving_deletionSiteSplit μ a).symm split
  have hF' := (hInv.integrable_comp_of_integrable hF).integral_prod_left.const_mul c
  have hG' := (hInv.integrable_comp_of_integrable hG).integral_prod_left
  rw [deletionSectionPartition, deletionSectionPartition, integral_deletionSiteInsert μ a hF,
    integral_deletionSiteInsert μ a hG, ← integral_const_mul]
  refine integral_mono hF' hG' fun rest ↦ ?_
  simpa only [← deletionSectionUpdate_siteInsert S u a rest (u a)] using
    hStep (deletionSectionUpdate S u (deletionSiteInsert a rest (u a)))

/-- Enforcing one edge loses at most the relative single-site loss in the
whole selected section, provided any new edge between fixed positions is
already satisfied. -/
theorem deletionPositionGibbsSectionPartition_insert_ge
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset I) (u : I → X)
    (T : Finset (I × I)) (f : I → X → ℝ) (bad : X → X → Prop) [DecidableRel bad]
    {e : I × I} (he : e ∉ T) (hNoLoop : ∀ t ∈ insert e T, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : ∀ a, Integrable (f a) μ) (hNorm : ∀ a, (∫ x, f a x ∂μ) = 1)
    (hf₀ : ∀ a x, 0 ≤ f a x) {M v ε : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM : ∀ a, ∀ᵐ x ∂μ, f a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a ∈ S, (deletionIncidentEdges T a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε)
    (hExterior : e.1 ∉ S → e.2 ∉ S → ¬ bad (u e.1) (u e.2)) :
    (1 - ε) * deletionSectionPartition (fun _ : I ↦ μ) S
      (deletionPositionGibbsWeight T f (fun x y ↦ if bad x y then 0 else 1)) u ≤
    deletionSectionPartition (fun _ : I ↦ μ) S
      (deletionPositionGibbsWeight (insert e T) f (fun x y ↦ if bad x y then 0 else 1)) u := by
  have hAtSite (a : S) (ha : e.1 = a.val ∨ e.2 = a.val) := by
    apply deletionSectionPartition_ge_of_site μ S u a
      (integrable_deletionPositionGibbsSectionWeight μ S u T f bad (fun b _ ↦ hf b) hBad)
      (integrable_deletionPositionGibbsSectionWeight μ S u (insert e T) f bad (fun b _ ↦ hf b) hBad)
    intro w
    exact deletionPositionGibbsPartition_update_ge μ T f bad w a he ha hNoLoop hBad hSym
      (hf a) (hNorm a) hf₀ hM₀ (hM a) hv hVol (hD a a.property) hSmall hε
  by_cases h1 : e.1 ∈ S
  · exact hAtSite ⟨e.1, h1⟩ (Or.inl rfl)
  by_cases h2 : e.2 ∈ S
  · exact hAtSite ⟨e.2, h2⟩ (Or.inr rfl)
  have hSame (w : S → X) :
      deletionPositionGibbsWeight (insert e T) f (fun x y ↦ if bad x y then 0 else 1)
          (deletionSectionUpdate S u w) =
        deletionPositionGibbsWeight T f (fun x y ↦ if bad x y then 0 else 1)
          (deletionSectionUpdate S u w) := by
    simp only [deletionPositionGibbsWeight, Finset.prod_insert he,
      deletionSectionUpdate_exterior S u w h1, deletionSectionUpdate_exterior S u w h2,
      ite_eq_right (hExterior h1 h2), one_mul]
  unfold deletionSectionPartition
  simp only [hSame]
  have hε₀ : 0 ≤ ε := (div_nonneg (mul_nonneg hM₀ hv) hSmall.le).trans hε
  apply mul_le_of_le_one_left ?_ (sub_le_self _ hε₀)
  exact integral_nonneg fun w ↦ mul_nonneg (Finset.prod_nonneg fun a _ ↦ hf₀ a _)
    (Finset.prod_nonneg fun _ _ ↦ by dsimp only; split <;> norm_num)

end
end BoseEinstein
