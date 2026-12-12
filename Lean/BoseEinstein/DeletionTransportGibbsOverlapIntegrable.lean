import BoseEinstein.DeletionTransportGibbsPartitionPositivity

/-! # Integrability of finite Gibbs overlap integrands -/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

/-- The section partition is measurable in the frozen configuration. -/
theorem measurable_deletionSectionPartition {J : Type*} [DecidableEq J]
    {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, SigmaFinite (μ j)] (S : Finset J)
    {F : ((j : J) → Ω j) → ℝ} (hF : Measurable F) :
    Measurable (deletionSectionPartition μ S F) := by
  have hUpdate : Measurable (fun p : ((j : J) → Ω j) × ((j : S) → Ω j) ↦
      deletionSectionUpdate S p.1 p.2) := measurable_updateFinset'
  exact (hF.comp hUpdate).stronglyMeasurable.integral_prod_right'.measurable

variable {J X : Type*} {V : J → Type*} [Fintype J] [∀ j, Fintype (V j)]
  [MeasurableSpace X]

/-- Measurable site weights and edge factors give a measurable Gibbs weight. -/
theorem measurable_deletionGibbsWeight
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hf : ∀ j a, Measurable (f j a))
    (hH : Measurable (Function.uncurry H)) : Measurable (deletionGibbsWeight E f H) := by
  have hCoord (a : Σ j, V j) : Measurable (fun u : (j : J) → V j → X ↦ u a.1 a.2) :=
    (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
  exact (Finset.measurable_prod _ (fun a _ ↦ (hf a.1 a.2).comp (hCoord a))).mul
    (Finset.measurable_prod _ (fun e _ ↦ hH.comp ((hCoord e.1).prodMk (hCoord e.2))))

private theorem measurable_deletionHardEdge
    (bad : X → X → Prop) [DecidableRel bad] (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) :
    Measurable (Function.uncurry (fun x y ↦ if bad x y then (0 : ℝ) else 1)) :=
  measurable_const.piecewise hBad measurable_const

omit [MeasurableSpace X] in
private theorem deletionGibbsWeight_nonneg
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hf : ∀ j a x, 0 ≤ f j a x) (hH : ∀ x y, 0 ≤ H x y)
    (u : (j : J) → V j → X) : 0 ≤ deletionGibbsWeight E f H u :=
  mul_nonneg (Finset.prod_nonneg fun a _ ↦ hf a.1 a.2 _)
    (Finset.prod_nonneg fun _ _ ↦ hH _ _)

omit [MeasurableSpace X] in
private theorem deletionGibbsWeight_le_empty
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hf : ∀ j a x, 0 ≤ f j a x) (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1)
    (u : (j : J) → V j → X) : deletionGibbsWeight E f H u ≤ deletionGibbsWeight ∅ f H u := by
  simp only [deletionGibbsWeight, Finset.prod_empty, mul_one]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun a _ ↦ hf a.1 a.2 _)
    (Finset.prod_le_one₀ (fun _ _ ↦ (hH _ _).1) (fun _ _ ↦ (hH _ _).2))

/-- The product of integrable site weights dominates the Gibbs weight. -/
theorem integrable_deletionGibbsWeight
    (μ : Measure X) [SigmaFinite μ]
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) (hf : ∀ j a, Integrable (f j a) μ) (hfMeas : ∀ j a, Measurable (f j a))
    (hf₀ : ∀ j a x, 0 ≤ f j a x) (hH : Measurable (Function.uncurry H))
    (hH₀₁ : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1) :
    Integrable (deletionGibbsWeight E f H)
      (Measure.pi fun j ↦ Measure.pi fun _ : V j ↦ μ) := by
  have hDom : Integrable (deletionGibbsWeight ∅ f H)
      (Measure.pi fun j ↦ Measure.pi fun _ : V j ↦ μ) := by
    have hEmpty : deletionGibbsWeight ∅ f H = fun u ↦ ∏ j, ∏ a, f j a (u j a) := by
      funext u
      simp only [deletionGibbsWeight, Finset.prod_empty, mul_one, Fintype.prod_sigma]
    rw [hEmpty]
    exact Integrable.fintype_prod_dep fun j ↦ Integrable.fintype_prod_dep (hf j)
  exact hDom.mono_nonneg (measurable_deletionGibbsWeight E f H hfMeas hH).aestronglyMeasurable
    (Eventually.of_forall (deletionGibbsWeight_nonneg E f H hf₀ fun x y ↦ (hH₀₁ x y).1))
    (Eventually.of_forall (deletionGibbsWeight_le_empty E f H hf₀ hH₀₁))

variable [DecidableEq J] [DecidableEq (Σ j, V j)]

private theorem deletionGibbsSectionPartition_empty
    (μ : Measure X) [SigmaFinite μ] (S : Finset J) (u : (j : J) → V j → X)
    (f : (j : J) → V j → X → ℝ) (H : X → X → ℝ)
    (hNorm : ∀ j a, (∫ x, f j a x ∂μ) = 1) :
    deletionSectionPartition (fun j ↦ Measure.pi (fun _ : V j ↦ μ)) S
      (deletionGibbsWeight ∅ f H) u =
        ∏ a ∈ Finset.univ \ deletionPositionsInBlocks S, f a.1 a.2 (u a.1 a.2) := by
  rw [deletionGibbsSectionPartition_eq_position]
  conv_lhs =>
    arg 3
    ext w
    simp only [deletionPositionGibbsWeight, Finset.prod_empty, mul_one]
  rw [deletionSectionPartition_prod]
  simp only [hNorm, Finset.prod_const_one, mul_one]

private theorem deletionGibbsSectionLikelihood_le_of_dominated
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset J) (u : (j : J) → V j → X)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : ∀ j a, Integrable (f j a) μ) (hg : ∀ j a, Integrable (g j a) μ)
    (hfNorm : ∀ j a, (∫ x, f j a x ∂μ) = 1) (hgNorm : ∀ j a, (∫ x, g j a x ∂μ) = 1)
    (hf₀ : ∀ j a x, 0 ≤ f j a x) (hg₀ : ∀ j a x, 0 ≤ g j a x) {M v ε K : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM : ∀ j a, ∀ᵐ x ∂μ, g j a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a : Σ j, V j, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε)
    (hε₁ : ε < 1) (hOutside : ∀ j ∉ S, ∀ a, g j a = f j a)
    (hDom : ∀ j a x, g j a x ≤ K * f j a x)
    (hu : deletionGibbsWeight E f (fun x y ↦ if bad x y then 0 else 1) u ≠ 0) :
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ μ)
    let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
    deletionSectionLikelihood μB S (deletionGibbsWeight E f H) (deletionGibbsWeight E g H) u
      ≤ ((1 - ε) ^ E.card)⁻¹ * K ^ Fintype.card (Σ j, V j) := by
  intro μB H
  let θ := (1 - ε) ^ E.card
  have hθ : 0 < θ := pow_pos (sub_pos.mpr hε₁) _
  have hH₀₁ (x y : X) : 0 ≤ H x y ∧ H x y ≤ 1 := by
    dsimp only [H]
    split <;> norm_num
  have hPt : deletionGibbsWeight E g H u ≤ K ^ Fintype.card (Σ j, V j) *
      deletionGibbsWeight E f H u := by
    have hProd : (∏ a : Σ j, V j, g a.1 a.2 (u a.1 a.2)) ≤
        ∏ a : Σ j, V j, K * f a.1 a.2 (u a.1 a.2) :=
      Finset.prod_le_prod₀ (fun a _ ↦ hg₀ a.1 a.2 _) (fun a _ ↦ hDom a.1 a.2 _)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hProd
    unfold deletionGibbsWeight
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hProd (Finset.prod_nonneg fun _ _ ↦ (hH₀₁ _ _).1)
  have hF : 0 < deletionGibbsWeight E f H u :=
    lt_of_le_of_ne (deletionGibbsWeight_nonneg E f H hf₀ (fun x y ↦ (hH₀₁ x y).1) u) hu.symm
  have hZGe : 0 < deletionSectionPartition μB S (deletionGibbsWeight E g H) u :=
    (deletionGibbsTiltSectionPartitions_pos μ S u E f g bad hNoLoop hBad hSym hg hgNorm
      hf₀ hg₀ hM₀ hM hv hVol hD hSmall hε hε₁ hOutside hu).1
  have hEq : deletionSectionPartition μB S (deletionGibbsWeight ∅ g H) u =
      deletionSectionPartition μB S (deletionGibbsWeight ∅ f H) u := by
    rw [deletionGibbsSectionPartition_empty μ S u g H hgNorm,
      deletionGibbsSectionPartition_empty μ S u f H hfNorm]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    exact congrFun (hOutside a.1 (fun h ↦ (Finset.mem_sdiff.mp ha).2
      ((mem_deletionPositionsInBlocks S a).2 h)) a.2) _
  have hUpper : deletionSectionPartition μB S (deletionGibbsWeight E f H) u ≤
      deletionSectionPartition μB S (deletionGibbsWeight ∅ f H) u :=
    integral_mono (integrable_deletionGibbsSectionWeight μ S u E f bad (fun j _ ↦ hf j) hBad)
      (integrable_deletionGibbsSectionWeight μ S u ∅ f bad (fun j _ ↦ hf j) hBad)
      (fun w ↦ deletionGibbsWeight_le_empty E f H hf₀ hH₀₁ (deletionSectionUpdate S u w))
  have hLower : θ * deletionSectionPartition μB S (deletionGibbsWeight ∅ g H) u ≤
      deletionSectionPartition μB S (deletionGibbsWeight E g H) u := by
    rw [deletionGibbsSectionPartition_eq_position, deletionGibbsSectionPartition_eq_position]
    have h := deletionPositionGibbsSectionPartition_ge_of_edgeRemoval μ (deletionPositionsInBlocks S)
      (fun a ↦ u a.1 a.2) E ∅ (Finset.empty_subset E) (fun a ↦ g a.1 a.2) bad hNoLoop hBad hSym
      (fun a ↦ hg a.1 a.2) (fun a ↦ hgNorm a.1 a.2) (fun a ↦ hg₀ a.1 a.2) hM₀
      (fun a ↦ hM a.1 a.2) hv hVol (fun a _ ↦ hD a) hSmall hε hε₁.le
      (fun e he _ _ ↦ deletionGibbsWeight_not_bad_of_ne_zero E f bad u hu e (Finset.mem_sdiff.mp he).1)
    simpa only [θ, Finset.sdiff_empty] using h
  have hFrac : deletionSectionPartition μB S (deletionGibbsWeight E f H) u /
      deletionSectionPartition μB S (deletionGibbsWeight E g H) u ≤ θ⁻¹ := by
    apply (div_le_iff₀ hZGe).2
    calc
      _ ≤ deletionSectionPartition μB S (deletionGibbsWeight ∅ g H) u := hEq.symm ▸ hUpper
      _ = θ⁻¹ * (θ * deletionSectionPartition μB S (deletionGibbsWeight ∅ g H) u) := by
        rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLower (inv_nonneg.mpr hθ.le)
  have hRatio : deletionGibbsWeight E g H u / deletionGibbsWeight E f H u ≤
      K ^ Fintype.card (Σ j, V j) := (div_le_iff₀ hF).2 hPt
  exact mul_le_mul hFrac hRatio
    (div_nonneg (deletionGibbsWeight_nonneg E g H hg₀ (fun x y ↦ (hH₀₁ x y).1) u) hF.le)
    (inv_nonneg.mpr hθ.le)

/-- Each section likelihood is uniformly bounded on the original support.
Their product times the normalized Gibbs density is therefore integrable. -/
theorem integrable_deletionGibbsOverlapIntegrand
    (μ : Measure X) [IsFiniteMeasure μ] (A B : Finset J)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f g₁ g₂ : (j : J) → V j → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hNoLoop : ∀ t ∈ E, t.1 ≠ t.2)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSym : ∀ x y, bad x y ↔ bad y x)
    (hf : ∀ j a, Integrable (f j a) μ) (hg₁ : ∀ j a, Integrable (g₁ j a) μ)
    (hg₂ : ∀ j a, Integrable (g₂ j a) μ)
    (hfMeas : ∀ j a, Measurable (f j a)) (hg₁Meas : ∀ j a, Measurable (g₁ j a))
    (hg₂Meas : ∀ j a, Measurable (g₂ j a))
    (hfNorm : ∀ j a, (∫ x, f j a x ∂μ) = 1) (hg₁Norm : ∀ j a, (∫ x, g₁ j a x ∂μ) = 1)
    (hg₂Norm : ∀ j a, (∫ x, g₂ j a x ∂μ) = 1)
    (hf₀ : ∀ j a x, 0 ≤ f j a x) (hg₁₀ : ∀ j a x, 0 ≤ g₁ j a x)
    (hg₂₀ : ∀ j a x, 0 ≤ g₂ j a x) {M v ε K₁ K₂ : ℝ} {d : ℕ}
    (hM₀ : 0 ≤ M) (hM₁ : ∀ j a, ∀ᵐ x ∂μ, g₁ j a x ≤ M)
    (hM₂ : ∀ j a, ∀ᵐ x ∂μ, g₂ j a x ≤ M)
    (hv : 0 ≤ v) (hVol : ∀ y, μ.real {x | bad x y} ≤ v)
    (hD : ∀ a : Σ j, V j, (deletionIncidentEdges E a).card ≤ d)
    (hSmall : 0 < 1 - M * ((d : ℝ) * v)) (hε : M * v / (1 - M * ((d : ℝ) * v)) ≤ ε)
    (hε₁ : ε < 1)
    (hOutside₁ : ∀ j ∉ A, ∀ a, g₁ j a = f j a) (hOutside₂ : ∀ j ∉ B, ∀ a, g₂ j a = f j a)
    (hDom₁ : ∀ j a x, g₁ j a x ≤ K₁ * f j a x) (hDom₂ : ∀ j a x, g₂ j a x ≤ K₂ * f j a x) :
    let μB := fun j ↦ Measure.pi (fun _ : V j ↦ μ)
    let H : X → X → ℝ := fun x y ↦ if bad x y then 0 else 1
    Integrable (deletionGibbsOverlapIntegrand μB A B
      (deletionGibbsWeight E f H) (deletionGibbsWeight E g₁ H) (deletionGibbsWeight E g₂ H))
      (Measure.pi μB) := by
  intro μB H
  let F := deletionGibbsWeight E f H
  let G₁ := deletionGibbsWeight E g₁ H
  let G₂ := deletionGibbsWeight E g₂ H
  let D := deletionNormalizedDensity (Measure.pi μB) F
  let L₁ := deletionSectionLikelihood μB A F G₁
  let L₂ := deletionSectionLikelihood μB B F G₂
  let C (K : ℝ) := ((1 - ε) ^ E.card)⁻¹ * K ^ Fintype.card (Σ j, V j)
  have hH := measurable_deletionHardEdge bad hBad
  have hH₀₁ (x y : X) : 0 ≤ H x y ∧ H x y ≤ 1 := by
    dsimp only [H]
    split <;> norm_num
  have hF := measurable_deletionGibbsWeight E f H hfMeas hH
  have hG₁ := measurable_deletionGibbsWeight E g₁ H hg₁Meas hH
  have hG₂ := measurable_deletionGibbsWeight E g₂ H hg₂Meas hH
  have hF₀ := deletionGibbsWeight_nonneg E f H hf₀ fun x y ↦ (hH₀₁ x y).1
  have hD₀ (u : (j : J) → V j → X) : 0 ≤ D u :=
    div_nonneg (hF₀ u) (integral_nonneg hF₀)
  have hL₀ (S : Finset J) {G : ((j : J) → V j → X) → ℝ} (hG₀ : ∀ w, 0 ≤ G w)
      (u : (j : J) → V j → X) : 0 ≤ deletionSectionLikelihood μB S F G u :=
    mul_nonneg (div_nonneg (integral_nonneg fun w ↦ hF₀ (deletionSectionUpdate S u w))
      (integral_nonneg fun w ↦ hG₀ (deletionSectionUpdate S u w))) (div_nonneg (hG₀ u) (hF₀ u))
  have hLₘ (S : Finset J) {G : ((j : J) → V j → X) → ℝ} (hG : Measurable G) :
      Measurable (deletionSectionLikelihood μB S F G) :=
    ((measurable_deletionSectionPartition μB S hF).div
      (measurable_deletionSectionPartition μB S hG)).mul (hG.div hF)
  have hMeas : Measurable (deletionGibbsOverlapIntegrand μB A B F G₁ G₂) :=
    ((hF.div_const _).mul (hLₘ A hG₁)).mul (hLₘ B hG₂)
  have hInt : Integrable (fun u ↦ (C K₁ * C K₂) * D u) (Measure.pi μB) :=
    ((integrable_deletionGibbsWeight μ E f H hf hfMeas hf₀ hH hH₀₁).div_const _).const_mul _
  have hL₁₀ u : 0 ≤ L₁ u :=
    hL₀ A (deletionGibbsWeight_nonneg E g₁ H hg₁₀ fun x y ↦ (hH₀₁ x y).1) u
  have hL₂₀ u : 0 ≤ L₂ u :=
    hL₀ B (deletionGibbsWeight_nonneg E g₂ H hg₂₀ fun x y ↦ (hH₀₁ x y).1) u
  refine hInt.mono_nonneg hMeas.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ mul_nonneg (mul_nonneg (hD₀ u) (hL₁₀ u)) (hL₂₀ u)) ?_
  filter_upwards with u
  by_cases hu : F u = 0
  · have hZero : D u = 0 := by
      change F u / _ = 0
      rw [hu, zero_div]
    change D u * L₁ u * L₂ u ≤ (C K₁ * C K₂) * D u
    simp only [hZero, zero_mul, mul_zero, le_refl]
  have hL₁ : L₁ u ≤ C K₁ :=
    deletionGibbsSectionLikelihood_le_of_dominated μ A u E f g₁ bad hNoLoop hBad hSym
      hf hg₁ hfNorm hg₁Norm hf₀ hg₁₀ hM₀ hM₁ hv hVol hD hSmall hε hε₁ hOutside₁ hDom₁ hu
  have hL₂ : L₂ u ≤ C K₂ :=
    deletionGibbsSectionLikelihood_le_of_dominated μ B u E f g₂ bad hNoLoop hBad hSym
      hf hg₂ hfNorm hg₂Norm hf₀ hg₂₀ hM₀ hM₂ hv hVol hD hSmall hε hε₁ hOutside₂ hDom₂ hu
  calc
    D u * L₁ u * L₂ u ≤ D u * C K₁ * C K₂ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL₁ (hD₀ u)) hL₂ (hL₂₀ u)
        (mul_nonneg (hD₀ u) ((hL₁₀ u).trans hL₁))
    _ = (C K₁ * C K₂) * D u := by ring

end
end BoseEinstein
