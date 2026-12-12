import BoseEinstein.DeletionTransportRouteAnchorIntegral
import BoseEinstein.DeletionTransportRouteDeletionCoordinates
import BoseEinstein.DeletionTransportProjectedTV

/-! # The conditional laws projected past either route endpoint -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]

private theorem map_normalizedDensity_split_fst
    {ρ : Measure Ω} {ν : Measure Y} {μ : Measure X} [SigmaFinite ν] [SigmaFinite μ]
    (split : Ω ≃ᵐ (Y × X)) (hSplit : MeasurePreserving split ρ (ν.prod μ))
    {F : Ω → ℝ} (hMeas : Measurable F) (h₀ : ∀ q, 0 ≤ F q) (hInt : Integrable F ρ) :
    (ρ.withDensity (fun q ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F q))).map (Prod.fst ∘ split) =
      ν.withDensity (fun y ↦ ENNReal.ofReal
        (deletionNormalizedDensity ν (fun y ↦ ∫ x, F (split.symm (y, x)) ∂μ) y)) := by
  let F' := F ∘ split.symm
  let f p := ENNReal.ofReal (deletionNormalizedDensity (ν.prod μ) F' p)
  have hF' : Measurable F' := hMeas.comp split.symm.measurable
  have hFInt' : Integrable F' (ν.prod μ) := (hSplit.symm split).integrable_comp_of_integrable hInt
  have hPart : (∫ p, F' p ∂(ν.prod μ)) = ∫ q, F q ∂ρ := (hSplit.symm split).integral_comp' F
  have hPull : f ∘ split = fun q ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F q) := by
    funext q
    simp only [f, Function.comp_apply, deletionNormalizedDensity, hPart]
    simp [F']
  have hd : Measurable f := (hF'.div_const _).ennreal_ofReal
  rw [← hPull, ← Measure.map_map measurable_fst split.measurable,
    map_withDensity_comp_of_preserving hSplit hd]
  change ((ν.prod μ).withDensity fun p ↦ ENNReal.ofReal
      (deletionNormalizedDensity (ν.prod μ) F' p)).map Prod.fst = _
  rw [deletionExteriorMeasure_eq_map_fst ν μ hF' (fun q ↦ h₀ (split.symm q)) hFInt']
  unfold deletionExteriorMeasure deletionExteriorDensity deletionNormalizedDensity
  rw [integral_prod F' hFInt']
  rfl

variable {I A : Type*} [Fintype I] [DecidableEq I]

theorem deletionCompleteGibbsWeight_properties {μ : Measure X} [SigmaFinite μ]
    (bad : X → X → Prop) [DecidableRel bad] (hBad : MeasurableSet {p : X × X | bad p.1 p.2})
    (f : I → X → ℝ) (hF : ∀ i, Measurable (f i)) (hInt : ∀ i, Integrable (f i) μ)
    (hF₀ : ∀ i x, 0 ≤ f i x) :
    Measurable (deletionCompleteGibbsWeight bad f) ∧
      Integrable (deletionCompleteGibbsWeight bad f) (Measure.pi fun _ : I ↦ μ) ∧
      (∀ v, 0 ≤ deletionCompleteGibbsWeight bad f v) := by
  let S := openArmClosedAllowed (I := I) Set.univ {p : X × X | ¬ bad p.1 p.2}
  have hS : MeasurableSet S := measurableSet_openArmClosedAllowed MeasurableSet.univ hBad.compl
  have hEq : deletionCompleteGibbsWeight bad f  = S.indicator (fun v ↦ ∏ i, f i (v i)) := by
    classical
    funext v
    rw [deletionCompleteGibbsWeight_eq_indicator, indicator_apply]
    simp [S, openArmClosedAllowed]
  rw [hEq]
  exact ⟨(Finset.measurable_prod _ (fun i _ ↦ (hF i).comp (measurable_pi_apply i))).indicator hS,
    (Integrable.fintype_prod_dep hInt).indicator hS,
    Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hF₀ _ _)⟩

private theorem map_deletionRouteWeight_fst {m : ℕ} (μ : Measure X) [IsFiniteMeasure μ]
    (split : (Fin (m + 1) → X) ≃ᵐ ((Fin m → X) × X))
    (hSplit : MeasurePreserving split (Measure.pi fun _ : Fin (m + 1) ↦ μ)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ))
    {F : (Fin (m + 1) → X) → ℝ} (hF : Measurable F) (h₀ : ∀ v, 0 ≤ F v)
    (hInt : Integrable F (Measure.pi fun _ : Fin (m + 1) ↦ μ))
    (bad : X → X → Prop) (fixed : Set X) (h : X → ℝ) (W : (Fin m → X) → ℝ)
    (hFactor : ∀ y z, F (split.symm (y,z)) = W y *
      (deletionRouteEndpointAllowed bad y).indicator (fixed.indicator h) z) :
    let ρ := Measure.pi fun _ : Fin (m + 1) ↦ μ
    let ν := Measure.pi fun _ : Fin m ↦ μ
    let w := fun y ↦ W y * deletionRouteAnchorFactor μ bad fixed h y
    (ρ.withDensity (fun q ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F q))).map (Prod.fst ∘ split) =
      ν.withDensity (fun y ↦ ENNReal.ofReal (deletionNormalizedDensity ν w y)) := by
  intro ρ ν w
  rw [map_normalizedDensity_split_fst split hSplit hF h₀ hInt]
  have hMarginal (y : Fin m → X) : (∫ z, F (split.symm (y, z)) ∂μ) = w y := by
    simp only [hFactor, integral_const_mul, w, deletionRouteAnchorFactor]
  simp_rw [hMarginal]
  rfl

/-- Delete the initial label in Change 1 and the final label in Change 2.
Both marginal densities use the same surviving Gibbs weight, multiplied
by their respective single-site endpoint factor. -/
theorem deletionRouteProjectedLaws {m : ℕ} (μ : Measure X) [IsFiniteMeasure μ]
    (mark : Fin (m + 1) ↪ A) (f : A → X → ℝ) (g : Fin m → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad]
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSymm : ∀ x y, bad x y ↔ bad y x)
    {fixed : Set X} (hFixed : MeasurableSet fixed)
    (hf : ∀ a, Measurable (f a) ∧ Integrable (f a) μ ∧ ∀ x, 0 ≤ f a x)
    (hg : ∀ i, Measurable (g i) ∧ Integrable (g i) μ ∧ ∀ x, 0 ≤ g i x) :
    let ρ := Measure.pi fun _ : Fin (m + 1) ↦ μ
    let ν := Measure.pi fun _ : Fin m ↦ μ
    let W := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i))
    let F₁ := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange1 mark f g (mark i)))
    let F₂ := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange2 mark f g (mark i)))
    let q₁ := deletionNormalizedDensity ν
      (fun y ↦ W y * deletionRouteAnchorFactor μ bad fixed (f (mark 0)) y)
    let q₂ := deletionNormalizedDensity ν
      (fun y ↦ W y * deletionRouteAnchorFactor μ bad fixed (f (mark (Fin.last m))) y)
    ((ρ.withDensity fun z ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F₁ z)).map Fin.tail =
      ν.withDensity (fun y ↦ ENNReal.ofReal (q₁ y))) ∧
    ((ρ.withDensity fun z ↦ ENNReal.ofReal (deletionNormalizedDensity ρ F₂ z)).map Fin.init =
      ν.withDensity (fun y ↦ ENNReal.ofReal (q₂ y))) := by
  intro ρ ν W F₁ F₂ q₁ q₂
  have hBase := deletionRouteChanges_inherit mark f g
    (fun _ w ↦ Measurable w ∧ Integrable w μ ∧ ∀ x, 0 ≤ w x) hf (fun i ↦ hg i) (fun i ↦ hg i)
  have hProps (t : A → X → ℝ) (ht : ∀ a, Measurable (t a) ∧ Integrable (t a) μ ∧ ∀ x, 0 ≤ t a x) :=
    deletionCompleteGibbsWeight_properties (μ := μ) bad hBad (fun i ↦ fixed.indicator (t (mark i)))
      (fun i ↦ (ht (mark i)).1.indicator hFixed) (fun i ↦ (ht (mark i)).2.1.indicator hFixed)
      (fun i ↦ Set.indicator_nonneg (fun x _ ↦ (ht (mark i)).2.2 x))
  obtain ⟨hF₁, hInt₁, h₁⟩ := hProps _ hBase.1
  obtain ⟨hF₂, hInt₂, h₂⟩ := hProps _ hBase.2
  constructor
  · exact map_deletionRouteWeight_fst μ (deletionRouteSplitFirst m)
      (measurePreserving_deletionRouteSplitFirst μ m) hF₁ h₁ hInt₁ bad fixed (f (mark 0)) W
      (fun y z ↦ by
        rw [deletionRouteSplitFirst_symm_apply]
        exact deletionRouteChange1_weight_cons bad hSymm mark f g fixed y z)
  · have hInit : Prod.fst ∘ deletionRouteSplitLast (X := X) m = Fin.init := by
      funext z
      simp only [Function.comp_apply, deletionRouteSplitLast_apply]
    rw [← hInit]
    exact map_deletionRouteWeight_fst μ (deletionRouteSplitLast m)
      (measurePreserving_deletionRouteSplitLast μ m) hF₂ h₂ hInt₂ bad fixed (f (mark (Fin.last m))) W
      (fun y z ↦ by
        rw [deletionRouteSplitLast_symm_apply]
        exact deletionRouteChange2_weight_snoc bad hSymm mark f g fixed y z)

/-- The distance between the two projected conditional densities depends
only on the loss for the two deleted coordinates. -/
theorem deletionRouteProjectedDensities_distance_le {m : ℕ} (μ : Measure X) [IsFiniteMeasure μ]
    (mark : Fin (m + 1) ↪ A) (f : A → X → ℝ) (g : Fin m → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad] (hBad : MeasurableSet {p : X × X | bad p.1 p.2})
    {fixed : Set X} (hFixed : MeasurableSet fixed)
    (hg : ∀ i, Measurable (g i) ∧ Integrable (g i) μ ∧ ∀ x, 0 ≤ g i x)
    (hf : ∀ a, Measurable (f a)) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    let ν := Measure.pi fun _ : Fin m ↦ μ
    let W := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i))
    let a₁ := deletionRouteAnchorFactor μ bad fixed (f (mark 0))
    let a₂ := deletionRouteAnchorFactor μ bad fixed (f (mark (Fin.last m)))
    let q₁ := deletionNormalizedDensity ν (fun y ↦ W y * a₁ y)
    let q₂ := deletionNormalizedDensity ν (fun y ↦ W y * a₂ y)
    (0 < ∫ y, W y ∂ν) →
    (∀ᵐ y ∂ν, W y ≠ 0 → a₁ y ∈ Set.Icc (1 - ε) 1 ∧ a₂ y ∈ Set.Icc (1 - ε) 1) →
    Integrable q₁ ν ∧ Integrable q₂ ν ∧ (0 ≤ᵐ[ν] q₁) ∧ (0 ≤ᵐ[ν] q₂) ∧
      (∫ y, |q₁ y - q₂ y| ∂ν) ≤ (1 - ε)⁻¹ - (1 - ε) := by
  intro ν W a₁ a₂ q₁ q₂ hPos hClip
  obtain ⟨hM, hI, h₀⟩ := deletionCompleteGibbsWeight_properties (μ := μ) bad hBad
    (fun i ↦ fixed.indicator (g i)) (fun i ↦ (hg i).1.indicator hFixed)
    (fun i ↦ (hg i).2.1.indicator hFixed)
    (fun i ↦ Set.indicator_nonneg (fun x _ ↦ (hg i).2.2 x))
  have hE : 0 ≤ᵐ[ν] W := Eventually.of_forall h₀
  have h₁ : Measurable a₁ := measurable_deletionRouteAnchorFactor μ bad hBad hFixed (hf (mark 0))
  have h₂ : Measurable a₂ :=
    measurable_deletionRouteAnchorFactor μ bad hBad hFixed (hf (mark (Fin.last m)))
  have hBounds (a : (Fin m → X) → ℝ) (ha : Measurable a)
      (hA : ∀ᵐ y ∂ν, W y ≠ 0 → a y ∈ Set.Icc (1 - ε) 1) :
      Integrable (deletionNormalizedDensity ν (fun y ↦ W y * a y)) ν ∧
        0 ≤ᵐ[ν] deletionNormalizedDensity ν (fun y ↦ W y * a y) := by
    have hNonneg : ∀ᵐ y ∂ν, 0 ≤ W y * a y := by
      filter_upwards [hA] with y hy
      by_cases hz : W y = 0
      · simp [hz]
      · exact mul_nonneg (h₀ y) ((sub_nonneg.mpr hε₁.le).trans (hy hz).1)
    have hInt := deletionEndpointWeight_integrable_of_support hI hE ha.aestronglyMeasurable
      (hA.mono fun _ hy hz ↦ ⟨(sub_nonneg.mpr hε₁.le).trans (hy hz).1, (hy hz).2⟩)
    exact ⟨hInt.div_const _, hNonneg.mono fun y hy ↦ div_nonneg hy (integral_nonneg_of_ae hNonneg)⟩
  have hA₁ := hClip.mono (fun _ hy hz ↦ (hy hz).1)
  have hA₂ := hClip.mono (fun _ hy hz ↦ (hy hz).2)
  obtain ⟨hI₁, hQ₁⟩ := hBounds a₁ h₁ hA₁
  obtain ⟨hI₂, hQ₂⟩ := hBounds a₂ h₂ hA₂
  exact ⟨hI₁, hI₂, hQ₁, hQ₂, deletionEndpoint_totalVariation_le_of_support hI hM hE hPos
    h₁.aestronglyMeasurable h₂.aestronglyMeasurable hε₀ hε₁ hA₁ hA₂⟩

/-- Identify the projected signed laws of the two full route weights with the
signed densities of the surviving coordinates. -/
theorem deletionRouteProjectedSignedLaws {m : ℕ} (μ : Measure X) [IsFiniteMeasure μ]
    (mark : Fin (m + 1) ↪ A) (f : A → X → ℝ) (g : Fin m → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad]
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSymm : ∀ x y, bad x y ↔ bad y x)
    {fixed : Set X} (hFixed : MeasurableSet fixed)
    (hf : ∀ a, Measurable (f a) ∧ Integrable (f a) μ ∧ ∀ x, 0 ≤ f a x)
    (hg : ∀ i, Measurable (g i) ∧ Integrable (g i) μ ∧ ∀ x, 0 ≤ g i x) :
    let ρ := Measure.pi fun _ : Fin (m + 1) ↦ μ
    let ν := Measure.pi fun _ : Fin m ↦ μ
    let W := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i))
    let F₁ := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange1 mark f g (mark i)))
    let F₂ := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange2 mark f g (mark i)))
    let q₁ := deletionNormalizedDensity ν
      (fun y ↦ W y * deletionRouteAnchorFactor μ bad fixed (f (mark 0)) y)
    let q₂ := deletionNormalizedDensity ν
      (fun y ↦ W y * deletionRouteAnchorFactor μ bad fixed (f (mark (Fin.last m))) y)
    Integrable q₁ ν → Integrable q₂ ν → (0 ≤ᵐ[ν] q₁) → (0 ≤ᵐ[ν] q₂) →
    ((ρ.withDensityᵥ (deletionNormalizedDensity ρ F₁)).map Fin.tail = ν.withDensityᵥ q₁) ∧
    ((ρ.withDensityᵥ (deletionNormalizedDensity ρ F₂)).map Fin.init = ν.withDensityᵥ q₂) := by
  intro ρ ν W F₁ F₂ q₁ q₂ hq₁ hq₂ hq₁₀ hq₂₀
  have hMass := deletionRouteProjectedLaws μ mark f g bad hBad hSymm hFixed hf hg
  have hBase := deletionRouteChanges_inherit mark f g
    (fun _ w ↦ Measurable w ∧ Integrable w μ ∧ ∀ x, 0 ≤ w x) hf (fun i ↦ hg i) (fun i ↦ hg i)
  have hNorm (t : A → X → ℝ) (ht : ∀ a, Measurable (t a) ∧ Integrable (t a) μ ∧ ∀ x, 0 ≤ t a x) :
      let F := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (t (mark i)))
      Integrable (deletionNormalizedDensity ρ F) ρ ∧ (0 ≤ᵐ[ρ] deletionNormalizedDensity ρ F) := by
    obtain ⟨_, hInt, h₀⟩ := deletionCompleteGibbsWeight_properties (μ := μ) bad hBad
      (fun i ↦ fixed.indicator (t (mark i))) (fun i ↦ (ht (mark i)).1.indicator hFixed)
      (fun i ↦ (ht (mark i)).2.1.indicator hFixed)
      (fun i ↦ Set.indicator_nonneg (fun x _ ↦ (ht (mark i)).2.2 x))
    exact ⟨hInt.div_const _, Eventually.of_forall fun y ↦ div_nonneg (h₀ y) (integral_nonneg h₀)⟩
  have hTail : Measurable (Fin.tail : (Fin (m + 1) → X) → Fin m → X) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ
  have hInit : Measurable (Fin.init : (Fin (m + 1) → X) → Fin m → X) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  obtain ⟨hI₁, hF₁₀⟩ := hNorm _ hBase.1
  obtain ⟨hI₂, hF₂₀⟩ := hNorm _ hBase.2
  exact ⟨deletion_map_withDensityVec_of_eq hTail hI₁ hq₁ hF₁₀ hq₁₀ hMass.1,
    deletion_map_withDensityVec_of_eq hInit hI₂ hq₂ hF₂₀ hq₂₀ hMass.2⟩

end
end BoseEinstein
