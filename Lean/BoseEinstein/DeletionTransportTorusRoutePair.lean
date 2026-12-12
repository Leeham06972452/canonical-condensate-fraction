import BoseEinstein.DeletionTransportRoutePairFubini

/-! # Unconditional encounter bound for the two sampled torus routes -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory
open scoped ENNReal

noncomputable section

variable {I K A₁ A₂ : Type*} [Fintype I] [DecidableEq I] [Fintype A₁] [Fintype A₂]

/-- A pair of simple marked torus routes has a genuine overlap bound under
the full retained Gibbs probability law. The fixed exclusions and the
exposed complement enter through the local center cap. -/
theorem deletionSectionLikelihood_pair_torusRoutes_le
    (L : SideLength) {m : ℕ} (hm : 0 < m)
    (route₁ : A₁ ↪ Child m) (route₂ : A₂ ↪ Child m) (mark₁ : A₁ ↪ I) (mark₂ : A₂ ↪ I)
    (initial : I) (home : I → Child m) (anchor : I → Torus L)
    (hHome₁ : ∀ j, home (mark₁ j) = route₁ j) (hHome₂ : ∀ j, home (mark₂ j) = route₂ j)
    (hCell : ∀ i, anchor i ∈ torusMeshCell L (home i))
    (fixed : Finset K) (center : K → Torus L) (s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ torusMeshWidth L m)
    (f g₁ g₂ : I → Torus L → ℝ) {M ε G : ℝ} {d dExt : ℕ}
    (hM : 0 ≤ M) (hε : ε ≤ 1 / 2) (hG : 1 ≤ G)
    (hf : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i))
    (hg₁ : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g₁ i))
    (hg₂ : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g₂ i))
    (hSupport : ∀ i x, f i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * torusMeshWidth L m)
    (h₁ : ∀ i ∉ Finset.univ.map mark₁, g₁ i = f i)
    (h₂ : ∀ i ∉ Finset.univ.map mark₂, g₂ i = f i)
    (hInitial : g₁ initial = f initial)
    (hDom₁ : ∀ i x, g₁ i x ≤ G * f i x) (hDom₂ : ∀ i x, g₂ i x ≤ G * f i x) :
    let r := torusMeshWidth L m
    let S₁ := Finset.univ.map mark₁
    let S₂ := Finset.univ.map mark₂
    let U := S₁ ∪ S₂
    let B (i : DeletionLabelBlock S₁ S₂) := DeletionBlockLabels S₁ S₂ i
    let aB := fun a : Σ i, B i ↦ anchor (deletionLabelBlockEquiv S₁ S₂ a)
    let N := routeEncounterCount (Finset.univ.map route₁) (Finset.univ.map route₂) (deletionTorusNearSites 30)
    let vol := 4 * Real.pi * s ^ 3
    let c := 1 - M * ((dExt : ℝ) * vol)
    let fix := fun (z : I → Torus L → ℝ) i ↦
      (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ.indicator (z i)
    let bad := fun x z : Torus L ↦ torusDistance L x z ≤ s
    let F := deletionCompleteGibbsWeight bad (fix f)
    let G₁ := deletionCompleteGibbsWeight bad (fix g₁)
    let G₂ := deletionCompleteGibbsWeight bad (fix g₂)
    let split := splitConfinedGroups (fun _ : I ↦ Torus L) U
    let μU := Measure.pi (fun _ : U ↦ (volume : Measure (Torus L)))
    let μOut := Measure.pi (fun _ : {i // i ∉ U} ↦ (volume : Measure (Torus L)))
    let μI := Measure.pi (fun _ : I ↦ (volume : Measure (Torus L)))
    let base := μI.withDensity (fun w ↦ ENNReal.ofReal (deletionNormalizedDensity μI F w))
    let pair := fun v ↦ deletionSectionLikelihood (fun _ : I ↦ volume) S₁ F G₁ v *
      deletionSectionLikelihood (fun _ : I ↦ volume) S₂ F G₂ v
    IsProbabilityMeasure base →
    0 < c →
    0 < 1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol) →
    (M / c) * vol / (1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol)) ≤ ε →
    (∀ a, (deletionTorusAnchorNeighbors L aB (50 * r) a).card ≤ d) →
    (∀ᵐ y ∂deletionExteriorMeasure μOut μU (F ∘ split.symm),
      ∀ i : U, (deletionRouteLocalCenters L r U fixed center y (anchor i)).card ≤ dExt) →
    Integrable pair base ∧
      (∫ v, pair v ∂base) ≤ Real.exp (14 * ε * (N : ℝ)) * (G / c) ^ ((S₁ ∩ S₂).erase initial).card := by
  intro r S₁ S₂ U B aB N vol c fix bad F G₁ G₂ split μU μOut μI base pair
    hProb hc hPos hε' hCap hExt
  have hFixedMeas :
      MeasurableSet (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ :=
    (MeasurableSet.biUnion (Finset.countable_toSet fixed)
      (fun k _ ↦ measurableSet_deletionTorusExclusionBall L (center k) s)).compl
  have hGood (w : I → Torus L → ℝ)
      (hw : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ w i)) :=
    deletionCompleteGibbsWeight_properties (μ := volume) bad
      (measurableSet_le (continuous_torusDistance L).measurable measurable_const)
      (fix w) (fun i ↦ (hw.measurable i ()).indicator hFixedMeas)
      (fun i ↦ (hw.integrable i ()).indicator hFixedMeas)
      (fun i ↦ Set.indicator_nonneg fun x _ ↦ hw.nonneg i () x)
  obtain ⟨hFmeas, hFint, hF₀⟩ := hGood f hf
  obtain ⟨hG₁meas, _, hG₁₀⟩ := hGood g₁ hg₁
  obtain ⟨hG₂meas, _, hG₂₀⟩ := hGood g₂ hg₂
  let E := deletionTorusAnchorEdges L aB r s
  have hCount := deletionGibbsOverlap_counts_le_of_torus_routes L hm route₁ route₂ mark₁ mark₂ home anchor
    hHome₁ hHome₂ (S₁ := S₁) (S₂ := S₂) rfl rfl initial E hCell hs
    (fun e he ↦ ((mem_deletionTorusAnchorEdges L aB r s e).1 he).2)
  apply deletionSectionLikelihood_pair_le_of_exterior volume S₁ S₂ F G₁ G₂
    hFmeas hG₁meas hG₂meas hF₀ hG₁₀ hG₂₀ hFint _ hProb
  filter_upwards [hExt] with y hy hZ
  have hBounds (w : I → Torus L → ℝ)
      (hw : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ w i)) :
      DeletionGibbsUnaryBounds volume M
        (fun j (a : B j) ↦ w (deletionLabelBlockEquiv S₁ S₂ ⟨j, a⟩)) :=
    ⟨fun _ _ ↦ hw.measurable _ (), fun _ _ ↦ hw.normalized _ (),
      fun _ _ ↦ hw.nonneg _ (), fun _ _ ↦ hw.upper _ ()⟩
  have h := integral_deletionSectionLikelihood_pair_conditional_torus_le L S₁ S₂ initial anchor fixed center
    r s hs₀ hs f g₁ g₂ h₁ h₂ hInitial hSupport (fun i ↦ hf.measurable i ())
    (fun i ↦ hf.integrable i ()) (fun i ↦ hf.nonneg i ()) y hM hε hG hDom₁ hDom₂
    (fun i ↦ hg₁.nonneg i ()) (fun i ↦ hg₂.nonneg i ()) hc hPos hε' hy hCap
    hCount.1 hCount.2 (hBounds f hf) (hBounds g₁ hg₁) (hBounds g₂ hg₂) hZ
  simpa only [deletionCommonNoninitialBlocks_card] using h

end
end BoseEinstein
