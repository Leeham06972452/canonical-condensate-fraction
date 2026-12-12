import BoseEinstein.DeletionTransportRouteSectionPositivity

/-! # Comparison of the actual Gibbs tilted route laws -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

open private measurable_deletionRetainedPositionWeight from BoseEinstein.DeletionTransportRetainedConditional
open private nonzero_of_deletionCompleteGibbsWeight from BoseEinstein.DeletionTransportRouteComparison
open private deletionCompleteGibbsWeight_reindex from BoseEinstein.DeletionTransportOrderedRouteSection

noncomputable section

variable {A X : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- A tilt with dominated unary factors introduces no mass outside the
support of the original complete hard-constraint Gibbs weight. -/
theorem deletionCompleteGibbsWeight_zero_of_dominated (bad : X → X → Prop) [DecidableRel bad]
    (f g : A → X → ℝ) (C : ℝ) (hg : ∀ a x, 0 ≤ g a x) (hDom : ∀ a x, g a x ≤ C * f a x)
    (u : A → X) (hF : deletionCompleteGibbsWeight bad f u = 0) :
    deletionCompleteGibbsWeight bad g u = 0 := by
  classical
  rw [deletionCompleteGibbsWeight_eq_indicator] at hF ⊢
  split_ifs at hF ⊢
  · obtain ⟨a, ha, hf⟩ := Finset.prod_eq_zero_iff.mp hF
    have h := hDom a (u a)
    rw [hf, mul_zero] at h
    exact Finset.prod_eq_zero ha (le_antisymm h (hg a (u a)))
  · rfl

/-- At fixed original unary factors and common edge targets, the two
actual conditional tilts, projected onto their exterior and surviving
route coordinates, differ only by the endpoint exclusion costs. -/
theorem deletionActualRouteTilts_totalVariation_torus_le
    (L : SideLength) (mark : Fin (m + 1) ↪ A) (anchor : A → Torus L)
    (f : A → Torus L → ℝ) (g : Fin m → Torus L → ℝ)
    {r s M C η : ℝ} {d : ℕ} (hs : 0 ≤ s) (hsr : s ≤ r) (hM : 0 ≤ M) (hC : 1 ≤ C)
    (hf : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i))
    (hg : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i))
    (hfPoint : ∀ a x, f a x ≤ M)
    (hfSupp : ∀ a x, f a x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r)
    (hgDom : ∀ i x, g i x ≤ C * f (mark i.castSucc) x ∧ g i x ≤ C * f (mark i.succ) x)
    (hCap : ∀ a, (deletionTorusAnchorNeighbors L anchor (50 * r) a).card ≤ d)
    (hSmall : 0 < 1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3)))
    (hη : M * (4 * Real.pi * s ^ 3) / (1 - M * (((2 * d : ℕ) : ℝ) * (4 * Real.pi * s ^ 3))) ≤ η)
    (hη₁ : η < 1) {Y : Type*} [MeasurableSpace Y]
    (φ : ({a // a ∉ deletionOrderedRouteSupport mark} → Torus L) × (Fin m → Torus L) → Y)
    (hφ : Measurable φ) :
    let S := deletionOrderedRouteSupport mark
    let μ : Measure (Torus L) := volume
    let μA := Measure.pi (fun _ : A ↦ μ)
    let bad := fun x z ↦ torusDistance L x z ≤ s
    let F := deletionCompleteGibbsWeight bad f
    let G₁ := deletionCompleteGibbsWeight bad (deletionRouteChange1 mark f g)
    let G₂ := deletionCompleteGibbsWeight bad (deletionRouteChange2 mark f g)
    let π := μA.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μA F u))
    let R₁ := deletionSectionLikelihood (fun _ : A ↦ μ) S F G₁
    let R₂ := deletionSectionLikelihood (fun _ : A ↦ μ) S F G₂
    let ε := M * (d : ℝ) * (4 * Real.pi * s ^ 3)
    IsProbabilityMeasure π →
    let P₁ := (π.withDensity (fun u ↦ ENNReal.ofReal (R₁ u))).map
      (φ ∘ Prod.map id Fin.tail ∘ deletionOrderedRouteSplit mark (Torus L))
    let P₂ := (π.withDensity (fun u ↦ ENNReal.ofReal (R₂ u))).map
      (φ ∘ Prod.map id Fin.init ∘ deletionOrderedRouteSplit mark (Torus L))
    ∃ (hP₁ : IsFiniteMeasure P₁) (hP₂ : IsFiniteMeasure P₂),
      SignedMeasure.totalVariation
        (@Measure.toSignedMeasure _ _ P₁ hP₁ - @Measure.toSignedMeasure _ _ P₂ hP₂) Set.univ ≤
        ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) := by
  classical
  intro S μ μA bad F G₁ G₂ π R₁ R₂ ε hπ P₁ P₂
  let Z := {a // a ∉ S} → Torus L
  let μC := Measure.pi (fun _ : {a // a ∉ S} ↦ μ)
  let μS := Measure.pi (fun _ : S ↦ μ)
  let ρ := Measure.pi (fun _ : Fin (m + 1) ↦ μ)
  let ν := Measure.pi (fun _ : Fin m ↦ μ)
  let split := splitConfinedGroups (fun _ : A ↦ Torus L) S
  let ordered := deletionOrderedRouteSplit mark (Torus L)
  let ξ := deletionExteriorMeasure μC μS (F ∘ split.symm)
  let loc (h : A → Torus L → ℝ) (p : Z × (Fin (m + 1) → Torus L)) :=
    deletionCompleteGibbsWeight bad
      (fun i ↦ (deletionRetainedPositionMask S bad p.1).indicator (h (mark i))) p.2
  let h₁ := deletionRouteChange1 mark f g
  let h₂ := deletionRouteChange2 mark f g
  have hBad : MeasurableSet {p : Torus L × Torus L | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance L).measurable measurable_const
  have hH : ∀ x y, bad x y ↔ bad y x := by intro x y; dsimp [bad]; rw [torusDistance_comm L]
  have hBounds := deletionRouteChanges_inherit mark f g
    (fun _ w ↦ Measurable w ∧ (∫ x, w x ∂μ) = 1 ∧ (∀ x, 0 ≤ w x) ∧ ∀ᵐ x ∂μ, w x ≤ M)
    (fun i ↦ ⟨hf.measurable i (), hf.normalized i (), hf.nonneg i (), hf.upper i ()⟩)
    (fun i ↦ ⟨hg.measurable i (), hg.normalized i (), hg.nonneg i (), hg.upper i ()⟩)
    (fun i ↦ ⟨hg.measurable i (), hg.normalized i (), hg.nonneg i (), hg.upper i ()⟩)
  have hUnaryBounds (h : A → Torus L → ℝ)
      (hh : ∀ i, Measurable (h i) ∧ (∫ x, h i x ∂μ) = 1 ∧ (∀ x, 0 ≤ h i x) ∧
        ∀ᵐ x ∂μ, h i x ≤ M) : DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ h i) :=
    ⟨fun i _ ↦ (hh i).1, fun i _ ↦ (hh i).2.1, fun i _ ↦ (hh i).2.2.1, fun i _ ↦ (hh i).2.2.2⟩
  have hh₁ := hUnaryBounds h₁ hBounds.1
  have hh₂ := hUnaryBounds h₂ hBounds.2
  have hProps (h : A → Torus L → ℝ) (hh : DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ h i)) :=
    deletionCompleteGibbsWeight_properties (μ := μ) bad hBad h (fun i ↦ hh.measurable i ())
      (fun i ↦ hh.integrable i ()) (fun i ↦ hh.nonneg i ())
  obtain ⟨hFmeas, hFint, hF₀⟩ := hProps f hf
  obtain ⟨hG₁meas, _, _⟩ := hProps h₁ hh₁
  obtain ⟨hG₂meas, _, _⟩ := hProps h₂ hh₂
  have hDom := deletionRouteChanges_domination mark f g hC (fun a ↦ hf.nonneg a ()) hgDom
  have hSupports (h : A → Torus L → ℝ) (hh : ∀ i x, 0 ≤ h i x)
      (hd : ∀ i x, h i x ≤ C * f i x) (i x) (hx : h i x ≠ 0) :
      torusDistance L (anchor i) x ≤ 6 * r := by
    apply hfSupp i x
    intro hfz
    have hd' := hd i x
    rw [hfz, mul_zero] at hd'
    exact hx (le_antisymm hd' (hh i x))
  have hPos (h : A → Torus L → ℝ) (hh : DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ h i))
      (hd : ∀ i x, h i x ≤ C * f i x) (ho : ∀ a ∉ S, h a = f a) :
      ∀ᵐ y ∂ξ, (∀ a : {a // a ∉ S}, torusDistance L (anchor a) (y a) ≤ 6 * r) ∧
        0 < ∫ v, deletionCompleteGibbsWeight bad h (split.symm (y, v)) ∂μS :=
    deletionTorusTiltSection_pos_ae L S anchor f h hs hsr (fun a ↦ hf.nonneg a ())
      hFmeas hfSupp hh (hSupports h (fun a ↦ hh.nonneg a ()) hd) ho hM hCap hSmall hη hη₁
  have hPos₁ := hPos h₁ hh₁ hDom.1 (fun _ h ↦ deletionRouteChange1_eq_base_of_notMem mark f g h)
  have hPos₂ := hPos h₂ hh₂ hDom.2 (fun _ h ↦ deletionRouteChange2_eq_base_of_notMem mark f g h)
  have hSupp (h : A → Torus L → ℝ) (hh : ∀ i x, 0 ≤ h i x) (hd : ∀ i x, h i x ≤ C * f i x) :
      ∀ᵐ y ∂ξ, ∀ᵐ v ∂μS, F (split.symm (y, v)) = 0 →
        deletionCompleteGibbsWeight bad h (split.symm (y, v)) = 0 :=
    Eventually.of_forall fun y ↦ Eventually.of_forall fun v ↦
      deletionCompleteGibbsWeight_zero_of_dominated bad f h C hh hd (split.symm (y, v))
  have hLocalMeas (h : A → Torus L → ℝ) (hh : DeletionGibbsUnaryBounds μ M (fun i (_ : Unit) ↦ h i)) :
      Measurable (loc h) := by
    let e := deletionOrderedRouteCoordinates mark (Torus L)
    have hEq (p : Z × (Fin (m + 1) → Torus L)) :
        loc h p = deletionRetainedPositionWeight S bad h (p.1, e.symm p.2) := by
      change _ = deletionCompleteGibbsWeight bad (deletionRetainedPositionUnary S bad h p.1) (e.symm p.2)
      rw [deletionCompleteGibbsWeight_reindex (deletionOrderedRouteLabels mark)]
      have hArray : (e.symm p.2) ∘ deletionOrderedRouteLabels mark = p.2 := by
        funext i
        exact (deletionOrderedRouteCoordinates_apply mark (e.symm p.2) i).symm.trans
          (congrFun (e.apply_symm_apply p.2) i)
      rw [hArray]
      rfl
    have hFun : loc h = fun p ↦ deletionRetainedPositionWeight S bad h (p.1, e.symm p.2) := funext hEq
    rw [hFun]
    exact (measurable_deletionRetainedPositionWeight S bad hBad h (fun a ↦ hh.measurable a ())).comp
      (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd))
  have hLocal₀ (h : A → Torus L → ℝ) (hh : ∀ a x, 0 ≤ h a x) (p : Z × (Fin (m + 1) → Torus L)) :
      0 ≤ loc h p := by
    unfold loc
    rw [deletionCompleteGibbsWeight_eq_indicator]
    split
    · exact Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun x _ ↦ hh (mark i) x) _
    · exact le_rfl
  have hOrd (h : A → Torus L → ℝ) (hh : ∀ a x, 0 ≤ h a x)
      (hPos : ∀ᵐ y ∂ξ, 0 < ∫ w, deletionCompleteGibbsWeight bad h (split.symm (y, w)) ∂μS) :
      ∀ᵐ y ∂ξ, 0 < ∫ v, loc h (y, v) ∂ρ := by
    let e := deletionOrderedRouteCoordinates mark (Torus L)
    have hE : MeasurePreserving e μS ρ := measurePreserving_deletionOrderedRouteCoordinates μ mark
    filter_upwards [hPos] with y hy
    let c := deletionCompleteGibbsWeight bad (fun a : {a // a ∉ S} ↦ h a) y
    have hc₀ : 0 ≤ c := by
      unfold c
      rw [deletionCompleteGibbsWeight_eq_indicator]
      split
      · exact Finset.prod_nonneg fun a _ ↦ hh a (y a)
      · exact le_rfl
    have hFactor (w : S → Torus L) :
        deletionCompleteGibbsWeight bad h (split.symm (y, w)) = c * loc h (y, e w) := by
      have hF' := deletionCompleteGibbsWeight_orderedRouteSplit mark bad h y (e w)
      change deletionCompleteGibbsWeight bad h (split.symm (y, e.symm (e w))) = _ at hF'
      simpa only [MeasurableEquiv.symm_apply_apply] using hF'
    change 0 < ∫ w, deletionCompleteGibbsWeight bad h (split.symm (y, w)) ∂μS at hy
    simp only [hFactor, integral_const_mul] at hy
    rw [hE.integral_comp' (fun z ↦ loc h (y, z))] at hy
    exact pos_of_mul_pos_right hy hc₀
  have hOrd₁ := hOrd h₁ (fun a ↦ hh₁.nonneg a ()) (hPos₁.mono fun _ h ↦ h.2)
  have hOrd₂ := hOrd h₂ (fun a ↦ hh₂.nonneg a ()) (hPos₂.mono fun _ h ↦ h.2)
  have hK₁ := deletionSectionLikelihood_map_orderedRoute μ mark bad f h₁ hFmeas hG₁meas hF₀ hFint
    (hLocalMeas h₁ hh₁) (hPos₁.mono fun _ h ↦ h.2) (hSupp h₁ (fun a ↦ hh₁.nonneg a ()) hDom.1)
  have hK₂ := deletionSectionLikelihood_map_orderedRoute μ mark bad f h₂ hFmeas hG₂meas hF₀ hFint
    (hLocalMeas h₂ hh₂) (hPos₂.mono fun _ h ↦ h.2) (hSupp h₂ (fun a ↦ hh₂.nonneg a ()) hDom.2)
  have hξ : IsProbabilityMeasure ξ := by
    have h₁' := deletionExteriorMeasure_compProd_eq_map_splitConfinedGroups S (fun _ : A ↦ μ)
      hFmeas hF₀ hFint
    have h₂' := deletionExteriorMeasure_compProd_map_fst μC μS (hFmeas.comp split.symm.measurable)
      (fun p ↦ hF₀ (split.symm p))
      (deletionExteriorMeasure_ae_partition_pos μC μS (hFmeas.comp split.symm.measurable)
        (fun p ↦ hF₀ (split.symm p)))
    change ξ ⊗ₘ deletionExteriorConditional μS (F ∘ split.symm) = π.map split at h₁'
    change (ξ ⊗ₘ deletionExteriorConditional μS (F ∘ split.symm)).map Prod.fst = ξ at h₂'
    rw [h₁'] at h₂'
    rw [← h₂']
    infer_instance
  let e₁ := deletionRouteSplitFirst (X := Torus L) m
  let e₂ := deletionRouteSplitLast (X := Torus L) m
  have hTail : Prod.fst ∘ e₁ = (Fin.tail : (Fin (m + 1) → Torus L) → Fin m → Torus L) := rfl
  have hInit : Prod.fst ∘ e₂ = (Fin.init : (Fin (m + 1) → Torus L) → Fin m → Torus L) := by
    funext z
    simp only [e₂, Function.comp_apply, deletionRouteSplitLast_apply]
  have hClose : ∀ᵐ y ∂ξ,
      (∫ v, |deletionRouteMarginalDensity ν μ e₁ (loc h₁) (y, v) -
        deletionRouteMarginalDensity ν μ e₂ (loc h₂) (y, v)| ∂ν) ≤ (1 - ε)⁻¹ - (1 - ε) := by
    filter_upwards [hPos₁, hOrd₁] with y hy hOrdPos
    let fixed := deletionRetainedFixedAllowed L Finset.univ y s
    have hFixed : MeasurableSet fixed := measurableSet_deletionRetainedFixedAllowed L Finset.univ y s
    have hMask : deletionRetainedPositionMask S bad y = fixed := by
      ext x
      simp [deletionRetainedPositionMask, fixed, deletionRetainedFixedAllowed,
        deletionTorusExclusionBall, torusDistance_comm L x, bad]
    let W := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i))
    let a₁ := deletionRouteAnchorFactor μ bad fixed (f (mark 0)) (m := m)
    let a₂ := deletionRouteAnchorFactor μ bad fixed (f (mark (Fin.last m))) (m := m)
    have hL₁ (v : Fin m → Torus L) : deletionRouteMarginalWeight μ e₁ (loc h₁) (y, v) = W v * a₁ v := by
      unfold deletionRouteMarginalWeight a₁ deletionRouteAnchorFactor
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change deletionCompleteGibbsWeight bad
        (fun i ↦ (deletionRetainedPositionMask S bad y).indicator (h₁ (mark i)))
          ((deletionRouteSplitFirst m).symm (v, x)) = _
      rw [hMask, deletionRouteSplitFirst_symm_apply]
      exact deletionRouteChange1_weight_cons bad hH mark f g fixed v x
    have hL₂ (v : Fin m → Torus L) : deletionRouteMarginalWeight μ e₂ (loc h₂) (y, v) = W v * a₂ v := by
      unfold deletionRouteMarginalWeight a₂ deletionRouteAnchorFactor
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change deletionCompleteGibbsWeight bad
        (fun i ↦ (deletionRetainedPositionMask S bad y).indicator (h₂ (mark i)))
          ((deletionRouteSplitLast m).symm (v, x)) = _
      rw [hMask, deletionRouteSplitLast_symm_apply]
      exact deletionRouteChange2_weight_snoc bad hH mark f g fixed v x
    have hI : Integrable (fun v ↦ loc h₁ (y, v)) ρ := by
      by_contra hn
      exact hOrdPos.ne' (integral_undef hn)
    have hE : MeasurePreserving e₁ ρ (ν.prod μ) := measurePreserving_deletionRouteSplitFirst μ m
    have hProd : Integrable (fun p : (Fin m → Torus L) × Torus L ↦ loc h₁ (y, e₁.symm p)) (ν.prod μ) :=
      (hE.symm e₁).integrable_comp_of_integrable hI
    have hPosWA : 0 < ∫ v, W v * a₁ v ∂ν := by
      simp_rw [← hL₁, deletionRouteMarginalWeight]
      rw [← integral_prod _ hProd]
      exact ((hE.symm e₁).integral_comp' (fun v ↦ loc h₁ (y, v))).symm ▸ hOrdPos
    obtain ⟨_, hWint, hW₀⟩ := deletionCompleteGibbsWeight_properties (μ := μ) bad hBad
      (fun i ↦ fixed.indicator (g i)) (fun i ↦ (hg.measurable i ()).indicator hFixed)
      (fun i ↦ (hg.integrable i ()).indicator hFixed)
      (fun i ↦ indicator_nonneg (fun x _ ↦ hg.nonneg i () x))
    have hWPos : 0 < ∫ v, W v ∂ν := by
      refine hPosWA.trans_le (integral_mono_of_nonneg (Eventually.of_forall ?_) hWint
        (Eventually.of_forall ?_))
      · intro v
        change 0 ≤ W v * a₁ v
        rw [← hL₁]
        exact integral_nonneg (fun x ↦ hLocal₀ h₁ (fun i ↦ hh₁.nonneg i ()) (y, e₁.symm (v, x)))
      · intro v
        apply mul_le_of_le_one_right (hW₀ v)
        rw [← hf.normalized (mark 0) ()]
        unfold a₁ deletionRouteAnchorFactor
        have hA : MeasurableSet (deletionRouteEndpointAllowed bad v) := by
          have hSet : deletionRouteEndpointAllowed bad v = ⋂ i, {x | ¬ bad x (v i)} := by
            ext x
            simp [deletionRouteEndpointAllowed]
          rw [hSet]
          exact MeasurableSet.iInter fun i ↦ (measurable_id.prodMk measurable_const hBad).compl
        apply integral_mono (((hf.integrable (mark 0) ()).indicator hFixed).indicator hA)
          (hf.integrable (mark 0) ())
        exact (indicator_le' (fun _ _ ↦ le_rfl) (fun x _ ↦ indicator_nonneg (fun z _ ↦ hf.nonneg (mark 0) () z) x)).trans
          (indicator_le' (fun _ _ ↦ le_rfl) (fun x _ ↦ hf.nonneg (mark 0) () x))
    have hESupp (v : Fin m → Torus L) (hv : W v ≠ 0) (i : Fin m) : g i (v i) ≠ 0 := by
      have h := nonzero_of_deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i)) v hv i
      exact fun hi ↦ h (by simp [hi])
    have hEdgeSupp (v : Fin m → Torus L) (hv : W v ≠ 0) (i : Fin m) :
        torusDistance L (anchor (mark i.castSucc)) (v i) ≤ 6 * r ∧
          torusDistance L (anchor (mark i.succ)) (v i) ≤ 6 * r := by
      have h (k : A) (hd : g i (v i) ≤ C * f k (v i)) :
          torusDistance L (anchor k) (v i) ≤ 6 * r := by
        apply hfSupp k (v i)
        intro hz
        rw [hz, mul_zero] at hd
        exact hESupp v hv i (le_antisymm hd (hg.nonneg i () (v i)))
      exact ⟨h _ (hgDom i (v i)).1, h _ (hgDom i (v i)).2⟩
    have hCounts := deletionOrderedRouteEndpointAnchorCounts L mark anchor (hs.trans hsr) hCap
    have hClip : ∀ᵐ v ∂ν, W v ≠ 0 → a₁ v ∈ Icc (1 - ε) 1 ∧ a₂ v ∈ Icc (1 - ε) 1 := by
      refine Eventually.of_forall fun v hv ↦ ⟨?_, ?_⟩
      · exact deletionRouteAnchorFactor_torus_bounds L y v (anchor (mark 0))
          (Sum.elim (fun a : {a // a ∉ S} ↦ anchor a) (fun i ↦ anchor (mark i.succ))) hs hsr
          (hf.integrable (mark 0) ()) (hf.normalized (mark 0) ()) (hf.nonneg (mark 0) ())
          (hfPoint (mark 0)) (hfSupp (mark 0))
          (Sum.rec hy.1 fun i ↦ (hEdgeSupp v hv i).2) hCounts.1
      · exact deletionRouteAnchorFactor_torus_bounds L y v (anchor (mark (Fin.last m)))
          (Sum.elim (fun a : {a // a ∉ S} ↦ anchor a) (fun i ↦ anchor (mark i.castSucc))) hs hsr
          (hf.integrable (mark (Fin.last m)) ()) (hf.normalized (mark (Fin.last m)) ())
          (hf.nonneg (mark (Fin.last m)) ()) (hfPoint (mark (Fin.last m))) (hfSupp (mark (Fin.last m)))
          (Sum.rec hy.1 fun i ↦ (hEdgeSupp v hv i).1) hCounts.2
    have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
    have hε₁ : ε < 1 := by
      have hd : (d : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * d)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hM) (by positivity)).trans_lt
        (by rwa [mul_assoc, ← sub_pos])
    have hTV := deletionRouteProjectedDensities_distance_le μ mark f g bad hBad hFixed
      (fun i ↦ ⟨hg.measurable i (), hg.integrable i (), hg.nonneg i ()⟩)
      (fun a ↦ hf.measurable a ()) hε₀ hε₁ hWPos hClip
    simp_rw [deletionRouteMarginalDensity, hL₁, hL₂]
    exact hTV.2.2.2.2
  obtain ⟨hFin₁, hFin₂, hTV⟩ := deletionJointRouteProjection_totalVariation_le ξ ρ ν μ
    e₁ e₂ (measurePreserving_deletionRouteSplitFirst μ m) (measurePreserving_deletionRouteSplitLast μ m)
    (loc h₁) (loc h₂) (hLocalMeas h₁ hh₁) (hLocalMeas h₂ hh₂)
    (hLocal₀ h₁ (fun a ↦ hh₁.nonneg a ())) (hLocal₀ h₂ (fun a ↦ hh₂.nonneg a ()))
    hOrd₁ hOrd₂ hφ _ hClose
  have hP₁ : P₁ = (ξ ⊗ₘ deletionExteriorConditional ρ (loc h₁)).map (φ ∘ Prod.map id (Prod.fst ∘ e₁)) := by
    have hMap : Measurable (Prod.map id Fin.tail : Z × (Fin (m + 1) → Torus L) → Z × (Fin m → Torus L)) :=
      measurable_id.prodMap (hTail ▸ measurable_fst.comp e₁.measurable)
    change (π.withDensity (fun u ↦ ENNReal.ofReal (R₁ u))).map
      ((φ ∘ Prod.map id Fin.tail) ∘ ordered) = _
    rw [← Measure.map_map (hφ.comp hMap) ordered.measurable, hK₁, hTail]
  have hP₂ : P₂ = (ξ ⊗ₘ deletionExteriorConditional ρ (loc h₂)).map (φ ∘ Prod.map id (Prod.fst ∘ e₂)) := by
    have hMap : Measurable (Prod.map id Fin.init : Z × (Fin (m + 1) → Torus L) → Z × (Fin m → Torus L)) :=
      measurable_id.prodMap (hInit ▸ measurable_fst.comp e₂.measurable)
    change (π.withDensity (fun u ↦ ENNReal.ofReal (R₂ u))).map
      ((φ ∘ Prod.map id Fin.init) ∘ ordered) = _
    rw [← Measure.map_map (hφ.comp hMap) ordered.measurable, hK₂, hInit]
  have hFP₁ : IsFiniteMeasure P₁ := hP₁ ▸ hFin₁
  have hFP₂ : IsFiniteMeasure P₂ := hP₂ ▸ hFin₂
  have hSign₁ : P₁.toSignedMeasure =
      @Measure.toSignedMeasure _ _
        ((ξ ⊗ₘ deletionExteriorConditional ρ (loc h₁)).map (φ ∘ Prod.map id (Prod.fst ∘ e₁))) hFin₁ := by
    ext t ht
    simp only [Measure.toSignedMeasure_apply_measurable ht, measureReal_def, hP₁]
  have hSign₂ : P₂.toSignedMeasure =
      @Measure.toSignedMeasure _ _
        ((ξ ⊗ₘ deletionExteriorConditional ρ (loc h₂)).map (φ ∘ Prod.map id (Prod.fst ∘ e₂))) hFin₂ := by
    ext t ht
    simp only [Measure.toSignedMeasure_apply_measurable ht, measureReal_def, hP₂]
  exact ⟨hFP₁, hFP₂, by rw [hSign₁, hSign₂]; exact hTV⟩

end
end BoseEinstein
