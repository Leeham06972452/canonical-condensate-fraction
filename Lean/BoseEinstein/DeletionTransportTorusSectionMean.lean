import BoseEinstein.DeletionTransportConditionalTorusOverlap
import BoseEinstein.DeletionTransportSectionMean

/-! # Positive partitions and unit mean for the physical section tilt -/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I]

/-- The tilted retained partition is positive under the local exclusion
cap, after freezing the complement of its route labels. -/
theorem deletionRetainedPositionWeight_torus_partition_pos
    (L : SideLength) (S : Finset I) (anchor : I → Torus L) (r s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ r)
    (fixed : Finset K) (center : K → Torus L) (y : {i // i ∉ S} → Torus L)
    (g : I → Torus L → ℝ) (hSupport : ∀ i x, g i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * r)
    {M ε : ℝ} {d dExt : ℕ} (hM : 0 ≤ M) (hε : ε < 1)
    (hg : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i))
    (hCap : ∀ i : S, (deletionTorusAnchorNeighbors L (fun j : S ↦ anchor j) (50 * r) i).card ≤ d)
    (hExt : ∀ i : S, (deletionRouteLocalCenters L r S fixed center y (anchor i)).card ≤ dExt) :
    let v := 4 * Real.pi * s ^ 3
    let c := 1 - M * ((dExt : ℝ) * v)
    0 < c → 0 < 1 - (M / c) * (((2 * d : ℕ) : ℝ) * v) →
    (M / c) * v / (1 - (M / c) * (((2 * d : ℕ) : ℝ) * v)) ≤ ε →
    0 < ∫ w, deletionRetainedPositionWeight S (fun x z ↦ torusDistance L x z ≤ s)
      (fun i ↦ (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ.indicator (g i)) (y, w)
      ∂Measure.pi (fun _ : S ↦ (volume : Measure (Torus L))) := by
  intro v c hc hSmall hLoss
  let μ := (volume : Measure (Torus L))
  let bad := fun x z : Torus L ↦ torusDistance L x z ≤ s
  let H := fun x z ↦ if bad x z then (0 : ℝ) else 1
  let E := deletionTorusAnchorEdges L (fun j : S ↦ anchor j) r s
  let ext (i : S) := deletionRouteLocalCenters L r S fixed center y (anchor i)
  let ball := fun k ↦ deletionTorusExclusionBall L (Sum.elim center y k) s
  let mask (i : S) := (⋃ k ∈ ext i, ball k)ᶜ.indicator (g i)
  let t := (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ
  let norm (i : S) := deletionNormalizedDensity μ (mask i)
  let mass (i : S) := ∫ x, mask i x ∂μ
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hBMeas (k) : MeasurableSet (ball k) :=
    measurableSet_deletionTorusExclusionBall L (Sum.elim center y k) s
  have hBVol (k) : μ.real (ball k) ≤ v :=
    volume_deletionTorusExclusionBall_le L (Sum.elim center y k) hs₀
  have hNorm (i : S) := deletionNormalizedExterior_bounds (ext i) ball (hExt i)
    (hg.integrable i ()) (hg.nonneg i ()) (hg.normalized i ()) (fun k _ ↦ hBMeas k)
    hv (fun k _ ↦ hBVol k) hM (hg.upper i ()) hc
  have hMass (i : S) : 0 < mass i :=
    hc.trans_le (deletionExteriorMass_bounds (ext i) ball (hExt i)
      (hg.integrable i ()) (hg.nonneg i ()) (hg.normalized i ()) (fun k _ ↦ hBMeas k)
      hv (fun k _ ↦ hBVol k) hM (hg.upper i ())).1
  have hScale (i : S) (x : Torus L) : mask i x = mass i * norm i x := by
    change mask i x = mass i * (mask i x / mass i)
    rw [← mul_div_assoc, mul_comm (mass i), mul_div_cancel_right₀ _ (hMass i).ne']
  have hPart : 0 < ∫ w, deletionPositionGibbsWeight E norm H w ∂Measure.pi (fun _ : S ↦ μ) := by
    rw [← deletionSectionPartition_univ μ (fun _ : S ↦ 0)]
    exact deletionPositionGibbsSectionPartition_pos μ Finset.univ (fun _ : S ↦ 0) E norm bad
      (fun e he ↦ ((mem_deletionTorusAnchorEdges ..).1 he).1)
      (measurableSet_le (continuous_torusDistance L).measurable measurable_const)
      (fun x z ↦ by dsimp [bad]; rw [torusDistance_comm L x z])
      (fun i ↦ (hNorm i).1) (fun i ↦ (hNorm i).2.2.1)
      (fun i ↦ (hNorm i).2.1) (div_nonneg hM hc.le) (fun i ↦ (hNorm i).2.2.2) hv
      (fun z ↦ by simpa only [bad, deletionTorusExclusionBall, torusDistance_comm L]
        using volume_deletionTorusExclusionBall_le L z hs₀)
      (fun i _ ↦ card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap L
        (fun j : S ↦ anchor j) (hs₀.trans hs) hs i (hCap i))
      hSmall hLoss hε (fun _ _ hi _ ↦ (hi (Finset.mem_univ _)).elim)
      (fun _ hi ↦ (hi (Finset.mem_univ _)).elim)
  have hWeight (w : S → Torus L) :
      deletionRetainedPositionWeight S bad (fun i ↦ t.indicator (g i)) (y, w) =
        (∏ i, mass i) * deletionPositionGibbsWeight E norm H w := by
    have hLocal : deletionRetainedPositionUnary S bad (fun i ↦ t.indicator (g i)) y = mask := by
      funext i
      exact deletionRetainedPositionUnary_eq_localCenters L S fixed center y anchor hs g i (hSupport i)
    have hSupp (i : I) (x : Torus L) (hx : t.indicator (g i) x ≠ 0) :
        torusDistance L (anchor i) x ≤ 6 * r :=
      hSupport i x fun h ↦ hx (by simp [h])
    rw [deletionRetainedPositionWeight_torusAnchorEdges L S anchor r s _ y w hSupp, hLocal]
    unfold deletionPositionGibbsWeight
    simp_rw [hScale, Finset.prod_mul_distrib, mul_assoc]
    rfl
  change 0 < ∫ w, deletionRetainedPositionWeight S bad (fun i ↦ t.indicator (g i)) (y, w) ∂_
  simp_rw [hWeight, integral_const_mul]
  exact mul_pos (Finset.prod_pos fun i _ ↦ hMass i) hPart

/-- The actual route likelihood under the frozen torus Gibbs probability
law has mean one. In particular, the route change incurs no loss of mass. -/
theorem deletionSectionLikelihood_torus_integrable_mean_one
    (L : SideLength) (S : Finset I) (anchor : I → Torus L) (r s : ℝ) (hs₀ : 0 ≤ s) (hs : s ≤ r)
    (fixed : Finset K) (center : K → Torus L) (f g : I → Torus L → ℝ)
    (h₀ : ∀ i ∉ S, g i = f i)
    (hSupport : ∀ i x, f i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * r)
    {M ε G : ℝ} {d dExt : ℕ} (hM : 0 ≤ M) (hε : ε < 1)
    (hf : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ f i))
    (hg : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ g i))
    (hDom : ∀ i x, g i x ≤ G * f i x)
    (hCap : ∀ i : S, (deletionTorusAnchorNeighbors L (fun j : S ↦ anchor j) (50 * r) i).card ≤ d) :
    let vol := 4 * Real.pi * s ^ 3
    let c := 1 - M * ((dExt : ℝ) * vol)
    let fix := fun (z : I → Torus L → ℝ) i ↦
      (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ.indicator (z i)
    let bad := fun x z : Torus L ↦ torusDistance L x z ≤ s
    let F := deletionCompleteGibbsWeight bad (fix f)
    let G' := deletionCompleteGibbsWeight bad (fix g)
    let split := splitConfinedGroups (fun _ : I ↦ Torus L) S
    let μS := Measure.pi (fun _ : S ↦ (volume : Measure (Torus L)))
    let μOut := Measure.pi (fun _ : {i // i ∉ S} ↦ (volume : Measure (Torus L)))
    let μI := Measure.pi (fun _ : I ↦ (volume : Measure (Torus L)))
    let base := μI.withDensity (fun w ↦ ENNReal.ofReal (deletionNormalizedDensity μI F w))
    let R := deletionSectionLikelihood (fun _ : I ↦ volume) S F G'
    0 < c → 0 < 1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol) →
    (M / c) * vol / (1 - (M / c) * (((2 * d : ℕ) : ℝ) * vol)) ≤ ε →
    IsProbabilityMeasure base →
    (∀ᵐ y ∂deletionExteriorMeasure μOut μS (F ∘ split.symm),
      ∀ i : S, (deletionRouteLocalCenters L r S fixed center y (anchor i)).card ≤ dExt) →
    Integrable R base ∧ (∫ u, R u ∂base) = 1 := by
  intro vol c fix bad F G' split μS μOut μI base R hc hSmall hLoss hBase hExt
  have hBad : MeasurableSet {p : Torus L × Torus L | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance L).measurable measurable_const
  have hFixed :
      MeasurableSet (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ :=
    (MeasurableSet.biUnion (Finset.countable_toSet fixed)
      (fun k _ ↦ measurableSet_deletionTorusExclusionBall L (center k) s)).compl
  have hProps (w : I → Torus L → ℝ)
      (hw : DeletionGibbsUnaryBounds volume M (fun i (_ : Unit) ↦ w i)) :=
    deletionCompleteGibbsWeight_properties (μ := volume) bad hBad (fix w)
      (fun i ↦ (hw.measurable i ()).indicator hFixed) (fun i ↦ (hw.integrable i ()).indicator hFixed)
      (fun i ↦ Set.indicator_nonneg fun x _ ↦ hw.nonneg i () x)
  obtain ⟨hFmeas, hFint, hF₀⟩ := hProps f hf
  obtain ⟨hGmeas, _, hG₀⟩ := hProps g hg
  apply deletionSectionLikelihood_integrable_mean_one volume S hFmeas hGmeas hF₀ hG₀ hFint hBase
  · have hSupportG (i : I) (x : Torus L) (hx : g i x ≠ 0) :
        torusDistance L (anchor i) x ≤ 6 * r := by
      apply hSupport i x
      intro hfz
      have he := hDom i x
      rw [hfz, mul_zero] at he
      exact hx (le_antisymm he (hg.nonneg i () x))
    filter_upwards [hExt, deletionExteriorMeasure_ae_partition_pos μOut μS
      (hFmeas.comp split.symm.measurable) (fun p ↦ hF₀ (split.symm p))] with y hy hyZ
    let C := deletionCompleteGibbsWeight bad (fun i : {i // i ∉ S} ↦ fix f i) y
    have hOut : (fun i : {i // i ∉ S} ↦ fix g i) = (fun i : {i // i ∉ S} ↦ fix f i) := by
      funext i
      dsimp [fix]
      rw [h₀ i i.property]
    have hFactorF (v : S → Torus L) : F (split.symm (y, v)) =
        C * deletionRetainedPositionWeight S bad (fix f) (y, v) :=
      deletionPositionGibbsWeight_split_retained S bad (fix f) y v
    have hFactorG (v : S → Torus L) : G' (split.symm (y, v)) =
        C * deletionRetainedPositionWeight S bad (fix g) (y, v) := by
      dsimp only [G', split, deletionCompleteGibbsWeight]
      rw [deletionPositionGibbsWeight_split_retained, hOut]
      rfl
    have hPartG := deletionRetainedPositionWeight_torus_partition_pos L S anchor r s hs₀ hs fixed
      center y g hSupportG hM hε hg hCap hy hc hSmall hLoss
    have hFPart₀ : 0 ≤ ∫ v, deletionRetainedPositionWeight S bad (fix f) (y, v) ∂μS := by
      apply integral_nonneg
      intro v
      unfold deletionRetainedPositionWeight deletionPositionGibbsWeight
      exact mul_nonneg (Finset.prod_nonneg fun i _ ↦
        Set.indicator_nonneg (fun x _ ↦ Set.indicator_nonneg
          (fun z _ ↦ hf.nonneg i () z) x) (v i))
        (Finset.prod_nonneg fun e _ ↦ by
          change 0 ≤ if bad (v e.1) (v e.2) then (0 : ℝ) else 1
          split <;> norm_num)
    change 0 < ∫ v, F (split.symm (y, v)) ∂μS at hyZ
    change 0 < ∫ v, G' (split.symm (y, v)) ∂μS
    simp only [hFactorF, integral_const_mul] at hyZ
    simp only [hFactorG, integral_const_mul]
    exact mul_pos (pos_of_mul_pos_left hyZ hFPart₀) hPartG
  · filter_upwards with y
    filter_upwards with v hv
    change deletionCompleteGibbsWeight bad (fix g) (split.symm (y, v)) = 0
    change deletionCompleteGibbsWeight bad (fix f) (split.symm (y, v)) = 0 at hv
    rw [deletionCompleteGibbsWeight_eq_indicator] at hv ⊢
    split_ifs at hv ⊢
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hv
      have hDomFixed (i : I) (x : Torus L) : fix g i x ≤ G * fix f i x := by
        dsimp only [fix]
        by_cases hx : x ∈ (⋃ k ∈ fixed, deletionTorusExclusionBall L (center k) s)ᶜ
        · simpa only [Set.indicator_of_mem hx] using hDom i x
        · simp only [Set.indicator_of_notMem hx, mul_zero, le_refl]
      have h := hDomFixed i (split.symm (y, v) i)
      rw [hi, mul_zero] at h
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (le_antisymm h (Set.indicator_nonneg (fun z _ ↦ hg.nonneg i () z) _))
    · rfl

end
end BoseEinstein
