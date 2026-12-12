import BoseEinstein.DeletionTransportRouteProjection
import BoseEinstein.DeletionTransportProjectedTV

/-! # Comparison of the two route projections on the torus -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem nonzero_of_deletionCompleteGibbsWeight {I X : Type*}
    [Fintype I] [DecidableEq I] (bad : X → X → Prop) [DecidableRel bad]
    (f : I → X → ℝ) (y : I → X) (h : deletionCompleteGibbsWeight bad f y ≠ 0) (i : I) :
    f i (y i) ≠ 0 := by
  classical
  rw [deletionCompleteGibbsWeight_eq_indicator] at h
  split at h
  · exact (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i)
  · exact (h rfl).elim

/-- The normalized route laws, after their respective endpoint deletions and any common
measurable relabeling, differ in total variation by an amount controlled by the anchor
degrees at the two deleted endpoints. -/
theorem deletionRouteProjected_totalVariation_torus_le
    (L : SideLength) {A K Y : Type*} [Fintype K] [MeasurableSpace Y]
    {m d : ℕ} (mark : Fin (m + 1) ↪ A) (f : A → Torus L → ℝ) (g : Fin m → Torus L → ℝ)
    (ext extAnchor : K → Torus L) (anchor : A → Torus L)
    {r s M : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hf : ∀ a, Measurable (f a) ∧ Integrable (f a) volume ∧ (∫ z, f a z) = 1 ∧
      ∀ z, 0 ≤ f a z ∧ f a z ≤ M ∧ (f a z ≠ 0 → torusDistance L (anchor a) z ≤ 6 * r))
    (hg : ∀ i, Measurable (g i) ∧ Integrable (g i) volume ∧
      ∀ z, 0 ≤ g i z ∧ (g i z ≠ 0 →
        torusDistance L (anchor (mark i.succ)) z ≤ 6 * r ∧
        torusDistance L (anchor (mark i.castSucc)) z ≤ 6 * r))
    (hExt : ∀ j, torusDistance L (extAnchor j) (ext j) ≤ 6 * r)
    (hFirst : ((Finset.univ : Finset (K ⊕ Fin m)).filter fun j ↦ torusDistance L
      (anchor (mark 0)) (Sum.elim extAnchor (fun i ↦ anchor (mark i.succ)) j) ≤ 13 * r).card ≤ d)
    (hLast : ((Finset.univ : Finset (K ⊕ Fin m)).filter fun j ↦ torusDistance L
      (anchor (mark (Fin.last m)))
      (Sum.elim extAnchor (fun i ↦ anchor (mark i.castSucc)) j) ≤ 13 * r).card ≤ d)
    {φ : (Fin m → Torus L) → Y} (hφ : Measurable φ) :
    let ε := M * (d : ℝ) * (4 * Real.pi * s ^ 3)
    let μ : Measure (Torus L) := volume
    let ρ := Measure.pi fun _ : Fin (m + 1) ↦ μ
    let ν := Measure.pi fun _ : Fin m ↦ μ
    let fixed := deletionRetainedFixedAllowed L Finset.univ ext s
    let bad := fun z w ↦ torusDistance L z w ≤ s
    let W := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i))
    let F₁ := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange1 mark f g (mark i)))
    let F₂ := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange2 mark f g (mark i)))
    ε < 1 → (0 < ∫ y, W y ∂ν) →
    SignedMeasure.totalVariation
      (((ρ.withDensityᵥ (deletionNormalizedDensity ρ F₁)).map Fin.tail).map φ -
        ((ρ.withDensityᵥ (deletionNormalizedDensity ρ F₂)).map Fin.init).map φ)
      univ ≤ ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) := by
  classical
  intro ε μ ρ ν fixed bad W F₁ F₂ hε hPos
  let a₁ := deletionRouteAnchorFactor (m := m) μ bad fixed (f (mark 0))
  let a₂ := deletionRouteAnchorFactor (m := m) μ bad fixed (f (mark (Fin.last m)))
  have hBad : MeasurableSet {p : Torus L × Torus L | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance L).measurable measurable_const
  have hFixed : MeasurableSet fixed :=
    measurableSet_deletionRetainedFixedAllowed L Finset.univ ext s
  have hM : 0 ≤ M := ((hf (mark 0)).2.2.2 (anchor (mark 0))).1.trans
    ((hf (mark 0)).2.2.2 (anchor (mark 0))).2.1
  have hε₀ : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have hSupport (y : Fin m → Torus L) (hy : W y ≠ 0) (i : Fin m) : g i (y i) ≠ 0 := by
    have hi := nonzero_of_deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i)) y hy i
    intro hz
    exact hi (by simp [Set.indicator_apply, hz])
  have hClip : ∀ᵐ y ∂ν, W y ≠ 0 → a₁ y ∈ Icc (1 - ε) 1 ∧ a₂ y ∈ Icc (1 - ε) 1 := by
    refine Eventually.of_forall fun y hy ↦ ⟨?_, ?_⟩
    · let a := mark 0
      exact deletionRouteAnchorFactor_torus_bounds L ext y (anchor a)
        (Sum.elim extAnchor (fun i ↦ anchor (mark i.succ))) hs hsr
        (hf a).2.1 (hf a).2.2.1 (fun z ↦ ((hf a).2.2.2 z).1)
        (fun z ↦ ((hf a).2.2.2 z).2.1) (fun z ↦ ((hf a).2.2.2 z).2.2)
        (Sum.rec hExt fun i ↦ (((hg i).2.2 (y i)).2 (hSupport y hy i)).1) hFirst
    · let a := mark (Fin.last m)
      exact deletionRouteAnchorFactor_torus_bounds L ext y (anchor a)
        (Sum.elim extAnchor (fun i ↦ anchor (mark i.castSucc))) hs hsr
        (hf a).2.1 (hf a).2.2.1 (fun z ↦ ((hf a).2.2.2 z).1)
        (fun z ↦ ((hf a).2.2.2 z).2.1) (fun z ↦ ((hf a).2.2.2 z).2.2)
        (Sum.rec hExt fun i ↦ (((hg i).2.2 (y i)).2 (hSupport y hy i)).2) hLast
  have hG (i : Fin m) : Measurable (g i) ∧ Integrable (g i) μ ∧ ∀ z, 0 ≤ g i z :=
    ⟨(hg i).1, (hg i).2.1, fun z ↦ ((hg i).2.2 z).1⟩
  obtain ⟨hI₁, hI₂, hQ₁, hQ₂, hDist⟩ := deletionRouteProjectedDensities_distance_le
    μ mark f g bad hBad hFixed hG (fun a ↦ (hf a).1) hε₀ hε hPos hClip
  have hF (a : A) : Measurable (f a) ∧ Integrable (f a) μ ∧ ∀ z, 0 ≤ f a z :=
    ⟨(hf a).1, (hf a).2.1, fun z ↦ ((hf a).2.2.2 z).1⟩
  have hSymm (z w : Torus L) : bad z w ↔ bad w z := by
    dsimp [bad]
    rw [torusDistance_comm]
  obtain ⟨hLaw₁, hLaw₂⟩ := deletionRouteProjectedSignedLaws
    μ mark f g bad hBad hSymm hFixed hF hG hI₁ hI₂ hQ₁ hQ₂
  change SignedMeasure.totalVariation
    (((ρ.withDensityᵥ (deletionNormalizedDensity ρ F₁)).map Fin.tail).map φ -
      ((ρ.withDensityᵥ (deletionNormalizedDensity ρ F₂)).map Fin.init).map φ)
    univ ≤ _
  change (ρ.withDensityᵥ (deletionNormalizedDensity ρ F₁)).map Fin.tail = _ at hLaw₁
  change (ρ.withDensityᵥ (deletionNormalizedDensity ρ F₂)).map Fin.init = _ at hLaw₂
  rw [hLaw₁, hLaw₂]
  exact (deletionProjected_totalVariation_le hφ hI₁ hI₂).trans (ENNReal.ofReal_le_ofReal hDist)

end
end BoseEinstein
