import BoseEinstein.WarmTransportOrderedRouteTV
import BoseEinstein.DeletionTransportRouteComparison

/-! The two changed warm route densities after integrating their deleted endpoint. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {A X : Type*} [MeasurableSpace X] {m : ℕ}

/-- At a common held record the conditional route comparison is the
one-coordinate comparison for the two integrated endpoint factors. -/
theorem deletionRouteMarginalDensity_changes_distance_le
    (μ : Measure X) [IsFiniteMeasure μ] (mark : Fin (m + 1) ↪ A)
    (f : A → X → ℝ) (g : Fin m → X → ℝ)
    (bad : X → X → Prop) [DecidableRel bad]
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSymm : ∀ x y, bad x y ↔ bad y x)
    {fixed : Set X} (hFixed : MeasurableSet fixed)
    (hf : ∀ a, Measurable (f a))
    (hg : ∀ i, Measurable (g i) ∧ Integrable (g i) μ ∧ ∀ x, 0 ≤ g i x)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    let ν := Measure.pi fun _ : Fin m ↦ μ
    let W := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i))
    let F₁ := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange1 mark f g (mark i)))
    let F₂ := deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange2 mark f g (mark i)))
    (0 < ∫ y, W y ∂ν) →
    (∀ᵐ y ∂ν, W y ≠ 0 →
      deletionRouteAnchorFactor μ bad fixed (f (mark 0)) y ∈ Icc (1 - ε) 1 ∧
        deletionRouteAnchorFactor μ bad fixed (f (mark (Fin.last m))) y ∈ Icc (1 - ε) 1) →
    (∫ y, |deletionRouteMarginalDensity ν μ (deletionRouteSplitFirst m) (F₁ ∘ Prod.snd) ((), y) -
      deletionRouteMarginalDensity ν μ (deletionRouteSplitLast m) (F₂ ∘ Prod.snd) ((), y)| ∂ν) ≤
        (1 - ε)⁻¹ - (1 - ε) := by
  intro ν W F₁ F₂ hPos hClip
  have h₁ (y : Fin m → X) :
      deletionRouteMarginalWeight μ (deletionRouteSplitFirst m) (F₁ ∘ Prod.snd) ((), y) =
        W y * deletionRouteAnchorFactor μ bad fixed (f (mark 0)) y := by
    unfold deletionRouteMarginalWeight deletionRouteAnchorFactor
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Function.comp_apply, deletionRouteSplitFirst_symm_apply]
    exact deletionRouteChange1_weight_cons bad hSymm mark f g fixed y z
  have h₂ (y : Fin m → X) :
      deletionRouteMarginalWeight μ (deletionRouteSplitLast m) (F₂ ∘ Prod.snd) ((), y) =
        W y * deletionRouteAnchorFactor μ bad fixed (f (mark (Fin.last m))) y := by
    unfold deletionRouteMarginalWeight deletionRouteAnchorFactor
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Function.comp_apply, deletionRouteSplitLast_symm_apply]
    exact deletionRouteChange2_weight_snoc bad hSymm mark f g fixed y z
  simp_rw [deletionRouteMarginalDensity, h₁, h₂]
  exact (deletionRouteProjectedDensities_distance_le μ mark f g bad hBad hFixed hg hf hε₀ hε₁ hPos hClip).2.2.2.2

end

namespace OpenArmWholePeriodStitch

noncomputable section

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "first" => s.RootRemovedFreezeRecord t.frozen (mark 0)
local notation "R" => s.warmTransportOrderedRouteComplement t mark
local notation "erase" => s.warmTransportOrderedRouteErase t mark hRoot
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))

set_option maxHeartbeats 1200000 in
/-- Quantitative comparison of the two resampled and physically erased
warm route laws on the same held distribution. The two lost anchor
integrals control the total variation after the common original readout. -/
theorem warmTransportOrderedRouteChanges_totalVariation_le
    (ξ : Measure Held) [IsProbabilityMeasure ξ] (W₁ W₂ : Held × (Fin (m + 1) → X) → ℝ)
    (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    (hW₁₀ : ∀ p, 0 ≤ W₁ p) (hW₂₀ : ∀ p, 0 ≤ W₂ p)
    (hPos₁ : ∀ᵐ a ∂ξ, 0 < ∫ u, W₁ (a, u) ∂ρ)
    (hPos₂ : ∀ᵐ a ∂ξ, 0 < ∫ u, W₂ (a, u) ∂ρ)
    {Y : Type*} [MeasurableSpace Y] (read : first → Y) (hRead : Measurable read)
    (bad : X → X → Prop) [DecidableRel bad]
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2}) (hSymm : ∀ x y, bad x y ↔ bad y x)
    (fixed : Held → Set X) (f : Held → s.Active → X → ℝ) (g : Held → Fin m → X → ℝ)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    let P := (ξ ⊗ₘ deletionExteriorConditional ρ W₁).map
      (fun p ↦ read (erase 0 (p.1, Fin.tail p.2)))
    let Q := (ξ ⊗ₘ deletionExteriorConditional ρ W₂).map
      (fun p ↦ read ((R).symm (erase (Fin.last m) (p.1, Fin.init p.2))))
    (∀ᵐ a ∂ξ, MeasurableSet (fixed a) ∧ (∀ j, Measurable (f a j)) ∧
      (∀ i, Measurable (g a i) ∧ Integrable (g a i) volume ∧ ∀ x, 0 ≤ g a i x) ∧
      (∀ u, W₁ (a, u) = deletionCompleteGibbsWeight bad
        (fun i ↦ (fixed a).indicator (deletionRouteChange1 mark (f a) (g a) (mark i))) u) ∧
      (∀ u, W₂ (a, u) = deletionCompleteGibbsWeight bad
        (fun i ↦ (fixed a).indicator (deletionRouteChange2 mark (f a) (g a) (mark i))) u) ∧
      (let W := deletionCompleteGibbsWeight bad (fun i ↦ (fixed a).indicator (g a i))
       (0 < ∫ y, W y ∂ν) ∧
        ∀ᵐ y ∂ν, W y ≠ 0 →
          deletionRouteAnchorFactor volume bad (fixed a) (f a (mark 0)) y ∈ Icc (1 - ε) 1 ∧
          deletionRouteAnchorFactor volume bad (fixed a) (f a (mark (Fin.last m))) y ∈ Icc (1 - ε) 1)) →
    ∃ (hP : IsFiniteMeasure P) (hQ : IsFiniteMeasure Q),
      (@Measure.toSignedMeasure _ _ P hP - @Measure.toSignedMeasure _ _ Q hQ).totalVariation univ ≤
        ENNReal.ofReal ((1 - ε)⁻¹ - (1 - ε)) := by
  intro P Q hSections
  apply s.warmTransportOrderedRoute_totalVariation_le t mark hRoot ξ W₁ W₂ hW₁ hW₂ hW₁₀ hW₂₀
    hPos₁ hPos₂ read hRead
  filter_upwards [hSections] with a ha
  obtain ⟨hFixed, hf, hg, h₁, h₂, hPos, hClip⟩ := ha
  simpa only [deletionRouteMarginalDensity, deletionRouteMarginalWeight, Function.comp_apply,
    h₁, h₂] using deletionRouteMarginalDensity_changes_distance_le volume mark (f a) (g a) bad hBad
      hSymm hFixed hf hg hε₀ hε₁ hPos hClip

end
end OpenArmWholePeriodStitch
end BoseEinstein
