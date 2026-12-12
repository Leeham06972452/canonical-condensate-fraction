import BoseEinstein.DeletionTransportCanonicalAveragedProjection
import BoseEinstein.DeletionTransportEndpointConditionedDraw

/-! # The fixed-stratum transport error after deleting the named mark -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory
open scoped Classical ENNReal

noncomputable section

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (b : Box) (t : SubperiodRemainderTag b)

local notation "Pos" => Torus b.side
local notation "Left" =>
  CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b t.frozen t.selection) t.leftAssignment

set_option maxHeartbeats 850000 in
/-- At a common retained Gibbs section, the two original endpoint
samplers have close exact canonical deletion laws. The two centered
moments use the same accepted route law, each conditioned on its own
distinguished endpoint. Both comparisons use the same surviving names. -/
theorem canonicalSubperiodAcceptedStratum_totalVariation_le
    {base depth level : ℕ} {Good : (j : ℕ) → Child (base ^ j) → Prop}
    {O : (j : ℕ) → Child (base ^ j) → Option (Obstacle base)} {x y : ℕ → Child base}
    (hb : 4 ≤ base) (hAccept : Accepted depth Good O x y) (hLevel : level ≤ depth)
    (hChild : ∀ j < depth, ∀ (v : Child (base ^ j)) (u : Child base), Good j v → Safe (O j v) u →
      Good (j + 1) (nextPoint base j (v, u)))
    (k : A ↪ Left) (held : {i : Left // i ∉ Set.range k} → Pos)
    (z : SubperiodFrozenMarkExterior b t.frozen)
    (recorded : CanonicalSubperiodRecordedLiveMark b t.frozen t.selection → Pos)
    (π : Measure (A → Pos)) [IsProbabilityMeasure π]
    (site : Bool → Child (base ^ level)) (endpoint : Bool → PMF A)
    (draw : GoodRoutePath Good x y level → Child (base ^ level) → PMF A)
    (hEndpoint : ∀ s p, draw p (site s) = endpoint s)
    (R : Bool → GoodRoutePath Good x y level → (Child (base ^ level) → A) → (A → Pos) → ℝ)
    (hR : ∀ s p a, Integrable (R s p a) π) (hN : ∀ s p a, 0 ≤ᵐ[π] R s p a)
    (C : Bool → ℝ) (δ : ℝ≥0∞) :
    let P := GoodRoutePath Good x y level
    let D := P × (Child (base ^ level) → A)
    let mass := acceptedRouteMass hb hAccept hChild level
    let w (p : P) (a : Child (base ^ level) → A) := mass p *
      deletionLabelAssignmentMass (fun j ↦ (draw p j).toMeasure) a
    let w₀ (s : Bool) (i : A) (d : D) := mass d.1 * deletionLabelAssignmentMass
      (fun j ↦ (deletionConditionedSitePMF (draw d.1) (site s) i j).toMeasure) d.2
    let Q (s : Bool) (p : P) (a : Child (base ^ level) → A) := π.withDensity (fun u ↦ ENNReal.ofReal (R s p a u))
    let hQ (s : Bool) (p : P) (a : Child (base ^ level) → A) : IsFiniteMeasure (Q s p a) :=
      isFiniteMeasure_withDensity_ofReal (hR s p a).2
    let T (s : Bool) (p : P) (a : Child (base ^ level) → A) :=
      @deletionCanonicalUniformRouteLaw A b t k (a (site s)) held z recorded (Q s p a) (hQ s p a)
    let B (i : A) := deletionCanonicalUniformRouteLaw b t k i held z recorded π
    let L (s : Bool) (i : A) := averagedDeletionLikelihood Finset.univ (w₀ s i) (fun d ↦ R s d.1 d.2)
    (∀ s i, 0 < (endpoint s).toMeasure.real {i} → Integrable (fun u ↦ (L s i u - 1) ^ 2) π ∧
      (∫ u, (L s i u - 1) ^ 2 ∂π) ≤ C s) →
    (∀ p a, 0 < w p a → (T false p a - T true p a).totalVariation Set.univ ≤ δ) →
    ((∑ i, (endpoint false).toMeasure.real {i} • B i) - ∑ i, (endpoint true).toMeasure.real {i} • B i).totalVariation
      Set.univ ≤ ENNReal.ofReal (Real.sqrt (C false)) + δ + ENNReal.ofReal (Real.sqrt (C true)) := by
  intro P D mass w w₀ Q hQ T B L hMoment hRoute
  have hWeight (s : Bool) (i : A) (d : D) : 0 ≤ w₀ s i d :=
    mul_nonneg (acceptedRouteMass_nonneg hb hAccept hChild level d.1)
      (deletionLabelAssignmentMass_nonneg _ _)
  have hFixed (s : Bool) (i : A) (d : D) (hd : 0 < w₀ s i d) : d.2 (site s) = i := by
    have hMass : 0 < deletionLabelAssignmentMass
        (fun j ↦ (deletionConditionedSitePMF (draw d.1) (site s) i j).toMeasure) d.2 :=
      pos_of_mul_pos_right hd (acceptedRouteMass_nonneg hb hAccept hChild level d.1)
    have hSupp := deletionLabelAssignmentMass_pos_support _ d.2 hMass (site s)
    simpa [deletionConditionedSitePMF, PMF.support_pure] using hSupp
  have hCentered (s : Bool) (i : A) (hi : 0 < (endpoint s).toMeasure.real {i}) :
      ((∑ p, ∑ a, w₀ s i (p, a) • T s p a) - B i).totalVariation Set.univ ≤ ENNReal.ofReal (Real.sqrt (C s)) := by
    let N (d : D) := @deletionCanonicalUniformRouteLaw A b t k i held z recorded (Q s d.1 d.2) (hQ s d.1 d.2)
    have hEq : (∑ d : D, w₀ s i d • N d) = ∑ p, ∑ a, w₀ s i (p, a) • T s p a := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : 0 < w₀ s i (p, a)
      · have hi : a (site s) = i := hFixed s i (p, a) h
        change w₀ s i (p, a) • _ = w₀ s i (p, a) • _
        simp only [N, T, hi]
      · rw [show w₀ s i (p, a) = 0 from le_antisymm (le_of_not_gt h) (hWeight s i (p, a)), zero_smul, zero_smul]
    rw [← hEq]
    exact deletionCanonicalUniformRouteLaw_averagedLikelihood_centeredError_le b t k i held z recorded π Finset.univ
      (w₀ s i) (fun d : D ↦ R s d.1 d.2) (fun d _ ↦ hWeight s i d)
      (fun d ↦ hR s d.1 d.2) (fun d ↦ hN s d.1 d.2) (hMoment s i hi).1 (hMoment s i hi).2
  refine deletionAcceptedRouteDraw_endpointTotalVariation_le hb hAccept hLevel hChild
    (site false) (site true) (endpoint false) (endpoint true) draw (hEndpoint false) (hEndpoint true)
    B B (T false) (T true) _ _ δ ?_ (hCentered true) hRoute
  intro i hi
  have hEq : B i - ∑ p, ∑ a, w₀ false i (p, a) • T false p a =
      -((∑ p, ∑ a, w₀ false i (p, a) • T false p a) - B i) := by abel
  rw [hEq, SignedMeasure.totalVariation_neg]
  exact hCentered false i hi

end
end BoseEinstein
