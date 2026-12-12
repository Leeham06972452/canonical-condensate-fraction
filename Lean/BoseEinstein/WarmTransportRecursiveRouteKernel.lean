import BoseEinstein.WarmTransportMeasuredGoodRoute
import BoseEinstein.GoodSiteRouteEnvironmentMoment

/-! The exact measured kernel for recursively good physical sites. -/

namespace BoseEinstein.GoodSiteRouting

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)

local notation "Pattern" => Finset (Child (base ^ depth))
local notation "Output" => WarmRouteOutput base depth x y
local notation "good" => fun (P : Pattern) ↦ recursivelyGood depth (routePatternLeaf P)
local notation "accept" => fun (P : Pattern) ↦ Accepted depth (good P) (routeObstacle (good P)) x y
local notation "child" => fun (P : Pattern) (j : ℕ) (_ : j < depth) ↦
  routeObstacle_safe_child (recursivelyGood_near (depth := depth) (routePatternLeaf P)) j

/-- Sample the recursive route from the fine bad-site pattern, or record
the rejection flag. Recursive goodness justifies every refinement. -/
def warmPhysicalRoutePatternLaw (P : Pattern) : Measure Output :=
  if hA : accept P then
    ∑ p : GoodRoutePath (good P) x y depth,
      ENNReal.ofReal (acceptedRouteMass hb hA (child P) depth p) • Measure.dirac (WarmRouteOutput.route p.val)
  else Measure.dirac WarmRouteOutput.rejected

theorem isProbabilityMeasure_warmPhysicalRoutePatternLaw (P : Pattern) :
    IsProbabilityMeasure (warmPhysicalRoutePatternLaw hb x y P) := by
  constructor
  unfold warmPhysicalRoutePatternLaw
  by_cases h : accept P
  · rw [dite_eq_left h, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [sum_acceptedRouteMass hb h (child P) depth le_rfl, ENNReal.ofReal_one]
    · exact fun p _ ↦ acceptedRouteMass_nonneg hb h (child P) depth p
  · rw [dite_eq_right h, Measure.dirac_apply_of_mem (mem_univ _)]

local instance : MeasurableSpace Pattern := ⊤

local instance : DiscreteMeasurableSpace Pattern := ⟨fun _ ↦ trivial⟩

variable {E : Type*} [MeasurableSpace E]
variable (leaf : E → (j : ℕ) → Child (base ^ j) → Prop)

private theorem measurable_warmPhysicalLeafPattern
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) :
    Measurable (fun e ↦ routeLeafPattern (leaf e) depth) := by
  apply measurable_to_countable'
  intro P
  have hEq : (fun e ↦ routeLeafPattern (leaf e) depth) ⁻¹' {P} =
      ⋂ v : Child (base ^ depth), {e | leaf e depth v ↔ v ∈ P} := by
    ext e
    simp only [mem_preimage, mem_singleton_iff, Finset.ext_iff, mem_iInter, mem_ofPred_eq,
      mem_routeLeafPattern]
  rw [hEq]
  refine MeasurableSet.iInter fun v ↦ ?_
  by_cases hv : v ∈ P
  · simpa only [hv, iff_true] using hLeaf v
  · have hCompl : MeasurableSet {e | ¬ leaf e depth v} := (hLeaf v).compl
    simpa only [hv, iff_false] using hCompl

/-- The recursive physical route kernel with its original finite sampling
weights and a measurable rejection outcome. -/
def warmPhysicalRouteKernel
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) : Kernel E Output where
  toFun e := warmPhysicalRoutePatternLaw hb x y (routeLeafPattern (leaf e) depth)
  measurable' := (measurable_of_countable (warmPhysicalRoutePatternLaw hb x y)).comp
    (measurable_warmPhysicalLeafPattern leaf hLeaf)

instance isMarkovKernel_warmPhysicalRouteKernel
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) :
    IsMarkovKernel (warmPhysicalRouteKernel hb x y leaf hLeaf) :=
  ⟨fun _ ↦ isProbabilityMeasure_warmPhysicalRoutePatternLaw hb x y _⟩

local notation "A" => {e | Accepted depth (recursivelyGood depth (leaf e))
  (routeObstacle (recursivelyGood depth (leaf e))) x y}

local notation "R" => warmPhysicalRouteKernel hb x y leaf

theorem warmPhysicalRouteKernel_rejected
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) (e : E) :
    R hLeaf e {WarmRouteOutput.rejected} = if e ∈ A then 0 else 1 := by
  let P := routeLeafPattern (leaf e) depth
  have hEq : accept P ↔ e ∈ A := by
    change Accepted depth (recursivelyGood depth (routePatternLeaf P))
      (routeObstacle (recursivelyGood depth (routePatternLeaf P))) x y ↔ _
    unfold P
    rw [recursivelyGood_routePatternLeaf_eq]
    rfl
  change warmPhysicalRoutePatternLaw hb x y P {WarmRouteOutput.rejected} = _
  unfold warmPhysicalRoutePatternLaw
  by_cases h : accept P
  · rw [dite_eq_left h, ite_eq_left (hEq.mp h), Measure.finsetSum_apply]
    simp [Measure.dirac_apply' _ (measurableSet_singleton WarmRouteOutput.rejected)]
  · rw [dite_eq_right h, ite_eq_right (fun he ↦ h (hEq.mpr he))]
    exact Measure.dirac_apply_of_mem (mem_singleton _)

/-- The actual kernel's acceptance probability is the indicator of the
physical recursive endpoint-chain event. -/
theorem warmPhysicalRouteKernel_acceptance
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) (e : E) :
    warmTransportRouteAcceptance (R hLeaf) (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) e =
      (A : Set E).indicator (fun _ ↦ 1) e := by
  change (R hLeaf e).real {WarmRouteOutput.rejected}ᶜ = _
  rw [measureReal_compl (measurableSet_singleton _), probReal_univ, Measure.real_def,
    warmPhysicalRouteKernel_rejected hb x y leaf hLeaf e]
  by_cases he : e ∈ A
  · simp only [ite_eq_left he, ENNReal.toReal_zero, sub_zero, indicator_of_mem he]
  · simp only [ite_eq_right he, ENNReal.toReal_one, sub_self, indicator_of_notMem he]

theorem integral_one_sub_warmPhysicalRouteKernel_acceptance
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v})
    (hLeafAll : ∀ l (v : Child (base ^ l)), MeasurableSet {e | leaf e l v}) (ν : Measure E) :
    (∫ e, 1 - warmTransportRouteAcceptance (R hLeaf) (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) e ∂ν) =
      ν.real (A : Set E)ᶜ := by
  have hA : MeasurableSet (A : Set E) := measurableSet_routeObstacle_accepted leaf hLeafAll depth x y
  simp_rw [warmPhysicalRouteKernel_acceptance]
  have hId : (fun e : E ↦ 1 - (A : Set E).indicator (fun _ ↦ (1 : ℝ)) e) =
      ((A : Set E)ᶜ).indicator (fun _ ↦ (1 : ℝ)) := by
    ext e
    by_cases he : e ∈ A <;> simp [he]
  rw [hId, integral_indicator_const _ hA.compl, smul_eq_mul, mul_one]

/-- Every realized route stays on physically good fine sites. -/
theorem ae_warmPhysicalRouteKernel_good
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) (e : E) :
    ∀ᵐ p ∂(R hLeaf e), match p with
      | .rejected => True
      | .route q => ∀ j ∈ q.val.support, ¬ leaf e depth j := by
  let P := routeLeafPattern (leaf e) depth
  change ∀ᵐ p ∂warmPhysicalRoutePatternLaw hb x y P, _
  unfold warmPhysicalRoutePatternLaw
  split_ifs with hP
  · rw [ae_iff, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p _
    have hGood : recursivelyGood depth (routePatternLeaf P) = recursivelyGood depth (leaf e) :=
      recursivelyGood_routePatternLeaf_eq (leaf e)
    have hp : ∀ j ∈ p.val.val.support, ¬ leaf e depth j := fun j hj ↦
      (recursivelyGood_at_depth depth (leaf e) j).mp (hGood ▸ p.property j hj)
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
    exact Or.inr hp
  · rw [ae_dirac_iff MeasurableSet.of_discrete]
    trivial

/-- Count ordered radius-`radius` encounters of the two drawn routes,
with zero score whenever either draw is rejected. -/
def warmPhysicalRoutePairScore (radius : ℕ) (κ : ℝ) : Output × Output → ℝ
  | (.route p, .route q) => Real.exp (κ * routeEncounterCount
      p.val.support.toFinset q.val.support.toFinset (deletionTorusNearSites radius))
  | _ => 0

private instance warmPhysicalRouteOutput_finite : Finite Output := by
  let read : Output → Option ((periodicGrid (base ^ depth)).Path (ancestor x depth) (ancestor y depth))
    | .rejected => none
    | .route p => some p
  refine Finite.of_injective read ?_
  intro p q h
  cases p <;> cases q <;> simp_all [read]

private theorem warmPhysicalRoutePairScore_nonneg (radius : ℕ) (κ : ℝ) (p : Output × Output) :
    0 ≤ warmPhysicalRoutePairScore x y radius κ p := by
  rcases p with ⟨p, q⟩
  cases p <;> cases q <;> simp [warmPhysicalRoutePairScore, (Real.exp_pos _).le]

set_option maxHeartbeats 1300000 in
/-- Two independent draws from the actual measurable physical kernel have
exactly the route-pattern encounter moment, with the rejection indicator. -/
theorem lintegral_warmPhysicalRoutePatternLaw_pairScore (P : Pattern) (radius : ℕ) (κ : ℝ) :
    let μ := warmPhysicalRoutePatternLaw hb x y P
    (∫⁻ p, ENNReal.ofReal (warmPhysicalRoutePairScore x y radius κ p) ∂(μ.prod μ)) =
      ENNReal.ofReal (routePatternMoment hb x y P radius κ) := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_warmPhysicalRoutePatternLaw hb x y P
  let f (p : Output × Output) := ENNReal.ofReal (warmPhysicalRoutePairScore x y radius κ p)
  have hf : Measurable f := measurable_of_countable _
  change (∫⁻ p, f p ∂(μ.prod μ)) = _
  rw [lintegral_prod f hf.aemeasurable]
  by_cases h : accept P
  · dsimp only [μ, warmPhysicalRoutePatternLaw, routePatternMoment]
    rw [dite_eq_left h, dite_eq_left h]
    simp_rw [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac' _ (measurable_of_countable _)]
    rw [Fintype.sum_prod_type, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro q _
        rw [acceptedRoutePairMass_eq_mul hb h (child P)]
        rw [mul_assoc, ENNReal.ofReal_mul (acceptedRouteMass_nonneg hb h (child P) depth p),
          ENNReal.ofReal_mul (acceptedRouteMass_nonneg hb h (child P) depth q)]
        rfl
      · exact fun q _ ↦ mul_nonneg (acceptedRoutePairMass_nonneg hb h (child P) depth (p, q))
          (Real.exp_pos _).le
    · exact fun p _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg
        (acceptedRoutePairMass_nonneg hb h (child P) depth (p, q)) (Real.exp_pos _).le
  · dsimp only [μ, warmPhysicalRoutePatternLaw, routePatternMoment]
    rw [dite_eq_right h, dite_eq_right h]
    simp [f, warmPhysicalRoutePairScore, lintegral_dirac' _ (Measurable.of_discrete : Measurable _)]

theorem lintegral_warmPhysicalRouteKernel_pairScore
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) (e : E) (radius : ℕ) (κ : ℝ) :
    (∫⁻ p, ENNReal.ofReal (warmPhysicalRoutePairScore x y radius κ p) ∂(R hLeaf e).prod (R hLeaf e)) =
      ENNReal.ofReal (routePatternMoment hb x y (routeLeafPattern (leaf e) depth) radius κ) :=
  lintegral_warmPhysicalRoutePatternLaw_pairScore hb x y _ radius κ

theorem integral_warmPhysicalRouteKernel_pairScore
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) (e : E) (radius : ℕ) (κ : ℝ) :
    (∫ p, warmPhysicalRoutePairScore x y radius κ p ∂(R hLeaf e).prod (R hLeaf e)) =
      routePatternMoment hb x y (routeLeafPattern (leaf e) depth) radius κ := by
  have hMeas : Measurable (warmPhysicalRoutePairScore (depth := depth) x y radius κ) := measurable_of_countable _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (warmPhysicalRoutePairScore_nonneg x y radius κ))
    hMeas.aestronglyMeasurable, lintegral_warmPhysicalRouteKernel_pairScore,
    ENNReal.toReal_ofReal (routePatternMoment_nonneg hb x y _ radius κ)]

theorem routePatternMoment_zero_eq_indicator (P : Pattern) (radius : ℕ) :
    routePatternMoment hb x y P radius 0 = if accept P then 1 else 0 := by
  unfold routePatternMoment
  by_cases h : accept P
  · rw [dite_eq_left h, ite_eq_left h]
    simpa only [zero_mul, Real.exp_zero, mul_one] using sum_acceptedRoutePairMass hb h (child P) depth le_rfl
  · rw [dite_eq_right h, ite_eq_right h]

theorem integral_warmPhysicalRouteKernel_pairScore_sub_zero
    (hLeaf : ∀ v : Child (base ^ depth), MeasurableSet {e | leaf e depth v}) (e : E) (radius : ℕ) (κ : ℝ) :
    (∫ p, (warmPhysicalRoutePairScore x y radius κ p - warmPhysicalRoutePairScore x y radius 0 p)
      ∂(R hLeaf e).prod (R hLeaf e)) =
      routePatternMoment hb x y (routeLeafPattern (leaf e) depth) radius κ -
        routePatternMoment hb x y (routeLeafPattern (leaf e) depth) radius 0 := by
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_warmPhysicalRouteKernel_pairScore, integral_warmPhysicalRouteKernel_pairScore]

end
end BoseEinstein.GoodSiteRouting
