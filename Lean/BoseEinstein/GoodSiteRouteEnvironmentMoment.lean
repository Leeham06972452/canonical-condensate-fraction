import BoseEinstein.GoodSiteRouteAcceptedMoment
import BoseEinstein.GoodSiteRouteAcceptanceBound

/-! # Averaging the sampled route law over the measured environment -/

namespace BoseEinstein.GoodSiteRouting

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {b depth : ℕ}

/-- The finite set of bad sites observed at the finest grid. -/
def routeLeafPattern (leaf : (l : ℕ) → Child (b ^ l) → Prop) (depth : ℕ) : Finset (Child (b ^ depth)) :=
  by classical exact Finset.univ.filter (leaf depth)

theorem mem_routeLeafPattern (leaf : (l : ℕ) → Child (b ^ l) → Prop) (depth : ℕ) (v : Child (b ^ depth)) :
    v ∈ routeLeafPattern leaf depth ↔ leaf depth v := by
  classical
  simp [routeLeafPattern]

/-- Recover the fine badness predicate from a finite pattern. -/
def routePatternLeaf (P : Finset (Child (b ^ depth))) (l : ℕ) (v : Child (b ^ l)) : Prop :=
  ∃ h : l = depth, (Equiv.cast (congrArg (fun n ↦ Child (b ^ n)) h)) v ∈ P

theorem routePatternLeaf_at_depth (P : Finset (Child (b ^ depth))) (v : Child (b ^ depth)) :
    routePatternLeaf P depth v ↔ v ∈ P := by
  constructor
  · rintro ⟨_, hv⟩
    exact hv
  · exact fun hv ↦ ⟨rfl, hv⟩

private theorem recursiveBad_congr_at_leaf (f g : (j : ℕ) → Child (b ^ j) → Prop)
    (d l : ℕ) (h : ∀ v : Child (b ^ (l + d)), f (l + d) v ↔ g (l + d) v) (v : Child (b ^ l)) :
    recursiveBad f d l v ↔ recursiveBad g d l v := by
  induction d generalizing l v with
  | zero => exact h v
  | succ d ih =>
    have h' : ∀ w : Child (b ^ ((l + 1) + d)), f ((l + 1) + d) w ↔ g ((l + 1) + d) w := by
      rwa [show (l + 1) + d = l + (d + 1) by omega]
    simp only [recursiveBad, ih (l + 1) h']

theorem recursivelyGood_routePatternLeaf_eq (leaf : (l : ℕ) → Child (b ^ l) → Prop) :
    recursivelyGood depth (routePatternLeaf (routeLeafPattern leaf depth)) = recursivelyGood depth leaf := by
  funext l v
  apply propext
  by_cases hl : l ≤ depth
  · have h' : ∀ u : Child (b ^ (l + (depth - l))),
        routePatternLeaf (routeLeafPattern leaf depth) (l + (depth - l)) u ↔ leaf (l + (depth - l)) u := by
      rw [Nat.add_sub_of_le hl]
      intro u
      rw [routePatternLeaf_at_depth, mem_routeLeafPattern]
    exact (imp_congr_right fun _ ↦ (recursiveBad_congr_at_leaf _ _ _ _ h' v).not)
  · simp [recursivelyGood, hl]

variable (hb : 4 ≤ b) (x y : ℕ → Child b)

/-- Rejected environments contribute zero. On an accepted pattern this is
the radius-`r` moment under the actual sampled pair law at the finest level. -/
def routePatternMoment (P : Finset (Child (b ^ depth))) (r : ℕ) (z : ℝ) : ℝ := by
  classical
  let Good := recursivelyGood depth (routePatternLeaf P)
  exact if hA : Accepted depth Good (routeObstacle Good) x y then
    ∑ q, acceptedRoutePairMass hb hA
      (fun j _ ↦ routeObstacle_safe_child (recursivelyGood_near (routePatternLeaf P)) j) depth q *
        Real.exp (z * routePairEncounters r q)
  else 0

theorem routePatternMoment_zero_of_rejected (P : Finset (Child (b ^ depth))) (r : ℕ) (z : ℝ)
    (h : ¬ Accepted depth (recursivelyGood depth (routePatternLeaf P))
      (routeObstacle (recursivelyGood depth (routePatternLeaf P))) x y) :
    routePatternMoment hb x y P r z = 0 := by
  exact dite_eq_right h

theorem routePatternMoment_nonneg (P : Finset (Child (b ^ depth))) (r : ℕ) (z : ℝ) :
    0 ≤ routePatternMoment hb x y P r z := by
  dsimp only [routePatternMoment]
  split
  · exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (acceptedRoutePairMass_nonneg _ _ _ _ _) (Real.exp_pos _).le
  · exact le_rfl

/-- The uniform exponential moment of a pair of routes holds at every
fixed environment, including the rejection indicator. -/
theorem routePatternMoment_exp30_le (P : Finset (Child (b ^ depth))) (hDepth : 0 < depth) (hb30 : 30 < b)
    (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (hSmall : κ * (379 * (b : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (b : ℝ)))⁻¹) :
    routePatternMoment hb x y P 30 κ ≤ Real.exp
      ((54 * (10233 * (b : ℝ)) / (1 - Real.exp 1 * (12279600 / (b : ℝ))) + 1) *
        (κ * (379 * (b : ℝ) * 61 ^ 3))) := by
  dsimp only [routePatternMoment]
  split
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hDepth.ne'
    exact acceptedRoutePairMass_exp30_le hb _ _ (Nat.lt_succ_self j) hb30 hContract hκ hSmall
  · exact (Real.exp_pos _).le

/-- The measured route moment is a function of the finite bad-site pattern. -/
theorem measurable_routeEnvironmentMoment {Ω : Type*} [MeasurableSpace Ω]
    (leaf : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hLeaf : ∀ v : Child (b ^ depth), MeasurableSet {ω | leaf ω depth v}) (r : ℕ) (z : ℝ) :
    Measurable (fun ω ↦ routePatternMoment hb x y (routeLeafPattern (leaf ω) depth) r z) := by
  classical
  let _ : MeasurableSpace (Finset (Child (b ^ depth))) := ⊤
  have : MeasurableSingletonClass (Finset (Child (b ^ depth))) := ⟨fun _ ↦ trivial⟩
  let F (ω : Ω) := routeLeafPattern (leaf ω) depth
  have hF : Measurable F := by
    apply measurable_to_countable'
    intro P
    have hEq : F ⁻¹' {P} = ⋂ v : Child (b ^ depth), {ω | leaf ω depth v ↔ v ∈ P} := by
      ext ω
      simp only [F, mem_preimage, mem_singleton_iff, Finset.ext_iff, mem_iInter, mem_ofPred_eq,
        mem_routeLeafPattern]
    rw [hEq]
    exact MeasurableSet.iInter fun v ↦ by
      by_cases hv : v ∈ P
      · simpa only [hv, iff_true] using hLeaf v
      · have hCompl : MeasurableSet {ω | ¬ leaf ω depth v} := (hLeaf v).compl
        simpa only [hv, iff_false] using hCompl
  exact (Measurable.of_discrete (f := fun P ↦ routePatternMoment hb x y P r z)).comp hF

include hb in
/-- The accepted part of the environment has mass at least one minus the
explicit recursive bad-block error. -/
theorem routeEnvironmentAcceptance_mass_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H J : ℕ)
    (leaf : Ω → (l : ℕ) → Child (b ^ l) → Prop)
    (hLeaf : ∀ l (v : Child (b ^ l)), MeasurableSet {ω | leaf ω l v}) {p : ℝ≥0∞}
    (hp : p < 1) (hq : (b : ℝ≥0∞) ^ 6 * p ^ (1 / (61 ^ 3 : ℝ)) < 1)
    (hBelow : ∀ j < J, ∀ l, l + j = H + J → ∀ v : Child (b ^ l),
      μ {ω | recursiveBad (leaf ω) j l v} ≤ p ^ (2 ^ j : ℕ))
    (hCoarse : ∀ T : Finset (Child (b ^ H)),
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ PeriodicNear 30 u v) →
      μ {ω | ∀ u ∈ T, recursiveBad (leaf ω) J H u} ≤ p ^ (2 ^ J * T.card)) :
    1 - rejectionBound b p.toReal ≤
      μ.real {ω | Accepted (H + J) (recursivelyGood (H + J) (leaf ω))
        (routeObstacle (recursivelyGood (H + J) (leaf ω))) x y} := by
  let A := {ω | Accepted (H + J) (recursivelyGood (H + J) (leaf ω))
    (routeObstacle (recursivelyGood (H + J) (leaf ω))) x y}
  have hA : MeasurableSet A := measurableSet_routeObstacle_accepted leaf hLeaf (H + J) x y
  have hRej := measure_routeObstacle_rejected_le (Nat.zero_lt_of_lt hb) μ H J leaf x y hp hq hBelow hCoarse
  change μ.real Aᶜ ≤ _ at hRej
  rw [measureReal_compl hA, probReal_univ] at hRej
  exact sub_le_comm.mp hRej

/-- The radius-30 moment can be averaged over the physical environment
with any measurable weight between zero and one, including `M_*`. -/
theorem integral_routeEnvironmentWeightedMoment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (leaf : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hLeaf : ∀ v : Child (b ^ depth), MeasurableSet {ω | leaf ω depth v})
    (w : Ω → ℝ) (hwM : AEStronglyMeasurable w μ) (hw : ∀ᵐ ω ∂μ, w ω ∈ Icc 0 1)
    (hDepth : 0 < depth) (hb30 : 30 < b) (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (hSmall : κ * (379 * (b : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (b : ℝ)))⁻¹) :
    let F (ω : Ω) := w ω * routePatternMoment hb x y (routeLeafPattern (leaf ω) depth) 30 κ
    let C := Real.exp ((54 * (10233 * (b : ℝ)) / (1 - Real.exp 1 * (12279600 / (b : ℝ))) + 1) *
      (κ * (379 * (b : ℝ) * 61 ^ 3)))
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ C := by
  intro F C
  have hBounds : ∀ᵐ ω ∂μ, F ω ∈ Icc 0 C := by
    filter_upwards [hw] with ω hω
    let P := routeLeafPattern (leaf ω) depth
    have hPos := routePatternMoment_nonneg hb x y P 30 κ
    exact ⟨mul_nonneg hω.1 hPos, (mul_le_of_le_one_left hPos hω.2).trans
      (routePatternMoment_exp30_le hb x y P hDepth hb30 hContract hκ hSmall)⟩
  have hF : Integrable F μ := by
    refine (integrable_const C).mono' (hwM.mul
      (measurable_routeEnvironmentMoment hb x y leaf hLeaf 30 κ).aestronglyMeasurable) ?_
    filter_upwards [hBounds] with ω hω
    exact (Real.norm_of_nonneg hω.1).trans_le hω.2
  exact ⟨hF, (integral_mono_ae hF (integrable_const C) (hBounds.mono fun _ h ↦ h.2)).trans_eq (by simp)⟩

/-- The normalized restriction of the environment to the actual acceptance
event has a uniform radius-30 encounter moment. -/
theorem routeEnvironmentConditionalMoment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (leaf : Ω → (j : ℕ) → Child (b ^ j) → Prop)
    (hLeaf : ∀ l (v : Child (b ^ l)), MeasurableSet {ω | leaf ω l v})
    (hDepth : 0 < depth) (hb30 : 30 < b) (hContract : Real.exp 1 * (12279600 / (b : ℝ)) < 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (hSmall : κ * (379 * (b : ℝ) * 61 ^ 3) ≤ (319 * (10233 * (b : ℝ)))⁻¹) :
    let A := {ω | Accepted depth (recursivelyGood depth (leaf ω))
      (routeObstacle (recursivelyGood depth (leaf ω))) x y}
    let F (ω : Ω) := routePatternMoment hb x y (routeLeafPattern (leaf ω) depth) 30 κ
    0 < μ.real A → (∫ ω in A, F ω ∂μ) / μ.real A ≤ Real.exp
      ((54 * (10233 * (b : ℝ)) / (1 - Real.exp 1 * (12279600 / (b : ℝ))) + 1) *
        (κ * (379 * (b : ℝ) * 61 ^ 3))) := by
  intro A F hPos
  have hF : Integrable F μ := by
    have h := (integral_routeEnvironmentWeightedMoment_le hb x y μ leaf (hLeaf depth) (fun _ ↦ 1)
      aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      hDepth hb30 hContract hκ hSmall).1
    simpa only [one_mul] using h
  apply (div_le_iff₀ hPos).2
  have hBound := setIntegral_mono (s := A) hF.integrableOn (integrable_const _).integrableOn
    (fun ω ↦ routePatternMoment_exp30_le hb x y (routeLeafPattern (leaf ω) depth)
      hDepth hb30 hContract hκ hSmall)
  simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hBound

end
end BoseEinstein.GoodSiteRouting
