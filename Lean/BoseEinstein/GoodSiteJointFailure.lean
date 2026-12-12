import BoseEinstein.DeletionTransportGoodSiteCombinedFailure
import BoseEinstein.DeletionTransportAugmentedPassingLoss

/-! # Joint good-site failure from neighborhood tests and arm selection -/

namespace BoseEinstein

open Filter GoodSiteRouting GoodSiteWitness MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- An arm encoding with `d` sides gives at most `d` arm candidates per mark. -/
theorem card_deletionCandidateArms_le {I V : Type*} [DecidableEq I] [Fintype V]
    {d : ℕ} (pair : V → I) (encode : V ↪ I × Fin d)
    (hEncode : ∀ v, (encode v).1 = pair v) (C : Finset I) :
    (deletionCandidateArms pair C).card ≤ C.card * d := by
  classical
  have hSub : (deletionCandidateArms pair C).map encode ⊆ C ×ˢ (Finset.univ : Finset (Fin d)) := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_product.mpr ⟨hEncode v ▸ (Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
  simpa only [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card hSub

/-- The required number of short passing marks suffices for the selection
bound. Restrict to a quota-sized sublist before testing loss. -/
theorem deletionAugmentedPassingLoss_le_of_mark_quota
    {Z I O V E : Type*} [MeasurableSpace Z] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] [DecidableEq E] {A : V → Type*} [∀ v, MeasurableSpace (A v)]
    (L : SideLength) {m : ℕ} (hm : 0 < m)
    (model : Z → OpenArmEndpointModel I (Torus L) V E A)
    (ν : Measure (Z × (I → Torus L)))
    (base : Z × (I → Torus L) → ℝ≥0∞) (hBase : Measurable base)
    (Δ : ℕ) (hEnds : ∀ z e, e ∈ (model z).edges → ((model z).ends e).card = 2)
    (hDegree : ∀ z a, ((model z).edges.filter fun e ↦ a ∈ (model z).ends e).card ≤ Δ)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (Δ + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * Δ) * q ≤ 1 / 3)
    (hSel : ∀ s, Measurable (fun p : Z × (I → Torus L) ↦ (model p.1).selectionWeight q s p.2))
    (hMean : ∀ z u, base (z, u) ≠ 0 → ∀ e ∈ (model z).edges,
      (∫ a, (model z).deficit e (fun j ↦ a j.val) ∂(model z).sample u) ≤ ε)
    (pair : V → I) (hPair : ∀ z, (model z).pair = pair)
    {d : ℕ} (encode : V ↪ I × Fin d) (hEncode : ∀ v, (encode v).1 = pair v)
    (pairing : Z → I ≃ O) (incoming : Z → I → Torus L) (outgoing : Z → O → Torus L)
    (hIn : ∀ i, Measurable (fun z ↦ incoming z i))
    (hOut : ∀ i, Measurable (fun z ↦ outgoing z (pairing z i)))
    (S : Finset (Child m)) (passes : (Z × (I → Torus L)) → S → Prop)
    (hPass : ∀ j : S, MeasurableSet {p | passes p j})
    (C : (Z × (I → Torus L)) → S → Finset I) (quota : ℝ)
    (hCandidates : ∀ p, base p ≠ 0 → ∀ j : S, passes p j →
      quota ≤ ((C p j).card : ℝ) ∧
      ∀ i ∈ C p j, p.2 i ∈ torusTrimmedMeshCell L j.val (1 / 4) ∧
        torusDistance L (p.2 i) (incoming p.1 i) ≤ torusMeshWidth L m / 8 ∧
        torusDistance L (p.2 i) (outgoing p.1 (pairing p.1 i)) ≤ torusMeshWidth L m / 8) :
    let bad (z : Z) (s : V → Bool) (j : S) :=
      ((deletionRetainedSiteLabels L j.val ((model z).freePairs s) (pairing z) (incoming z) (outgoing z)
        (torusMeshWidth L m)).card : ℝ) < quota
    let loss : Set (Z × ((V → Bool) × (I → Torus L))) :=
      {p | ∀ j : S, passes (p.1, p.2.2) j ∧ bad p.1 p.2.1 j}
    (OpenArmEndpointModel.augmentedExteriorMeasure model ν q base) loss ≤
      ENNReal.ofReal ((3 * (⌈quota⌉₊ : ℕ) * d * q) ^ S.card) *
        (ν.withDensity (fun p ↦ base p * ENNReal.ofReal ((model p.1).interactionWeight p.2))) univ := by
  classical
  intro bad loss
  let K := ⌈quota⌉₊
  let short (p : Z × (I → Torus L)) (j : S) : Finset I :=
    if h : K ≤ (C p j).card then (Finset.exists_subset_card_eq h).choose else ∅
  have hShort (p : Z × (I → Torus L)) (j : S) (h : K ≤ (C p j).card) :
      short p j ⊆ C p j ∧ (short p j).card = K := by
    simpa only [short, dite_eq_left h] using (Finset.exists_subset_card_eq h).choose_spec
  have hLoss := deletionAugmentedPassingLoss_le L hm model ν base hBase Δ hEnds hDegree hε hq hq₁
    hScale hqSmall hSel hMean pair hPair pairing incoming outgoing hIn hOut S passes hPass short
    (K * d) quota (fun p hp j hPasses ↦ by
      obtain ⟨hCard, hGeom⟩ := hCandidates p hp j hPasses
      obtain ⟨hSub, hSize⟩ := hShort p j (Nat.ceil_le.mpr hCard)
      refine ⟨by simpa only [hSize] using Nat.le_ceil quota, ?_, fun i hi ↦ hGeom i (hSub hi)⟩
      exact (card_deletionCandidateArms_le pair encode hEncode (short p j)).trans_eq (by rw [hSize]))
  convert hLoss using 4
  push_cast
  ring

namespace GoodSiteWitness

/-- The base in the balanced joint failure bound, including one arm-selection
type alongside the neighborhood failures. -/
def goodSiteJointFailureBase (numberOfTypes : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  2 * numberOfTypes * p ^ (1 / ((4 * numberOfTypes ^ 2 : ℕ) : ℝ))

theorem tendsto_goodSiteJointFailureBase {k : ℕ} (hk : 0 < k) :
    Tendsto (goodSiteJointFailureBase k) (𝓝 0) (𝓝 0) := by
  have hFinite : (2 : ℝ≥0∞) * k ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
  have hPos : 0 < 1 / ((4 * k ^ 2 : ℕ) : ℝ) := by positivity
  have hCont : ContinuousAt (goodSiteJointFailureBase k) 0 :=
    (ENNReal.continuousAt_const_mul (Or.inl hFinite)).comp ENNReal.continuous_rpow_const.continuousAt
  simpa only [ContinuousAt, goodSiteJointFailureBase, ENNReal.zero_rpow_of_pos hPos, mul_zero] using hCont

/-- Absorb a prefactor in a uniform exponential site estimate. Balanced
periodic lists are nonempty, so even the singleton case obeys this bound. -/
theorem mul_ofReal_exp_card_le_pow (C : ℝ≥0∞) (hC : 1 ≤ C) (a : ℝ) {j : ℕ} (hj : 0 < j) :
    C * ENNReal.ofReal (Real.exp ((j : ℝ) * a)) ≤ (C * ENNReal.ofReal (Real.exp a)) ^ j := by
  rw [mul_pow, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg a)]
  exact mul_le_mul' (by simpa only [pow_one] using pow_le_pow_right' hC hj) le_rfl

/-- A path test can certify candidate supply on the selection exterior.
This transfers the passing-site loss estimate to a law retaining the paths. -/
theorem measure_all_passing_bad_le_of_readout
    {Ω Y J : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (σ : Measure Y) {readout : Ω → Y}
    (hReadout : MeasurePreserving readout μ σ) (T : Finset J) (pass : Ω → J → Prop)
    (enough bad : Y → J → Prop)
    (hMeas : ∀ v ∈ T, MeasurableSet {y | enough y v ∧ bad y v})
    (hEnough : ∀ᵐ ω ∂μ, ∀ v ∈ T, pass ω v → enough (readout ω) v) :
    μ {ω | ∀ v ∈ T, pass ω v ∧ bad (readout ω) v} ≤ σ {y | ∀ v ∈ T, enough y v ∧ bad y v} := by
  let loss : Set Y := {y | ∀ v ∈ T, enough y v ∧ bad y v}
  have hLossMeas : MeasurableSet loss := by
    have hEq : loss = ⋂ v : T, {y | enough y v.val ∧ bad y v.val} := by
      ext y
      simp only [loss, mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [hEq]
    exact MeasurableSet.iInter fun v ↦ hMeas v.val v.property
  calc
    _ ≤ μ (readout ⁻¹' loss) := measure_mono_ae (hEnough.mono fun ω hω hPass v hv ↦
      ⟨hω v hv (hPass v hv).1, (hPass v hv).2⟩)
    _ = _ := hReadout.measure_preimage hLossMeas.nullMeasurableSet

/-- Pull back the neighborhood-test estimates from their original law and
combine them with passing-site selection loss on the augmented law. -/
theorem measure_all_bad_le_of_test_family_and_selection
    {Ω X B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure X) {forget : Ω → X}
    (hForget : MeasurePreserving forget μ ρ) {n L : ℕ} {R ν : ℝ} (S : Finset Position)
    (hS : BalancedPeriodicSites n L R ν S) (testFailure : B → X → Position → Prop)
    (hMeas : ∀ b v, MeasurableSet {x | testFailure b x v}) (bad : Ω → Position → Prop)
    {p : ℝ≥0∞} (hp : p ≤ 1)
    (hTest : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T → ∀ b,
      ρ {x | ∀ v ∈ T, testFailure b x v} ≤ p ^ T.card)
    (hLoss : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T →
      μ {ω | ∀ v ∈ T, (∀ b, ¬ testFailure b (forget ω) v) ∧ bad ω v} ≤ p ^ T.card) :
    μ {ω | ∀ v ∈ S, bad ω v} ≤ goodSiteJointFailureBase (Fintype.card B + 1) p ^ S.card := by
  classical
  let failure (b : Option B) (v : Position) : Set Ω := match b with
    | some b => {ω | testFailure b (forget ω) v}
    | none => {ω | (∀ b, ¬ testFailure b (forget ω) v) ∧ bad ω v}
  let k := Fintype.card (Option B)
  let d := 4 * k ^ 2
  let r := p ^ (1 / (d : ℝ))
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨none⟩
  have hd : 0 < (d : ℝ) := by positivity
  have hr : r ≤ 1 := (ENNReal.rpow_le_rpow hp (by positivity)).trans_eq (ENNReal.one_rpow _)
  have hPow (j : ℕ) : r ^ (d * j) = p ^ j := by
    rw [pow_mul, show r ^ d = p from by
      dsimp only [r]
      rw [← ENNReal.rpow_mul_natCast, one_div, inv_mul_cancel₀ hd.ne', ENNReal.rpow_one]]
  have hCover : {ω | ∀ v ∈ S, bad ω v} ⊆ {ω | ∀ v ∈ S, ∃ b, ω ∈ failure b v} := by
    intro ω hω v hv
    by_cases h : ∀ b, ¬ testFailure b (forget ω) v
    · exact ⟨none, h, hω v hv⟩
    · push Not at h
      obtain ⟨b, hb⟩ := h
      exact ⟨some b, hb⟩
  have hTypes (T : Finset Position) (hTS : T ⊆ S) (hBal : OpenArmBalanced T (blockAt L)) (b : Option B) :
      μ {ω | ∀ v ∈ T, ω ∈ failure b v} ≤ r ^ (d * T.card) := by
    rw [hPow]
    by_cases hT : T.Nonempty
    · have hTP := hS.mono_balanced hTS hT hBal
      cases b with
      | none => exact hLoss T hTP
      | some b =>
        have hEvent : MeasurableSet {x | ∀ v ∈ T, testFailure b x v} := by
          simp only [Set.ofPred_forall]
          exact MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦ hMeas b v
        change μ (forget ⁻¹' {x | ∀ v ∈ T, testFailure b x v}) ≤ p ^ T.card
        rw [hForget.measure_preimage hEvent.nullMeasurableSet]
        exact hTest T hTP b
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp
  have hCard : (k : ℝ≥0∞) ≤ (k : ℝ≥0∞) ^ S.card := by
    simpa only [pow_one] using pow_le_pow_right' (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk.ne'))
      (Finset.one_le_card.mpr hS.1)
  calc
    _ ≤ μ {ω | ∀ v ∈ S, ∃ b, ω ∈ failure b v} := measure_mono hCover
    _ ≤ (k : ℝ≥0∞) * (2 * r) ^ S.card :=
      measure_openArm_allBad_le μ S (blockAt L) hS.2.2.1 failure hk hr hTypes
    _ ≤ (k : ℝ≥0∞) ^ S.card * (2 * r) ^ S.card := mul_le_mul' hCard le_rfl
    _ = _ := by
      rw [← mul_pow, goodSiteJointFailureBase, ← Fintype.card_option]
      change ((k : ℝ≥0∞) * (2 * r)) ^ S.card = (2 * k * r) ^ S.card
      rw [← mul_assoc, mul_comm (k : ℝ≥0∞) 2]

/-- Passing requires the visitor cap, regular pieces, separation at each
cut phase, and the short-mark supply. -/
def goodSiteNeighborhoodPass {X Φ : Type*} (visitor irregular : X → Position → Prop)
    (close : Φ → X → Position → Prop) (shortage : X → Position → Prop) (x : X) (v : Position) : Prop :=
  ¬ visitor x v ∧ ¬ irregular x v ∧ (∀ phase, ¬ close phase x v) ∧ ¬ shortage x v

/-- Combine the four physical neighborhood requirements and the positive
selection loss in one thinning step. The cut phases are separate failure
types. Two phases give loss exponent 144, and three give exponent 196. -/
theorem measure_all_bad_le_of_four_tests_and_selection
    {Ω X Φ : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype Φ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure X) {forget : Ω → X}
    (hForget : MeasurePreserving forget μ ρ) {n L : ℕ} {R ν : ℝ} (S : Finset Position)
    (hS : BalancedPeriodicSites n L R ν S) (visitor irregular : X → Position → Prop)
    (close : Φ → X → Position → Prop) (shortage : X → Position → Prop) (bad : Ω → Position → Prop)
    (hVisitorMeas : ∀ v, MeasurableSet {x | visitor x v})
    (hIrregularMeas : ∀ v, MeasurableSet {x | irregular x v})
    (hCloseMeas : ∀ phase v, MeasurableSet {x | close phase x v})
    (hShortageMeas : ∀ v, MeasurableSet {x | shortage x v})
    {pTest pSelection : ℝ≥0∞} (hTestBase : pTest ≤ 1) (hSelectionBase : pSelection ≤ 1)
    (hVisitor : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T →
      ρ {x | ∀ v ∈ T, visitor x v} ≤ pTest ^ T.card)
    (hIrregular : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T →
      ρ {x | ∀ v ∈ T, irregular x v} ≤ pTest ^ T.card)
    (hClose : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T → ∀ phase,
      ρ {x | ∀ v ∈ T, close phase x v} ≤ pTest ^ T.card)
    (hShortage : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T →
      ρ {x | ∀ v ∈ T, shortage x v} ≤ pTest ^ T.card)
    (hSelection : ∀ T : Finset Position, BalancedPeriodicSites n L R ν T →
      μ {ω | ∀ v ∈ T, goodSiteNeighborhoodPass visitor irregular close shortage (forget ω) v ∧ bad ω v} ≤
        pSelection ^ T.card) :
    μ {ω | ∀ v ∈ S, bad ω v} ≤ goodSiteJointFailureBase (4 + Fintype.card Φ)
      (max pTest pSelection) ^ S.card := by
  let failures : Fin 3 ⊕ Φ → X → Position → Prop := Sum.elim ![visitor, irregular, shortage] close
  have hMeas (b : Fin 3 ⊕ Φ) (v : Position) : MeasurableSet {x | failures b x v} := by
    rcases b with i | phase
    · fin_cases i
      · exact hVisitorMeas v
      · exact hIrregularMeas v
      · exact hShortageMeas v
    · exact hCloseMeas phase v
  have hTest (T : Finset Position) (hT : BalancedPeriodicSites n L R ν T) (b : Fin 3 ⊕ Φ) :
      ρ {x | ∀ v ∈ T, failures b x v} ≤ (max pTest pSelection) ^ T.card := by
    refine le_trans ?_ (pow_le_pow_left' (le_max_left _ _) _)
    rcases b with i | phase
    · fin_cases i
      · exact hVisitor T hT
      · exact hIrregular T hT
      · exact hShortage T hT
    · exact hClose T hT phase
  have hLoss (T : Finset Position) (hT : BalancedPeriodicSites n L R ν T) :
      μ {ω | ∀ v ∈ T, (∀ b, ¬ failures b (forget ω) v) ∧ bad ω v} ≤ (max pTest pSelection) ^ T.card :=
    (measure_mono (fun _ hω v hv ↦ by
      obtain ⟨hPass, hBad⟩ := hω v hv
      exact ⟨⟨hPass (.inl 0), hPass (.inl 1), fun phase ↦ hPass (.inr phase), hPass (.inl 2)⟩, hBad⟩)).trans
        ((hSelection T hT).trans (pow_le_pow_left' (le_max_right _ _) _))
  simpa only [Fintype.card_sum, Fintype.card_fin, add_right_comm 3 _ 1] using
    measure_all_bad_le_of_test_family_and_selection μ ρ hForget S hS failures hMeas bad
      (max_le hTestBase hSelectionBase) hTest hLoss

end GoodSiteWitness
end
end BoseEinstein
