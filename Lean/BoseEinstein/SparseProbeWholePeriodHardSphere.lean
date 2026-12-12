import BoseEinstein.SparseProbeWholePeriodGain
import BoseEinstein.VacancyConfinedGroups

/-! A warm root move leaves every exterior pair test and exterior field factor fixed. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private staysAllowed_pair from BoseEinstein.VacancyConfinedGroups

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Exterior pieces in the rebuilt chronological array are exactly the old paths. -/
theorem sparseWholePeriod_reconstruct_exterior (p : s.PriorSample) (q : s.Exterior) :
    (s.reconstruct p).2 q.val = p.2.1 q := by
  have h := congrArg (fun x : s.PieceArray × s.ExteriorArray ↦ x.2 q)
    (s.pathRecords.apply_symm_apply ((fun a ↦ (s.cutArm (p.2.2 a)).2), p.2.1))
  change (splitPi s.edgeIndex (s.reconstruct p).2).2 q = p.2.1 q at h
  simpa only [splitPi_snd_apply, s.edgeIndex_exterior] using h

/-- Each nonexterior slot is read from the appropriate section of its new arm. -/
theorem sparseWholePeriod_reconstruct_arm (p : s.PriorSample) (a : s.Arm) (i : Fin (s.lengths.length + 1)) :
    (s.reconstruct p).2 (s.edgeIndex (.inl (a, i))) = (s.cutArm (p.2.2 a)).2 i := by
  have h := congrArg (fun x : s.PieceArray × s.ExteriorArray ↦ x.1 a i)
    (s.pathRecords.apply_symm_apply ((fun j ↦ (s.cutArm (p.2.2 j)).2), p.2.1))
  change (splitPi s.edgeIndex (s.reconstruct p).2).1 (a, i) = (s.cutArm (p.2.2 a)).2 i at h
  simpa only [splitPi_fst_apply] using h

/-- The exterior hard-sphere constraint compares only unchanged paths
sharing one physical half-period. -/
def sparseWholePeriodExteriorClear (a : ℝ) : Set s.ExteriorArray :=
  {ξ | ∀ (q r : s.Exterior), q.val.1 = r.val.1 → q ≠ r →
    ∀ u : Time, a < torusDistance b.side (ξ q u 0) (ξ r u 0)}

/-- The remaining hard-sphere tests are exactly the same-phase pairs
involving at least one of the replaced elementary pieces. -/
def sparseWholePeriodLiveClear (a : ℝ) : Set (WholePeriodPathArray b) :=
  {ω | ∀ (q r : Bool × Fin b.particles), q.1 = r.1 → q ≠ r →
    (q ∉ s.Exterior ∨ r ∉ s.Exterior) →
    ∀ u : Time, a < torusDistance b.side (ω q u 0) (ω r u 0)}

private theorem mem_staysAllowed_wholePeriodSlot_iff (a : ℝ) (ω : WholePeriodPathArray b) (d : Bool) :
    (openArmSingletonPathEquiv b).symm (fun i ↦ ω (d, i)) ∈ staysAllowed b.particles b.side a ↔
      ∀ (i j : Fin b.particles), i ≠ j → ∀ u : Time,
        a < torusDistance b.side (ω (d, i) u 0) (ω (d, j) u 0) := by
  constructor
  · intro h i j hij u
    exact staysAllowed_pair h u hij
  · intro h _ hz i j hij
    obtain ⟨u, rfl⟩ := hz
    exact h i j hij.ne u

private theorem and_staysAllowed_reconstruct_iff (a : ℝ) (p : s.PriorSample) :
    (∀ d : Bool, (openArmSingletonPathEquiv b).symm (fun i ↦ (s.reconstruct p).2 (d, i)) ∈
      staysAllowed b.particles b.side a) ↔
      p.2.1 ∈ s.sparseWholePeriodExteriorClear a ∧ (s.reconstruct p).2 ∈ s.sparseWholePeriodLiveClear a := by
  let ω := (s.reconstruct p).2
  simp_rw [mem_staysAllowed_wholePeriodSlot_iff]
  constructor
  · intro h
    constructor
    · rintro ⟨⟨d, i⟩, hi⟩ ⟨⟨e, j⟩, hj⟩ hc hne u
      have hde : d = e := hc
      subst e
      have hij : i ≠ j := fun hEq ↦ hne (Subtype.ext (Prod.ext rfl hEq))
      rw [← s.sparseWholePeriod_reconstruct_exterior p ⟨(d, i), hi⟩,
        ← s.sparseWholePeriod_reconstruct_exterior p ⟨(d, j), hj⟩]
      exact h d i j hij u
    · rintro ⟨d, i⟩ ⟨e, j⟩ hc hne _ u
      have hde : d = e := hc
      subst e
      exact h d i j (fun hEq ↦ hne (Prod.ext rfl hEq)) u
  · rintro ⟨hExt, hLive⟩ d i j hij u
    have hne : (d, i) ≠ (d, j) := fun he ↦ hij (congrArg Prod.snd he)
    by_cases hi : (d, i) ∈ s.Exterior
    · by_cases hj : (d, j) ∈ s.Exterior
      · have h := hExt ⟨(d, i), hi⟩ ⟨(d, j), hj⟩ rfl (fun he ↦ hne (congrArg Subtype.val he)) u
        simpa only [← s.sparseWholePeriod_reconstruct_exterior p ⟨(d, i), hi⟩,
          ← s.sparseWholePeriod_reconstruct_exterior p ⟨(d, j), hj⟩] using h
      · exact hLive (d, i) (d, j) rfl hne (.inr hj) u
    · exact hLive (d, i) (d, j) rfl hne (.inl hi) u

/-- The physical hard-sphere weight separates into an unchanged exterior
constraint and a binary constraint for the proposed arms. -/
theorem sparseWholePeriod_hardSphere_eq_exterior_mul_live
    (a : {r : ℝ // 0 < r}) (p : s.PriorSample) :
    wholePeriodChronologicalInteraction b (.hardSphere a) s.halfTime.val (s.reconstruct p).2 =
      (s.sparseWholePeriodExteriorClear a.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2.1 *
        (s.sparseWholePeriodLiveClear a.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) (s.reconstruct p).2 := by
  classical
  let ω (d : Bool) := (openArmSingletonPathEquiv b).symm (fun i ↦ (s.reconstruct p).2 (d, i))
  let H := staysAllowed b.particles b.side a.val
  let E := s.sparseWholePeriodExteriorClear a.val
  let A := s.sparseWholePeriodLiveClear a.val
  have hEq : ω true ∈ H ∧ ω false ∈ H ↔ p.2.1 ∈ E ∧ (s.reconstruct p).2 ∈ A := by
    have hAll := s.and_staysAllowed_reconstruct_iff a.val p
    change (∀ d : Bool, ω d ∈ H) ↔ p.2.1 ∈ E ∧ (s.reconstruct p).2 ∈ A at hAll
    rw [Bool.forall_bool] at hAll
    exact and_comm.trans hAll
  change H.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω true) * H.indicator (fun _ ↦ 1) (ω false) = _
  by_cases h : ω true ∈ H ∧ ω false ∈ H
  · have h' := hEq.mp h
    simp only [E, A] at h'
    simp only [indicator_of_mem h.1, indicator_of_mem h.2, indicator_of_mem h'.1, indicator_of_mem h'.2]
  · have h' := mt hEq.mpr h
    by_cases hT : ω true ∈ H
    · rw [indicator_of_notMem (fun hF ↦ h ⟨hT, hF⟩), mul_zero]
      by_cases hE : p.2.1 ∈ E
      · exact (mul_eq_zero_of_right _ (indicator_of_notMem (fun hA ↦ h' ⟨hE, hA⟩) _)).symm
      · exact (mul_eq_zero_of_left (indicator_of_notMem hE _) _).symm
    · rw [indicator_of_notMem hT, zero_mul]
      by_cases hE : p.2.1 ∈ E
      · exact (mul_eq_zero_of_right _ (indicator_of_notMem (fun hA ↦ h' ⟨hE, hA⟩) _)).symm
      · exact (mul_eq_zero_of_left (indicator_of_notMem hE _) _).symm

/-- The exterior one-body source is completely determined by the unchanged paths. -/
def sparseWholePeriodExteriorField [Fintype s.Exterior] (w : Torus b.side → ℝ) (ξ : s.ExteriorArray) : ℝ≥0∞ :=
  ∏ q : s.Exterior, wholePeriodFieldWeight ⟨1, b.side⟩ s.halfTime.val w (ξ q)

/-- The one-body source on the newly pinned physical pieces. -/
def sparseWholePeriodLiveField (w : Torus b.side → ℝ) (ω : s.ArmArray) : ℝ≥0∞ :=
  ∏ a : s.Arm, ∏ i : Fin (s.lengths.length + 1),
    wholePeriodFieldWeight ⟨1, b.side⟩ s.halfTime.val w ((s.cutArm (ω a)).2 i)

theorem sparseWholePeriodFieldWeight_reconstruct_eq [Fintype s.Exterior]
    (w : Torus b.side → ℝ) (p : s.PriorSample) :
    sparseWholePeriodFieldWeight b s.halfTime.val w (s.reconstruct p).2 =
      s.sparseWholePeriodExteriorField w p.2.1 * s.sparseWholePeriodLiveField w p.2.2 := by
  unfold sparseWholePeriodFieldWeight sparseWholePeriodExteriorField sparseWholePeriodLiveField
  rw [← s.edgeIndex.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp_rw [s.sparseWholePeriod_reconstruct_arm p, s.edgeIndex_exterior, s.sparseWholePeriod_reconstruct_exterior p]
  exact mul_comm _ _

theorem sparseWholePeriodLiveField_le_one {w : Torus b.side → ℝ} (hw : ∀ x, 0 ≤ w x) (ω : s.ArmArray) :
    s.sparseWholePeriodLiveField w ω ≤ 1 := by
  refine Finset.prod_le_one fun _ _ ↦ Finset.prod_le_one fun _ _ ↦ ?_
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.halfTime.property.le)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw _))

/-- Hard-sphere and field factors belonging to the unchanged exterior. -/
def sparseWholePeriodExteriorWeight [Fintype s.Exterior] (a : ℝ) (w : Torus b.side → ℝ)
    (ξ : s.ExteriorArray) : ℝ≥0∞ :=
  (s.sparseWholePeriodExteriorClear a).indicator (fun _ ↦ 1) ξ * s.sparseWholePeriodExteriorField w ξ

theorem sparseWholePeriodExteriorWeight_ne_top [Fintype s.Exterior] (a : ℝ) (w : Torus b.side → ℝ)
    (ξ : s.ExteriorArray) : s.sparseWholePeriodExteriorWeight a w ξ ≠ ∞ := by
  refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    (Set.indicator_le_self' (fun _ _ ↦ zero_le) _)) ?_
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- The physical hard-sphere and source weight that can change during a replant. -/
def sparseWholePeriodLiveWeight (a : ℝ) (w : Torus b.side → ℝ) (p : s.PriorSample) : ℝ≥0∞ :=
  (s.sparseWholePeriodLiveClear a).indicator (fun _ ↦ 1) (s.reconstruct p).2 * s.sparseWholePeriodLiveField w p.2.2

theorem sparseWholePeriodLiveWeight_le_one (a : ℝ) {w : Torus b.side → ℝ} (hw : ∀ x, 0 ≤ w x)
    (p : s.PriorSample) : s.sparseWholePeriodLiveWeight a w p ≤ 1 :=
  mul_le_one' (Set.indicator_le_self' (fun _ _ ↦ zero_le) _) (s.sparseWholePeriodLiveField_le_one hw p.2.2)

/-- The replantable part of the conditional integral, including an arbitrary root test. -/
def sparseWholePeriodLiveRootMass (root : s.Active) (a : ℝ) (w : Torus b.side → ℝ)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) : ℝ≥0∞ :=
  ∫⁻ x, s.armHeat (s.sparseRootInsert root z x) *
    ∫⁻ ω, let p := (s.sparseRootInsert root z x, (ξ, ω))
      s.sparseWholePeriodLiveWeight a w p * f (s.reconstruct p)
      ∂s.armPrior (s.sparseRootInsert root z x)

/-- The exact conditional integral is the fixed exterior factor times a
live-root integral with pair contacts and the repulsive source. -/
theorem sparseWholePeriodRootMass_tilted_eq_exterior_mul [Fintype s.Exterior]
    (root : s.Active) (a : {r : ℝ // 0 < r}) (w : Torus b.side → ℝ)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) :
    s.sparseWholePeriodRootMass root (.hardSphere a) (fun p ↦
      sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * f p) z ξ =
      s.sparseWholePeriodExteriorWeight a.val w ξ * s.sparseWholePeriodLiveRootMass root a.val w f z ξ := by
  let E := s.sparseWholePeriodExteriorWeight a.val w ξ
  have hE : E ≠ ∞ := s.sparseWholePeriodExteriorWeight_ne_top a.val w ξ
  unfold sparseWholePeriodRootMass sparseWholePeriodLiveRootMass
  change _ = E * _
  rw [← lintegral_const_mul' _ _ hE]
  apply lintegral_congr
  intro x
  rw [mul_left_comm E, ← lintegral_const_mul' _ _ hE]
  congr 1
  apply lintegral_congr
  intro ω
  let p : s.PriorSample := (s.sparseRootInsert root z x, (ξ, ω))
  change wholePeriodChronologicalInteraction b (.hardSphere a) s.halfTime.val (s.reconstruct p).2 *
      (sparseWholePeriodFieldWeight b s.halfTime.val w (s.reconstruct p).2 * f (s.reconstruct p)) =
    E * (s.sparseWholePeriodLiveWeight a.val w p * f (s.reconstruct p))
  rw [s.sparseWholePeriod_hardSphere_eq_exterior_mul_live a p, s.sparseWholePeriodFieldWeight_reconstruct_eq w p]
  change _ = (s.sparseWholePeriodExteriorWeight a.val w p.2.1) * _
  unfold sparseWholePeriodExteriorWeight sparseWholePeriodLiveWeight
  ac_rfl

/-- The fixed outer pin of one arm in the warm replant. -/
def sparseWholePeriodAnchor (root : s.Active) (z : s.RootRemovedExposed root → Torus b.side) (d : Bool) :
    Torus b.side := (s.freezePins (root, d) (s.sparseRootInsert root z 0)).1 0

theorem freezePins_sparseRootInsert_eq (root : s.Active) (z : s.RootRemovedExposed root → Torus b.side)
    (d : Bool) (x : Torus b.side) :
    s.freezePins (root, d) (s.sparseRootInsert root z x) =
      (fun _ ↦ s.sparseWholePeriodAnchor root z d, fun _ ↦ x) := by
  unfold sparseWholePeriodAnchor sparseRootInsert
  simp [s.freezePins_insertRootExposed]

private def sparseWholePeriodTwoArms [Subsingleton s.Active] (root : s.Active) : Bool ≃ s.Arm where
  toFun d := (root, d)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

theorem sparseWholePeriod_armHeat_eq [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side) :
    s.armHeat (s.sparseRootInsert root z x) =
      freeTorusHeatKernel b.side s.armDuration.val (s.sparseWholePeriodAnchor root z true) x *
        freeTorusHeatKernel b.side s.armDuration.val x (s.sparseWholePeriodAnchor root z false) := by
  unfold armHeat
  rw [← (s.sparseWholePeriodTwoArms root).prod_comp, Fintype.prod_bool]
  have hTrue := s.freezePins_sparseRootInsert_eq root z true x
  have hFalse := s.freezePins_sparseRootInsert_eq root z false x
  change s.armEndpoints (s.sparseRootInsert root z x) (root, true) = _ at hTrue
  change (s.armEndpoints (s.sparseRootInsert root z x) (root, false)).swap = _ at hFalse
  have hOut := congrArg Prod.swap hFalse
  simp only [Prod.swap_swap] at hOut
  change bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)
      (s.armEndpoints (s.sparseRootInsert root z x) (root, true)) *
    bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)
      (s.armEndpoints (s.sparseRootInsert root z x) (root, false)) = _
  rw [hTrue, hOut, bridgeEndpointKernel_const_one_eq_prod, bridgeEndpointKernel_const_one_eq_prod,
    Fin.prod_univ_one, Fin.prod_univ_one]
  rfl

/-- Dropping the old root tests, field and live contacts leaves exactly
the two-arm heat convolution, with both physical outer pins unchanged. -/
theorem sparseWholePeriodLiveRootMass_le_anchorHeat [Subsingleton s.Active] (root : s.Active)
    (a : ℝ) {w : Torus b.side → ℝ} (hw : ∀ x, 0 ≤ w x)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞) (hF : ∀ p, f p ≤ 1)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) :
    s.sparseWholePeriodLiveRootMass root a w f z ξ ≤
      freeTorusHeatKernel b.side (s.armDuration.val + s.armDuration.val)
        (s.sparseWholePeriodAnchor root z true) (s.sparseWholePeriodAnchor root z false) := by
  rw [← lintegral_freeTorusHeatKernel_convolution b.side s.armDuration.property s.armDuration.property]
  unfold sparseWholePeriodLiveRootMass
  apply lintegral_mono
  intro x
  dsimp only
  rw [← s.sparseWholePeriod_armHeat_eq root z x]
  have (i : s.Arm) : IsProbabilityMeasure (freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val
      (s.armEndpoints (s.sparseRootInsert root z x) i)) := isProbabilityMeasure_freePinnedPathLaw _ s.armDuration.property _
  have hProb : IsProbabilityMeasure (s.armPrior (s.sparseRootInsert root z x)) := by
    unfold armPrior
    infer_instance
  refine mul_le_of_le_one_right zero_le ?_
  calc
    _ ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂s.armPrior (s.sparseRootInsert root z x) :=
      lintegral_mono fun ω ↦ mul_le_one' (s.sparseWholePeriodLiveWeight_le_one a hw _)
        (hF (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))))
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

end
end BoseEinstein.OpenArmWholePeriodStitch
