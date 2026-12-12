import BoseEinstein.SparseProbeWholePeriodCoarseGain
import BoseEinstein.SparseProbeWholePeriodFieldLoss

/-! The warm direct proposal loses its mean field action and contact mass. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex sparseRootArmCoordinate from BoseEinstein.SparseProbeWholePeriodDirect
open private norm_staticFieldHalfOccupation_le from BoseEinstein.SparseFieldPressureCanonical
open private staticProbeRootDirectProposal_real_univ from BoseEinstein.SparseProbeSurvivingProposals

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private def sparseSameTimeContact (L : SideLength) (a : ℝ) :
    Set (ConfigurationPath 1 L × ConfigurationPath 1 L) :=
  openArmCanonicalContact L (fun _ ↦ {p | p.1 = p.2}) a

private theorem measurableSet_sparseSameTimeContact (L : SideLength) (a : ℝ) :
    MeasurableSet (sparseSameTimeContact L a) :=
  measurableSet_openArmCanonicalContact L (fun _ ↦ isClosed_eq continuous_fst continuous_snd) a

private theorem not_mem_sparseSameTimeContact (L : SideLength) (a : ℝ)
    (p q : ConfigurationPath 1 L) : (p, q) ∉ sparseSameTimeContact L a ↔
      ∀ u : Time, a < torusDistance L (p u 0) (q u 0) := by
  constructor
  · intro h u
    exact lt_of_not_ge (fun hu ↦ h ⟨0, (u, u), rfl, hu⟩)
  · rintro h ⟨_, ⟨u, v⟩, hUV, hDist⟩
    change u = v at hUV
    subst v
    exact (h u).not_ge hDist

/-- Simultaneous hard-sphere separation of all modified pairs is measurable. -/
theorem measurableSet_sparseWholePeriodLiveClear (a : ℝ) : MeasurableSet (s.sparseWholePeriodLiveClear a) := by
  classical
  let T := Bool × Fin b.particles
  let A (q r : T) : Set (WholePeriodPathArray b) :=
    if q.1 = r.1 ∧ q ≠ r ∧ (q ∉ s.Exterior ∨ r ∉ s.Exterior) then
      (fun p ↦ (p q, p r)) ⁻¹' (sparseSameTimeContact b.side a)ᶜ else univ
  have hA (q r : T) : MeasurableSet (A q r) := by
    unfold A
    split
    · exact ((measurable_pi_apply q).prodMk (measurable_pi_apply r))
        (measurableSet_sparseSameTimeContact b.side a).compl
    · exact MeasurableSet.univ
  have hEq : s.sparseWholePeriodLiveClear a = ⋂ q, ⋂ r, A q r := by
    ext p
    simp only [sparseWholePeriodLiveClear, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h q r
      unfold A
      split
      · rename_i hr
        exact (not_mem_sparseSameTimeContact b.side a (p q) (p r)).mpr (h q r hr.1 hr.2.1 hr.2.2)
      · exact mem_univ _
    · intro h q r h₁ h₂ h₃
      have hp := h q r
      rw [show A q r = (fun p ↦ (p q, p r)) ⁻¹' (sparseSameTimeContact b.side a)ᶜ from
        ite_eq_left ⟨h₁, h₂, h₃⟩] at hp
      exact (not_mem_sparseSameTimeContact b.side a (p q) (p r)).mp hp
  rw [hEq]
  exact MeasurableSet.iInter fun q ↦ MeasurableSet.iInter (hA q)

/-- Rebuild the original path slots using the direct proposal, for a root
position integrated against probe volume and two independent bridge noises. -/
def sparseWholePeriodDirectSample [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    (y₀ y₁ : Torus b.side → Point) (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) : s.PriorSample :=
  (s.sparseRootInsert root z p.1, (ξ, s.sparseWholePeriodDirectArms root z (y₀ p.1) (y₁ p.1) p.2))

theorem measurable_sparseWholePeriodDirectSample [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    {y₀ y₁ : Torus b.side → Point} (hy₀ : Measurable y₀) (hy₁ : Measurable y₁) :
    Measurable (s.sparseWholePeriodDirectSample root z ξ y₀ y₁) := by
  let P := Torus b.side × (Bridge.Noise × Bridge.Noise)
  have hX : Measurable (fun p : P ↦ s.sparseRootInsert root z p.1) :=
    (s.measurable_sparseRootInsert root).comp (measurable_fst.prodMk measurable_const)
  have hA (d : Fin 2) {y : Torus b.side → Point} (hy : Measurable y) {g : P → Bridge.Noise} (hg : Measurable g) :
      Measurable (fun p : P ↦ s.sparseWholePeriodDirectArm root z d (y p.1) (g p)) :=
    (s.measurable_chronologicalFreezeArm _).comp (measurable_const.prodMk
      (measurable_const.prodMk ((hy.comp measurable_fst).prodMk hg)))
  have hPair := (hA 0 hy₀ measurable_snd.fst).prodMk (hA 1 hy₁ measurable_snd.snd)
  exact hX.prodMk (measurable_const.prodMk ((sparseRootArmCoordinate s root).symm.measurable.comp hPair))

private theorem measurable_sparseWholePeriodLiveAction {w : Torus b.side → ℝ} (hw : Measurable w) :
    Measurable (s.sparseWholePeriodLiveAction w) :=
  Finset.measurable_sum _ fun a _ ↦ ((measurable_staticFieldHalfOccupation ⟨1, b.side⟩ hw).comp
    (measurable_pi_apply a)).const_mul _

private theorem sparseWholePeriodLiveAction_nonneg {w : Torus b.side → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ω : s.ArmArray) : 0 ≤ s.sparseWholePeriodLiveAction w ω :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg s.armDuration.property.le
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw _)

private theorem norm_sparseWholePeriodLiveAction_le {w : Torus b.side → ℝ} {M : ℝ} (hM : ∀ x, |w x| ≤ M)
    (ω : s.ArmArray) : ‖s.sparseWholePeriodLiveAction w ω‖ ≤ (Fintype.card s.Arm : ℝ) * (s.armDuration.val * M) := by
  unfold sparseWholePeriodLiveAction
  refine (norm_sum_le _ _).trans ?_
  have h₁ (a : s.Arm) : ‖s.armDuration.val * staticFieldHalfOccupation ⟨1, b.side⟩ w (ω a)‖ ≤
      s.armDuration.val * M := by
    rw [norm_mul, Real.norm_of_nonneg s.armDuration.property.le]
    apply mul_le_mul_of_nonneg_left _ s.armDuration.property.le
    simpa only [Nat.cast_one, one_mul] using norm_staticFieldHalfOccupation_le ⟨1, b.side⟩ hM (ω a)
  exact (Finset.sum_le_sum fun a _ ↦ h₁ a).trans_eq (by simp)

set_option maxHeartbeats 1800000 in
/-- The true accepted warm mass loses at most the rejected simultaneous
contact mass and the mean source action under the same proposal measure. -/
theorem ofReal_sparseWholePeriodDirectSurvivalLoss_le [Subsingleton s.Active] (root : s.Active)
    (a : ℝ) {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {M : ℝ} (hM : ∀ x, |w x| ≤ M) (z : s.RootRemovedExposed root → Torus b.side)
    (ξ : s.ExteriorArray) (D : Set (Torus b.side))
    {y₀ y₁ : Torus b.side → Point} (hy₀ : Measurable y₀) (hy₁ : Measurable y₁) :
    let μ := staticProbeRootDirectProposal b D
    let P := s.sparseWholePeriodDirectSample root z ξ y₀ y₁
    let clear := (fun p ↦ (s.reconstruct (P p)).2) ⁻¹' s.sparseWholePeriodLiveClear a
    let action := fun p ↦ s.sparseWholePeriodLiveAction w (P p).2.2
    ENNReal.ofReal (max 0 (μ.real clear - ∫ p, action p ∂μ)) ≤
      ∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodLiveWeight a w (P (x, β)) ∂Bridge.law.prod Bridge.law := by
  intro μ P clear action
  have : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  have hP : Measurable P := s.measurable_sparseWholePeriodDirectSample root z ξ hy₀ hy₁
  have hClear : MeasurableSet clear := (s.measurable_reconstruct.snd.comp hP)
    (s.measurableSet_sparseWholePeriodLiveClear a)
  have hAction := (s.measurable_sparseWholePeriodLiveAction hw).comp hP.snd.snd
  have hNonneg (p) : 0 ≤ action p := s.sparseWholePeriodLiveAction_nonneg hw₀ (P p).2.2
  have hInt : Integrable action μ := Integrable.of_bound hAction.aestronglyMeasurable _
    (ae_of_all _ fun p ↦ s.norm_sparseWholePeriodLiveAction_le hM (P p).2.2)
  let g := clear.indicator (fun p ↦ Real.exp (-action p))
  have hg : Measurable g := hAction.neg.exp.indicator hClear
  have hPos (p) : 0 ≤ g p := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
  have hBound (p) : ‖g p‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hPos p)]
    exact (indicator_le_self' (fun _ _ ↦ Real.exp_nonneg _) p).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNonneg p)))
  have hgInt : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hBound)
  refine (ENNReal.ofReal_le_ofReal (bridgeSurvivalWeight_ge μ hClear action hInt hNonneg hgInt)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hgInt (ae_of_all _ hPos)]
  change (∫⁻ p, ENNReal.ofReal (g p) ∂((volume : Measure (Torus b.side)).restrict D).prod
    (Bridge.law.prod Bridge.law)) = _
  rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro β
  rw [sparseWholePeriodLiveWeight, s.sparseWholePeriodLiveField_eq_exp_action hw hM]
  by_cases hp : (x, β) ∈ clear
  · rw [show g (x, β) = Real.exp (-action (x, β)) from indicator_of_mem hp _,
      indicator_of_mem (show (s.reconstruct (P (x, β))).2 ∈ s.sparseWholePeriodLiveClear a from hp), one_mul]
  · rw [show g (x, β) = 0 from indicator_of_notMem hp _, ENNReal.ofReal_zero,
      indicator_of_notMem (show (s.reconstruct (P (x, β))).2 ∉ s.sparseWholePeriodLiveClear a from hp), zero_mul]

set_option maxHeartbeats 1800000 in
/-- The physical proposal retains full probe volume up to a uniform
sparse-field fraction and the actual hard-sphere contact mass. -/
theorem exists_sparseWholePeriodDirectSurvival_sparse_lower {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν : ℝ} (hν : ν < 1) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {ι : Type*} [Fintype ι] {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
        [Subsingleton s.Active] (root : s.Active) (sites : ι → Torus b.side) {r K : ℝ},
        0 < r → r ≤ K → 4 * K < b.side.val → s.armDuration.val ≤ 4 * K ^ 2 →
        SparseTorusGrowth b.side sites r K C ν →
        ∀ (ε : ℝ), 0 ≤ ε → ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
          ∀ (M : ℝ), (∀ x, |w x| ≤ M) →
          (∀ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r sites x) →
        ∀ (a : ℝ) (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (D : Set (Torus b.side))
          {y₀ y₁ : Torus b.side → Point}, Measurable y₀ → Measurable y₁ →
        let μ := staticProbeRootDirectProposal b D
        let P := s.sparseWholePeriodDirectSample root z ξ y₀ y₁
        let clear := (fun p ↦ (s.reconstruct (P p)).2) ⁻¹' s.sparseWholePeriodLiveClear a
        ENNReal.ofReal (max 0 ((1 - A * ε) * (volume : Measure (Torus b.side)).real D - μ.real clearᶜ)) ≤
          ∫⁻ x in D, ∫⁻ β, s.sparseWholePeriodLiveWeight a w (P (x, β)) ∂Bridge.law.prod Bridge.law := by
  obtain ⟨A, hA, hKato⟩ := exists_lintegral_sparseWholePeriodLiveAction_direct_sparse_le hC hν
  refine ⟨A.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro ι _ b k s _ root sites r K hr hrK hSide hTime hGrowth ε hε w hw hw₀ M hM hDom a z ξ D y₀ y₁ hy₀ hy₁
    μ P clear
  have : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  have hP : Measurable P := s.measurable_sparseWholePeriodDirectSample root z ξ hy₀ hy₁
  have hClear : MeasurableSet clear := (s.measurable_reconstruct.snd.comp hP)
    (s.measurableSet_sparseWholePeriodLiveClear a)
  let action p := s.sparseWholePeriodLiveAction w (P p).2.2
  have hAction : Measurable action := (s.measurable_sparseWholePeriodLiveAction hw).comp hP.snd.snd
  have hNonneg (p) : 0 ≤ action p := s.sparseWholePeriodLiveAction_nonneg hw₀ (P p).2.2
  have hInt : Integrable action μ := Integrable.of_bound hAction.aestronglyMeasurable _
    (ae_of_all _ fun p ↦ s.norm_sparseWholePeriodLiveAction_le hM (P p).2.2)
  let V := (volume : Measure (Torus b.side)).restrict D
  have hField : ENNReal.ofReal (∫ p, action p ∂μ) ≤ (A * ENNReal.ofReal ε) * V univ := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg)]
    change (∫⁻ p, ENNReal.ofReal (action p) ∂V.prod (Bridge.law.prod Bridge.law)) ≤ _
    rw [lintegral_prod _ hAction.ennreal_ofReal.aemeasurable, ← lintegral_const]
    exact lintegral_mono fun x ↦ hKato s root sites hr hrK hSide hTime hGrowth ε hw hw₀ M hM hDom z (y₀ x) (y₁ x)
  have hB : (A * ENNReal.ofReal ε) * V univ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) (measure_ne_top V univ)
  have hReal := ENNReal.toReal_mono hB hField
  rw [ENNReal.toReal_ofReal (integral_nonneg hNonneg), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε] at hReal
  change (∫ p, action p ∂μ) ≤ A.toReal * ε * (V univ).toReal at hReal
  rw [show V univ = (volume : Measure (Torus b.side)) D from Measure.restrict_apply_univ D] at hReal
  change (∫ p, action p ∂μ) ≤ A.toReal * ε * (volume : Measure (Torus b.side)).real D at hReal
  have hMass := measureReal_add_measureReal_compl (μ := μ) hClear
  have hUniv : μ.real univ = (volume : Measure (Torus b.side)).real D :=
    staticProbeRootDirectProposal_real_univ b D
  rw [hUniv] at hMass
  refine (ENNReal.ofReal_le_ofReal (max_le_max le_rfl ?_)).trans
    (s.ofReal_sparseWholePeriodDirectSurvivalLoss_le root a hw hw₀ hM z ξ D hy₀ hy₁)
  change _ ≤ μ.real clear - ∫ p, action p ∂μ
  linarith only [hReal, hMass]

end
end BoseEinstein.OpenArmWholePeriodStitch
