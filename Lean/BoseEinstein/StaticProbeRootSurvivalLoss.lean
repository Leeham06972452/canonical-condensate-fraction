import BoseEinstein.StaticProbeRootColdContacts
import BoseEinstein.LongPathLowerBound

/-! The stochastic loss isolated by the actual hard-sphere root comparison. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

open private rootLiveArmCoordinate rootDirectLift from BoseEinstein.StaticProbeRootDirectWindings
open private norm_staticFieldHalfOccupation_le from BoseEinstein.SparseFieldPressureCanonical

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- Sum of the two physical one-body actions on the movable root's bridges. -/
def staticProbeRootLiveAction (b : Box) (t : ℝ) (root : Fin b.particles) (w : Torus b.side → ℝ)
    (a : RemainingArm (Frozen root) → CanonicalSubperiodLift b) : ℝ :=
  ∑ j, t * staticFieldHalfOccupation (b.withParticles 1) w (openArmPinnedSamplePath b.side t (a j).2)

theorem measurable_staticProbeRootLiveAction (b : Box) (t : ℝ) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) :
    Measurable (staticProbeRootLiveAction b t root w) := by
  apply Finset.measurable_sum
  intro j _
  exact (((measurable_staticFieldHalfOccupation (b.withParticles 1) hw).comp
    ((measurable_openArmPinnedSamplePath b.side t).comp (measurable_snd.comp (measurable_pi_apply j))))).const_mul t

private theorem staticProbeRootLiveAction_nonneg (b : Box) {t : ℝ} (ht : 0 ≤ t) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x)
    (a : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
    0 ≤ staticProbeRootLiveAction b t root w a :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ht (integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₀ _))

private theorem norm_staticProbeRootLiveAction_le (b : Box) {t : ℝ} (ht : 0 ≤ t) (root : Fin b.particles)
    {w : Torus b.side → ℝ} {C : ℝ} (hwC : ∀ x, |w x| ≤ C) (a : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
    ‖staticProbeRootLiveAction b t root w a‖ ≤ 2 * t * C := by
  have hcard : Fintype.card (RemainingArm (Frozen root)) = 2 := by
    rw [← Fintype.card_congr (subperiodRootArmEquiv b root), Fintype.card_fin]
  let g (j : RemainingArm (Frozen root)) := staticFieldHalfOccupation (b.withParticles 1) w
    (openArmPinnedSamplePath b.side t (a j).2)
  calc
    _ ≤ ∑ j, ‖t * g j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : RemainingArm (Frozen root), (t * C) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht]
      have h := norm_staticFieldHalfOccupation_le (b.withParticles 1) hwC (openArmPinnedSamplePath b.side t (a j).2)
      exact mul_le_mul_of_nonneg_left (by simpa only [g, Box.withParticles, Nat.cast_one, one_mul] using h) ht
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

private theorem staticProbeLivePathWeight_eq_exp_action (b : Box) (rad : {a : ℝ // 0 < a}) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (w : Torus b.side → ℝ)
    (f : FrozenArm (Frozen root) → CanonicalSubperiodLift b)
    (a : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
    staticProbeLivePathWeight b (.hardSphere rad) t τ σ (Frozen root) w f a =
      ENNReal.ofReal ((staticProbeRootBathClear b rad t τ σ root f).indicator
        (fun p ↦ Real.exp (-staticProbeRootLiveAction b t root w p)) a) := by
  rw [staticProbeLivePathWeight_hardSphere_eq_indicator]
  by_cases h : a ∈ staticProbeRootBathClear b rad t τ σ root f
  · rw [indicator_of_mem h, indicator_of_mem h]
    unfold wholePeriodFieldWeight staticFieldHalfWeight staticProbeRootLiveAction
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    exact neg_mul _ _
  · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]

private theorem measurable_staticProbeRootDirectSample_at_root (b : Box) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) {y₀ y₁ : Torus b.side → Point}
    (hy₀ : Measurable y₀) (hy₁ : Measurable y₁) :
    Measurable (fun p : Torus b.side × (Bridge.Noise × Bridge.Noise) ↦
      staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2) := by
  let P₀ (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) := rootDirectLift b τ σ root e 0 (y₀ p.1) p.2.1
  let P₁ (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) := rootDirectLift b τ σ root e 1 (y₁ p.1) p.2.2
  have h₀ : Measurable P₀ := measurable_const.prodMk
    (measurable_const.prodMk ((hy₀.comp measurable_fst).prodMk measurable_snd.fst))
  have h₁ : Measurable P₁ := measurable_const.prodMk
    (measurable_const.prodMk ((hy₁.comp measurable_fst).prodMk measurable_snd.snd))
  exact (rootLiveArmCoordinate b root).symm.measurable.comp (h₀.prodMk h₁)

/-- The proposal measure is ordinary root volume on the probe and two centered bridge noises. -/
def staticProbeRootDirectProposal (b : Box) (D : Set (Torus b.side)) :
    Measure (Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
  ((volume : Measure (Torus b.side)).restrict D).prod (Bridge.law.prod Bridge.law)

set_option maxHeartbeats 1750000 in
/-- The true surviving proposal mass loses at most the bath-contact mass and the mean one-body action. -/
theorem ofReal_staticProbeRootDirectSurvivalLoss_le (b : Box) (rad : {a : ℝ // 0 < a}) {t : ℝ} (ht : 0 ≤ t)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    {y₀ y₁ : Torus b.side → Point} (hy₀ : Measurable y₀) (hy₁ : Measurable y₁) :
    let μ := staticProbeRootDirectProposal b D
    let A (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
      staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2
    let clear := A ⁻¹' staticProbeRootBathClear b rad t τ σ root e.2
    let action := staticProbeRootLiveAction b t root w ∘ A
    ENNReal.ofReal (max 0 (μ.real clear - ∫ p, action p ∂μ)) ≤
      staticProbeRootDirectSurvivingMass b (.hardSphere rad) t τ σ root w e D y₀ y₁ (fun _ ↦ 1) := by
  intro μ A clear action
  have hμ : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  have hA : Measurable A := measurable_staticProbeRootDirectSample_at_root b τ σ root e hy₀ hy₁
  have hClear : MeasurableSet clear := hA (measurableSet_staticProbeRootBathClear b rad t τ σ root e.2)
  have hAction : Measurable action := (measurable_staticProbeRootLiveAction b t root hw).comp hA
  have hNonneg (p) : 0 ≤ action p := staticProbeRootLiveAction_nonneg b ht root hw₀ (A p)
  have hInt : Integrable action μ := Integrable.of_bound hAction.aestronglyMeasurable (2 * t * C)
    (ae_of_all _ fun p ↦ norm_staticProbeRootLiveAction_le b ht root hwC (A p))
  let g := clear.indicator (fun p ↦ Real.exp (-action p))
  have hg : Measurable g := hAction.neg.exp.indicator hClear
  have hPos (p) : 0 ≤ g p := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
  have hBound (p) : ‖g p‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hPos p)]
    exact (indicator_le_self' (fun _ _ ↦ Real.exp_nonneg _) p).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNonneg p)))
  have hgInt : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hBound)
  have hSurvive := bridgeSurvivalWeight_ge μ hClear action hInt hNonneg hgInt
  refine (ENNReal.ofReal_le_ofReal hSurvive).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hgInt (ae_of_all _ hPos)]
  change (∫⁻ p, ENNReal.ofReal (g p) ∂((volume : Measure (Torus b.side)).restrict D).prod
    (Bridge.law.prod Bridge.law)) = _
  rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro β
  have h : g (x, β) = (staticProbeRootBathClear b rad t τ σ root e.2).indicator
      (fun p ↦ Real.exp (-staticProbeRootLiveAction b t root w p)) (A (x, β)) := by
    by_cases hmem : A (x, β) ∈ staticProbeRootBathClear b rad t τ σ root e.2
    · rw [show g (x, β) = Real.exp (-action (x, β)) from
        indicator_of_mem (show (x, β) ∈ clear from hmem) _, indicator_of_mem hmem]
      rfl
    · rw [show g (x, β) = 0 from indicator_of_notMem (show (x, β) ∉ clear from hmem) _, indicator_of_notMem hmem]
  rw [h, ← staticProbeLivePathWeight_eq_exp_action]
  exact (mul_one _).symm

end
end BoseEinstein
