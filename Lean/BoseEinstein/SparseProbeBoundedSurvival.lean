import BoseEinstein.SparseProbeSurvivingProposals

/-! The exact loss of the bounded-repulsion one-period root proposal. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

open private staticProbeRootLiveAction_nonneg norm_staticProbeRootLiveAction_le
  measurable_staticProbeRootDirectSample_at_root from BoseEinstein.StaticProbeRootSurvivalLoss
open private integral_staticProbeRootLiveAction_direct_le staticProbeRootDirectProposal_real_univ
  from BoseEinstein.SparseProbeSurvivingProposals

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The rejection weight due to interaction with the unchanged bath. -/
def staticProbeRootDirectInteractionLoss (b : Box) (v : Interaction) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    (y₀ y₁ : Torus b.side → Point) : ℝ :=
  ∫ p : Torus b.side × (Bridge.Noise × Bridge.Noise),
    1 - (staticProbeLivePathWeight b v t τ σ (Frozen root) 0 e.2
      (staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2)).toReal
    ∂staticProbeRootDirectProposal b D

private theorem wholePeriodFieldWeight_zero (b : Box) (t : ℝ)
    (p : ConfigurationPath b.particles b.side) :
    wholePeriodFieldWeight b t 0 p = 1 := by
  simp [wholePeriodFieldWeight, staticFieldHalfWeight, staticFieldHalfOccupation]

set_option maxHeartbeats 1400000 in
/-- The live interaction factor and the root's field action separate at fixed exterior. -/
theorem staticProbeLivePathWeight_eq_zeroField_mul_exp (b : Box) (v : Interaction) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (w : Torus b.side → ℝ)
    (f : FrozenArm (Frozen root) → CanonicalSubperiodLift b)
    (a : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
    staticProbeLivePathWeight b v t τ σ (Frozen root) w f a =
      staticProbeLivePathWeight b v t τ σ (Frozen root) 0 f a *
        ENNReal.ofReal (Real.exp (-staticProbeRootLiveAction b t root w a)) := by
  have hField :
      (∏ j : RemainingArm (Frozen root), wholePeriodFieldWeight (b.withParticles 1) t w
        (openArmPinnedSamplePath b.side t (a j).2)) =
      ENNReal.ofReal (Real.exp (-staticProbeRootLiveAction b t root w a)) := by
    unfold wholePeriodFieldWeight staticFieldHalfWeight staticProbeRootLiveAction
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
      ← Finset.sum_neg_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    exact neg_mul _ _
  simp only [staticProbeLivePathWeight, wholePeriodFieldWeight_zero, Finset.prod_const_one,
    mul_one, hField]

set_option maxHeartbeats 2000000 in
/-- The direct proposal loses at most its expected interaction rejection weight and field action. -/
theorem ofReal_staticProbeRootDirectInteractionLoss_le (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    {y₀ y₁ : Torus b.side → Point} (hy₀ : Measurable y₀) (hy₁ : Measurable y₁) :
    let μ := staticProbeRootDirectProposal b D
    let A (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
      staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2
    ENNReal.ofReal (max 0 (μ.real univ - staticProbeRootDirectInteractionLoss b v t τ σ root e D y₀ y₁ -
      ∫ p, staticProbeRootLiveAction b t root w (A p) ∂μ)) ≤
      staticProbeRootDirectSurvivingMass b v t τ σ root w e D y₀ y₁ (fun _ ↦ 1) := by
  intro μ A
  let _ : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  let F (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
    staticProbeLivePathWeight b v t τ σ (Frozen root) 0 e.2 (A p)
  let f (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) := (F p).toReal
  let a (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
    staticProbeRootLiveAction b t root w (A p)
  let g (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) := f p * Real.exp (-a p)
  have hA : Measurable A := measurable_staticProbeRootDirectSample_at_root b τ σ root e hy₀ hy₁
  have hF : Measurable F :=
    (measurable_staticProbeLivePathWeight b v t τ σ (Frozen root) measurable_zero e.2).comp hA
  have hF₁ (p) : F p ≤ 1 :=
    staticProbeLivePathWeight_le_one b v ht τ σ (Frozen root) (fun _ ↦ le_rfl) e.2 (A p)
  have hFfin (p) : F p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hF₁ p)
  have hf₀ (p) : 0 ≤ f p := ENNReal.toReal_nonneg
  have hf₁ (p) : f p ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hF₁ p)
  have ha : Measurable a := (measurable_staticProbeRootLiveAction b t root hw).comp hA
  have ha₀ (p) : 0 ≤ a p := staticProbeRootLiveAction_nonneg b ht root hw₀ (A p)
  have haInt : Integrable a μ := Integrable.of_bound ha.aestronglyMeasurable (2 * t * C)
    (ae_of_all _ fun p ↦ norm_staticProbeRootLiveAction_le b ht root hwC (A p))
  have hLoss : Integrable (fun p ↦ 1 - f p) μ := by
    apply Integrable.of_bound (measurable_const.sub hF.ennreal_toReal).aestronglyMeasurable 1
    exact ae_of_all _ fun p ↦ by
      change ‖1 - f p‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hf₁ p))]
      linarith [hf₀ p]
  have hg : Measurable g := hF.ennreal_toReal.mul ha.neg.exp
  have hg₀ (p) : 0 ≤ g p := mul_nonneg (hf₀ p) (Real.exp_nonneg _)
  have hgInt : Integrable g μ := by
    apply Integrable.of_bound hg.aestronglyMeasurable 1
    apply ae_of_all
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ p)]
    calc
      _ ≤ 1 * Real.exp (-a p) := mul_le_mul_of_nonneg_right (hf₁ p) (Real.exp_nonneg _)
      _ ≤ 1 := by rw [one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha₀ p))
  have hComparison : ∀ p, 1 - (1 - f p) - a p ≤ g p := by
    intro p
    calc
      _ ≤ f p * (1 - a p) := by nlinarith only [mul_nonneg (sub_nonneg.mpr (hf₁ p)) (ha₀ p)]
      _ ≤ _ := by
        have hExp : 1 - a p ≤ Real.exp (-a p) := by
          linarith only [Real.add_one_le_exp (-a p)]
        exact mul_le_mul_of_nonneg_left hExp (hf₀ p)
  have hOne : Integrable (fun _ : Torus b.side × (Bridge.Noise × Bridge.Noise) ↦ (1 : ℝ)) μ :=
    integrable_const _
  have hMean := integral_mono ((hOne.sub hLoss).sub haInt) hgInt hComparison
  rw [integral_sub' (hOne.sub hLoss) haInt, integral_sub' hOne hLoss,
    integral_const, smul_eq_mul, mul_one] at hMean
  refine (ENNReal.ofReal_le_ofReal (max_le (integral_nonneg hg₀) hMean)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hgInt (ae_of_all _ hg₀)]
  change (∫⁻ p, ENNReal.ofReal (g p) ∂((volume : Measure (Torus b.side)).restrict D).prod
    (Bridge.law.prod Bridge.law)) = _
  rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro β
  change ENNReal.ofReal (g (x, β)) =
    staticProbeLivePathWeight b v t τ σ (Frozen root) w e.2 (A (x, β)) * 1
  rw [show g (x, β) = (F (x, β)).toReal * Real.exp (-a (x, β)) from rfl,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFfin _),
    staticProbeLivePathWeight_eq_zeroField_mul_exp, mul_one]

set_option maxHeartbeats 1650000 in
/-- Sparse-field Kato control supplies the field part of the exact bounded-repulsion loss. -/
theorem exists_staticProbeRootDirectSurvivingMass_bounded_sparse_lower {C : ℝ≥0∞}
    (hC : C ≠ ∞) {ν : ℝ} (hν : ν < 1) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {ι : Type*} [Fintype ι] (b : Box) (z : ι → Torus b.side) {r K t : ℝ},
        0 < r → r ≤ K → 4 * K < b.side.val → 0 < t → t ≤ 4 * K ^ 2 →
        SparseTorusGrowth b.side z r K C ν →
        ∀ (v : BoundedRepulsion) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
          {ε : ℝ}, 0 ≤ ε → ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
          (∀ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r z x) →
          ∀ (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
            {y₀ y₁ : Torus b.side → Point}, Measurable y₀ → Measurable y₁ →
            ENNReal.ofReal (max 0 ((1 - A * ε) * (volume : Measure (Torus b.side)).real D -
              staticProbeRootDirectInteractionLoss b (.bounded v) t τ σ root e D y₀ y₁)) ≤
              staticProbeRootDirectSurvivingMass b (.bounded v) t τ σ root w e D y₀ y₁ (fun _ ↦ 1) := by
  obtain ⟨A, hAfin, hDirect⟩ := exists_lintegral_staticProbeDirectBridgeAction_sparse_le hC hν
  refine ⟨A.toReal + A.toReal, add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  intro ι _ b z r K t hr hrK hSide ht hT hz v τ σ root ε hε w hw hw₀ hwSparse e D y₀ y₁ hy₀ hy₁
  let B := sparseTorusEnvelopeWeight * (C * ENNReal.ofReal (2 ^ ν))
  let M := ENNReal.ofReal (ε / r ^ 2) * B
  have hBfin : B ≠ ∞ := ENNReal.mul_ne_top sparseTorusEnvelopeWeight_ne_top
    (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  have hMfin : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
  obtain ⟨hBound, _⟩ := sparseTorusEnvelope_bounds b.side z hr hrK hSide hz
  have hwM (x) : |w x| ≤ M.toReal := by
    rw [abs_of_nonneg (hw₀ x), ← ENNReal.toReal_ofReal (hw₀ x)]
    exact ENNReal.toReal_mono hMfin ((hwSparse x).trans (mul_le_mul_of_nonneg_left (hBound x) zero_le))
  have hEfin : A * ENNReal.ofReal ε ≠ ∞ := ENNReal.mul_ne_top hAfin ENNReal.ofReal_ne_top
  have hField := integral_staticProbeRootLiveAction_direct_le b ht.le τ σ root hw hw₀ hwM e D hy₀ hy₁
    hEfin (hDirect b.side z hr hrK hSide ht hT hz ε (ENNReal.ofReal ∘ w) hwSparse)
  rw [ENNReal.toReal_add hEfin hEfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at hField
  refine (ENNReal.ofReal_le_ofReal (max_le_max le_rfl ?_)).trans
    (ofReal_staticProbeRootDirectInteractionLoss_le b (.bounded v) ht.le τ σ root hw hw₀ hwM e D hy₀ hy₁)
  rw [staticProbeRootDirectProposal_real_univ]
  linear_combination hField

end
end BoseEinstein
