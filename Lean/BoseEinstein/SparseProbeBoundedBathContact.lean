import BoseEinstein.SparseProbeBoundedSurvival

/-! A geometric bath-contact bound for the exact bounded proposal loss. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

open private measurable_staticProbeRootDirectSample_at_root from BoseEinstein.StaticProbeRootSurvivalLoss
open private wholePeriodFieldWeight_zero from BoseEinstein.SparseProbeBoundedSurvival

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

private theorem openArmCanonicalPairWeight_hardRange_le_bounded (L : SideLength)
    (v : BoundedRepulsion) (c d : OpenArmCutInterval) (t : ℝ)
    (γ : ConfigurationPath 1 L × ConfigurationPath 1 L) :
    openArmCanonicalPairWeight L (.hardSphere ⟨v.range, v.range_pos⟩) (c.overlap d) (c.phase d t) γ ≤
      openArmCanonicalPairWeight L (.bounded v) (c.overlap d) (c.phase d t) γ := by
  by_cases h : γ ∈ openArmCanonicalContact L (c.overlap d) v.range
  · change (openArmCanonicalContact L (c.overlap d) v.range)ᶜ.indicator (fun _ ↦ 1) γ ≤ _
    have hOff : γ ∉ (openArmCanonicalContact L (c.overlap d) v.range)ᶜ := fun h' ↦ h' h
    rw [indicator_of_notMem hOff]
    exact (openArmCanonicalPairWeight_mem_Icc L (.bounded v) _ _ γ).1
  · change (openArmCanonicalContact L (c.overlap d) v.range)ᶜ.indicator (fun _ ↦ 1) γ ≤
      Real.exp (-openArmCanonicalSoftAction L v (c.phase d t) γ)
    rw [indicator_of_mem (show γ ∈ (openArmCanonicalContact L (c.overlap d) v.range)ᶜ from h)]
    have hZero : openArmCanonicalSoftAction L v (c.phase d t) γ = 0 := by
      unfold openArmCanonicalSoftAction
      calc
        _ = ∫ _ : Time × Time, (0 : ℝ) ∂c.phase d t := by
          apply integral_congr_ae
          filter_upwards [c.phase_ae_overlap_zero d t] with p hp
          exact boundedRepulsion_periodize_eq_zero_of_range_lt L v _ _
            (lt_of_not_ge (fun hc ↦ h ⟨0, p, hp, hc⟩))
        _ = _ := integral_zero _ _
    rw [hZero, neg_zero, Real.exp_zero]

set_option maxHeartbeats 1400000 in
private theorem canonicalSubperiodLiftedFactor_hardRange_le_bounded (b : Box) (v : BoundedRepulsion)
    (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (d : Fin 2)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (frozen : FrozenArm F → CanonicalSubperiodLift b) (live : RemainingArm F → CanonicalSubperiodLift b) :
    canonicalSubperiodLiftedFactor b (.hardSphere ⟨v.range, v.range_pos⟩) t τ σ F d j frozen live ≤
      canonicalSubperiodLiftedFactor b (.bounded v) t τ σ F d j frozen live := by
  simp only [canonicalSubperiodLiftedFactor, PhysicalPieces.factor]
  apply Finset.prod_le_prod
  intro k _
  split_ifs
  · exact ENNReal.ofReal_le_ofReal (openArmCanonicalPairWeight_hardRange_le_bounded _ _ _ _ _ _)
  · exact le_rfl

set_option maxHeartbeats 1300000 in
private theorem staticProbeLivePathWeight_hardRange_le_bounded (b : Box) (v : BoundedRepulsion)
    (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (w : Torus b.side → ℝ)
    (frozen : FrozenArm (Frozen root) → CanonicalSubperiodLift b)
    (live : RemainingArm (Frozen root) → CanonicalSubperiodLift b) :
    staticProbeLivePathWeight b (.hardSphere ⟨v.range, v.range_pos⟩) t τ σ (Frozen root) w frozen live ≤
      staticProbeLivePathWeight b (.bounded v) t τ σ (Frozen root) w frozen live := by
  dsimp only [staticProbeLivePathWeight]
  apply mul_le_mul' _ le_rfl
  apply mul_le_mul'
  · apply mul_le_mul' <;> apply Finset.prod_le_prod <;> intro j _ <;>
      exact canonicalSubperiodLiftedFactor_hardRange_le_bounded b v t τ σ (Frozen root) _ _ _ _
  · apply mul_le_mul' <;> apply Finset.prod_le_prod <;> intro j _ <;>
      exact canonicalSubperiodLiftedFactor_hardRange_le_bounded b v t τ σ (Frozen root) _ _ _ _

set_option maxHeartbeats 1700000 in
/-- Bounded repulsion loses no more direct proposal mass than the contact
test at the support radius, evaluated with the same frozen trajectories. -/
theorem staticProbeRootDirectInteractionLoss_le_bathContactMass (b : Box) (v : BoundedRepulsion)
    {t : ℝ} (ht : 0 ≤ t) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    {y₀ y₁ : Torus b.side → Point} (hy₀ : Measurable y₀) (hy₁ : Measurable y₁) :
    staticProbeRootDirectInteractionLoss b (.bounded v) t τ σ root e D y₀ y₁ ≤
      staticProbeRootDirectBathContactMass b ⟨v.range, v.range_pos⟩ t τ σ root e D y₀ y₁ := by
  let rad : {a : ℝ // 0 < a} := ⟨v.range, v.range_pos⟩
  let μ := staticProbeRootDirectProposal b D
  let _ : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  let A (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
    staticProbeRootDirectSample b τ σ root e (y₀ p.1) (y₁ p.1) p.2
  let B (p : Torus b.side × (Bridge.Noise × Bridge.Noise)) :=
    staticProbeLivePathWeight b (.bounded v) t τ σ (Frozen root) 0 e.2 (A p)
  let contact := (A ⁻¹' staticProbeRootBathClear b rad t τ σ root e.2)ᶜ
  have hA : Measurable A := measurable_staticProbeRootDirectSample_at_root b τ σ root e hy₀ hy₁
  have hContact : MeasurableSet contact :=
    (hA (measurableSet_staticProbeRootBathClear b rad t τ σ root e.2)).compl
  have hB : Measurable B :=
    (measurable_staticProbeLivePathWeight b (.bounded v) t τ σ (Frozen root) measurable_zero e.2).comp hA
  have hB₁ (p) : B p ≤ 1 :=
    staticProbeLivePathWeight_le_one b (.bounded v) ht τ σ (Frozen root) (fun _ ↦ le_rfl) e.2 (A p)
  have hLoss : Integrable (fun p ↦ 1 - (B p).toReal) μ := by
    apply Integrable.of_bound (measurable_const.sub hB.ennreal_toReal).aestronglyMeasurable 1
    apply ae_of_all
    intro p
    change ‖1 - (B p).toReal‖ ≤ 1
    have h : (B p).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hB₁ p)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_self _ ENNReal.toReal_nonneg
  have hInt : Integrable (contact.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const _).indicator hContact
  have hPt (p) : 1 - (B p).toReal ≤ contact.indicator (fun _ ↦ (1 : ℝ)) p := by
    by_cases hp : p ∈ contact
    · rw [indicator_of_mem hp]
      exact sub_le_self _ ENNReal.toReal_nonneg
    · rw [indicator_of_notMem hp]
      have hClear : A p ∈ staticProbeRootBathClear b rad t τ σ root e.2 := by
        by_contra hn
        exact hp hn
      have hHard : staticProbeLivePathWeight b (.hardSphere rad) t τ σ (Frozen root) 0 e.2 (A p) = 1 := by
        rw [staticProbeLivePathWeight_hardSphere_eq_indicator, indicator_of_mem hClear]
        simp only [wholePeriodFieldWeight_zero, Finset.prod_const_one]
      have hEq : B p = 1 := le_antisymm (hB₁ p)
        (hHard ▸ staticProbeLivePathWeight_hardRange_le_bounded b v t τ σ root 0 e.2 (A p))
      rw [hEq, ENNReal.toReal_one, sub_self]
  have h := integral_mono hLoss hInt hPt
  rw [integral_indicator hContact, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

/-- The physical support-radius contact test and the sparse field action
jointly control survival of the actual bounded replant proposal. -/
theorem exists_staticProbeRootDirectSurvivingMass_bounded_contact_lower {C : ℝ≥0∞}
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
              staticProbeRootDirectBathContactMass b ⟨v.range, v.range_pos⟩ t τ σ root e D y₀ y₁)) ≤
              staticProbeRootDirectSurvivingMass b (.bounded v) t τ σ root w e D y₀ y₁ (fun _ ↦ 1) := by
  obtain ⟨A, hA, h⟩ := exists_staticProbeRootDirectSurvivingMass_bounded_sparse_lower hC hν
  refine ⟨A, hA, ?_⟩
  intro ι _ b z r K t hr hrK hSide ht hT hz v τ σ root ε hε w hw hw₀ hwSparse e D y₀ y₁ hy₀ hy₁
  have hLoss := staticProbeRootDirectInteractionLoss_le_bathContactMass b v ht.le τ σ root e D hy₀ hy₁
  exact (ENNReal.ofReal_le_ofReal (max_le_max le_rfl (sub_le_sub_left hLoss _))).trans
    (h b z hr hrK hSide ht hT hz v τ σ root hε hw hw₀ hwSparse e D hy₀ hy₁)

end
end BoseEinstein
