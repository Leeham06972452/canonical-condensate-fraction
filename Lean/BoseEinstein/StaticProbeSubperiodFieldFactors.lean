import BoseEinstein.StaticProbeSubperiodFrozen

/-! Separating the one-body source on the frozen and replantable pieces. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal

noncomputable section

private theorem wholePeriodFieldWeight_le_one_of_nonneg (b : Box) {t : ℝ} (ht : 0 ≤ t)
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x) (p : ConfigurationPath b.particles b.side) :
    wholePeriodFieldWeight b t w p ≤ 1 := by
  have h : 0 ≤ staticFieldHalfOccupation b w p :=
    integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₀ _)
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) h)

theorem staticProbeSubperiodPathWeight_le_one (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (τ σ : Equiv.Perm (Fin b.particles)) {w : Torus b.side → ℝ}
    (hw₀ : ∀ x, 0 ≤ w x) (p : CanonicalSubperiodArmArray b) :
    staticProbeSubperiodPathWeight b v l r τ σ w p ≤ 1 := by
  unfold staticProbeSubperiodPathWeight subperiodFreezeWeight staticProbeSubperiodArrayFieldWeight
    subperiodTwoHalfFieldWeight
  refine mul_le_one' (mul_le_one' (mul_le_one' ?_ ?_) (mul_le_one' ?_ ?_))
    (mul_le_one' (mul_le_one' ?_ ?_) (mul_le_one' ?_ ?_))
  · exact interactionPathWeight_le_one b v hl _
  · exact interactionPathWeight_le_one b v hl _
  · exact interactionPathWeight_le_one b v hr _
  · exact interactionPathWeight_le_one b v hr _
  · exact wholePeriodFieldWeight_le_one_of_nonneg b hl hw₀ _
  · exact wholePeriodFieldWeight_le_one_of_nonneg b hl hw₀ _
  · exact wholePeriodFieldWeight_le_one_of_nonneg b hr hw₀ _
  · exact wholePeriodFieldWeight_le_one_of_nonneg b hr hw₀ _

private theorem wholePeriodFieldWeight_subperiodArmConfiguration (b : Box) (t : ℝ) (d : Fin 2)
    (a : Equiv.Perm (Fin b.particles)) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) →
      ConfigurationPath 1 b.side)) :
    wholePeriodFieldWeight b t w (subperiodArmConfiguration d a (fun _ _ s ↦ s) p) =
      ∏ i : Fin b.particles, wholePeriodFieldWeight (b.withParticles 1) t w (p.2 (i, d)) := by
  let f (i : Fin b.particles) (u : Time) := w (p.2 (i, d) u 0)
  have hf (i : Fin b.particles) : Integrable (f i) volume := by
    have hm : Measurable (f i) := hw.comp ((continuous_apply 0).comp (p.2 (i, d)).continuous).measurable
    exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun u ↦ hwC _)
  have hs : staticFieldHalfOccupation b w (subperiodArmConfiguration d a (fun _ _ s ↦ s) p) =
      ∑ i : Fin b.particles, staticFieldHalfOccupation (b.withParticles 1) w (p.2 (i, d)) := by
    unfold staticFieldHalfOccupation
    simp only [subperiodArmConfiguration, openArmSingletonPathEquiv_symm_apply, Box.withParticles,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    have h (u : Time) : (∑ i : Fin b.particles, f (a i) u) = ∑ i : Fin b.particles, f i u :=
      Equiv.sum_comp a (fun i ↦ f i u)
    simp_rw [show (fun u : Time ↦ ∑ i : Fin b.particles, w (p.2 (a i, d) u 0)) =
      (fun u : Time ↦ ∑ i : Fin b.particles, f i u) from funext h]
    exact integral_finsetSum _ (fun i _ ↦ hf i)
  simp only [wholePeriodFieldWeight, staticFieldHalfWeight, hs, Finset.mul_sum, Real.exp_sum]
  rw [ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ ↦ (Real.exp_pos _).le

/-- In the lifted array the entire field splits into exterior factors and individual arm factors. -/
theorem staticProbeSubperiodArrayFieldWeight_eq_prod_arms (b : Box) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) →
      ConfigurationPath 1 b.side)) :
    staticProbeSubperiodArrayFieldWeight b l r τ σ w p =
      (wholePeriodFieldWeight b l w p.1.2.1.2 * wholePeriodFieldWeight b l w p.1.2.2.2) *
        ∏ j : Fin b.particles × Fin 2, wholePeriodFieldWeight (b.withParticles 1) r w (p.2 j) := by
  unfold staticProbeSubperiodArrayFieldWeight subperiodTwoHalfFieldWeight
  dsimp only
  rw [wholePeriodFieldWeight_subperiodArmConfiguration b r _ _ hw hwC,
    wholePeriodFieldWeight_subperiodArmConfiguration b r _ _ hw hwC]
  congr 1
  rw [← Equiv.prod_comp (Equiv.prodComm (Fin 2) (Fin b.particles)), Fintype.prod_prod_type, Fin.prod_univ_two]
  rfl

/-- Physical path factors that are unchanged when only the remaining marks are moved. -/
def staticProbeFrozenPathWeight (b : Box) (v : Interaction) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (w : Torus b.side → ℝ)
    (e : SubperiodFrozenMarkExterior b F) (fill : CanonicalSubperiodLift b) : ℝ≥0∞ :=
  let field := (wholePeriodFieldWeight b l w e.1.1.2.1.2 * wholePeriodFieldWeight b l w e.1.1.2.2.2) *
    ∏ j : FrozenArm F, wholePeriodFieldWeight (b.withParticles 1) r w (openArmPinnedSamplePath b.side r (e.2 j).2)
  let ext := interactionPathWeight b v l e.1.1.2.1.2 * interactionPathWeight b v l e.1.1.2.2.2
  let bath (d : Fin 2) := canonicalSubperiodLiftedFactor b v r τ σ F d (.inl ()) e.2 (fun _ ↦ fill)
  ext * (bath 0 * bath 1) * field

/-- Path factors involving a replantable arm. Other interactions have already been recorded. -/
def staticProbeLivePathWeight (b : Box) (v : Interaction) (r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (w : Torus b.side → ℝ)
    (frozen : FrozenArm F → CanonicalSubperiodLift b) (live : RemainingArm F → CanonicalSubperiodLift b) :
    ℝ≥0∞ :=
  let field := ∏ j : RemainingArm F,
    wholePeriodFieldWeight (b.withParticles 1) r w (openArmPinnedSamplePath b.side r (live j).2)
  let factor (d : Fin 2) (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))) :=
    canonicalSubperiodLiftedFactor b v r τ σ F d j frozen live
  let own (d : Fin 2) := ∏ j : RemainingArm F,
    canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) frozen (fun _ ↦ live j)
  let pairs (d : Fin 2) := ∏ j : Sym2 (RemainingArm F), factor d (.inr (.inr j))
  (own 0 * own 1) * (pairs 0 * pairs 1) * field

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2000000 in
/-- Exact factorization of the full tilted path weight at the fixed exterior. -/
theorem staticProbeSubperiodPathWeight_split (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F)
    (a : RemainingArm F → CanonicalSubperiodLift b) (fill : CanonicalSubperiodLift b) :
    staticProbeSubperiodPathWeight b v l r τ σ w ((splitTiltedSubperiodArms b F).symm ((e, u), a)) =
      staticProbeFrozenPathWeight b v l r τ σ F w e fill * staticProbeLivePathWeight b v r τ σ F w e.2 a := by
  let read (_ : Fin b.particles × Fin 2) (_ : SubperiodOuterRecord b) (a : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side r a.2
  let p := (splitTiltedSubperiodArms b F).symm ((e, u), a)
  let z := (splitCanonicalSubperiodFrozenMarks b F).symm (e, u)
  let assign := subperiodCanonicalAssignment τ σ
  have hm (j : Fin b.particles × Fin 2) : Measurable (fun q : SubperiodOuterRecord b ×
      CanonicalSubperiodLift b ↦ read j q.1 q.2) :=
    (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd
  have hExpose : exposeFrozenArmArray F p = (z, a) := by
    dsimp only [p, splitTiltedSubperiodArms]
    rw [MeasurableEquiv.trans_symm]
    exact (exposeFrozenArmArray F).apply_symm_apply _
  have hHalf (d : Fin 2) : interactionPathWeight b v r (subperiodArmConfiguration d (assign d) read p) =
      (∏ j : RemainingArm F, canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) e.2 (fun _ ↦ a j)) *
      (canonicalSubperiodLiftedFactor b v r τ σ F d (.inl ()) e.2 (fun _ ↦ fill) *
        ∏ j : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inr j)) e.2 a) := by
    have hRead := subperiodArmConfiguration_piecePath F d (assign d) read hm p
    simp only [hExpose] at hRead
    rw [(subperiodArmPieces F d (assign d) read hm).interactionPathWeight_eq_factors
      subperiodArmInterval v hr subperiodArmInterval_cover _ z a fill hRead]
    simp only [assign, read, canonicalSubperiodLiftedFactor_eq]
    rw [show z.2 = e.2 from rfl]
    congr!
  have hFieldProduct :
      (∏ j : Fin b.particles × Fin 2, wholePeriodFieldWeight (b.withParticles 1) r w (read j p.1 (p.2 j))) =
      (∏ j : FrozenArm F, wholePeriodFieldWeight (b.withParticles 1) r w (read j.val p.1 (e.2 j))) *
      ∏ j : RemainingArm F, wholePeriodFieldWeight (b.withParticles 1) r w (read j.val p.1 (a j)) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Fin b.particles × Fin 2 ↦ j.1 ∈ F)]
    have hf (j : FrozenArm F) : p.2 j.val = e.2 j := congrArg (fun q ↦ q.1.2 j) hExpose
    have ha (j : RemainingArm F) : p.2 j.val = a j := congrArg (fun q ↦ q.2 j) hExpose
    simp only [hf, ha]
  change staticProbeSubperiodPathWeight b v l r τ σ w p = _
  rw [staticProbeSubperiodPathWeight, subperiodFreezeWeight,
    staticProbeSubperiodArrayFieldWeight_eq_prod_arms b l r τ σ hw hwC]
  change (interactionPathWeight b v l _ * interactionPathWeight b v l _) *
      (interactionPathWeight b v r (subperiodArmConfiguration 0 (assign 0) read p) *
        interactionPathWeight b v r (subperiodArmConfiguration 1 (assign 1) read p)) *
      ((wholePeriodFieldWeight b l w _ * wholePeriodFieldWeight b l w _) *
         ∏ j : Fin b.particles × Fin 2, wholePeriodFieldWeight (b.withParticles 1) r w (read j p.1 (p.2 j))) = _
  rw [hHalf 0, hHalf 1, hFieldProduct]
  have hExterior₀ : subperiodOuterExterior b p.1 0 = e.1.1.2.1.2 := rfl
  have hExterior₁ : subperiodOuterExterior b p.1 1 = e.1.1.2.2.2 := rfl
  have hField₀ : (Prod.map id (openArmProjectTaggedArmArray b.side r) p).1.2.1.2 = e.1.1.2.1.2 := rfl
  have hField₁ : (Prod.map id (openArmProjectTaggedArmArray b.side r) p).1.2.2.2 = e.1.1.2.2.2 := rfl
  rw [hExterior₀, hExterior₁, hField₀, hField₁]
  dsimp only [staticProbeFrozenPathWeight, staticProbeLivePathWeight, read]
  ac_rfl

end
end BoseEinstein
