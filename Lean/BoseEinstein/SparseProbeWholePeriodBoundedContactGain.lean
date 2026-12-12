import BoseEinstein.SparseProbeWholePeriodBoundedDirect

/-! The geometric contact loss is an exterior-measurable bounded replant gain. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex sparseRootArmCoordinate from BoseEinstein.SparseProbeWholePeriodDirect
open private staticProbeCenteredDisplacement from BoseEinstein.StaticProbeRootCenteredGeometry

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private theorem measurable_sparseWholePeriodAnchor (root : s.Active) (d : Bool) :
    Measurable (fun z : s.RootRemovedExposed root → Torus b.side ↦ s.sparseWholePeriodAnchor root z d) :=
  (measurable_pi_apply 0).comp ((s.measurable_freezePins (root, d)).fst.comp
    ((s.measurable_sparseRootInsert root).comp (measurable_const.prodMk measurable_id)))

private theorem measurable_sparseWholePeriodCenteredEnd_joint [Subsingleton s.Active] (root : s.Active) (d : Fin 2) :
    Measurable (fun p : (s.RootRemovedExposed root → Torus b.side) × Torus b.side ↦
      s.sparseWholePeriodCenteredEnd root p.1 d p.2) := by
  let X := (s.RootRemovedExposed root → Torus b.side) × Torus b.side
  let a (p : X) := s.sparseWholePeriodAnchor root p.1 (sparseRootArmIndex s root d).2
  have ha : Measurable a := (measurable_sparseWholePeriodAnchor s root _).comp measurable_fst
  change Measurable (fun p : X ↦ localTorusPositionLift b.side (a p) +
    staticProbeCenteredDisplacement b.side (a p) p.2)
  apply ((measurePreserving_localTorusPositionLift b.side).measurable.comp ha).add
  apply Measurable.of_eval
  intro j
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc b.side.val (-b.side.val / 2)).measurable.comp
    (((measurable_pi_apply j).comp measurable_snd).sub ((measurable_pi_apply j).comp ha)))

set_option maxHeartbeats 1300000 in
private theorem measurable_sparseWholePeriodCenteredSample_joint [Subsingleton s.Active] (root : s.Active) :
    Measurable (fun p : s.SparseRootExterior root × (Torus b.side × (Bridge.Noise × Bridge.Noise)) ↦
      s.sparseWholePeriodDirectSample root p.1.1 p.1.2
        (s.sparseWholePeriodCenteredEnd root p.1.1 0) (s.sparseWholePeriodCenteredEnd root p.1.1 1) p.2) := by
  let X := s.SparseRootExterior root × (Torus b.side × (Bridge.Noise × Bridge.Noise))
  let z (p : X) := p.1.1
  let x (p : X) := p.2.1
  let zx (p : X) : (s.RootRemovedExposed root → Torus b.side) × Torus b.side := (z p, x p)
  let y' (d : Fin 2) (p : (s.RootRemovedExposed root → Torus b.side) × Torus b.side) :=
    s.sparseWholePeriodCenteredEnd root p.1 d p.2
  let y (d : Fin 2) := y' d ∘ zx
  have hz : Measurable z := measurable_fst.fst
  have hx : Measurable x := measurable_snd.fst
  have hzx : Measurable zx := hz.prodMk hx
  have hy (d : Fin 2) : Measurable (y d) := (measurable_sparseWholePeriodCenteredEnd_joint s root d).comp hzx
  have hIns : Measurable (fun p : X ↦ s.sparseRootInsert root (z p) (x p)) :=
    (s.measurable_sparseRootInsert root).comp (hx.prodMk hz)
  have hArm (d : Fin 2) (β : X → Bridge.Noise) (hβ : Measurable β) :
      Measurable (fun p : X ↦ s.sparseWholePeriodDirectArm root (z p) d (y d p) (β p)) := by
    let i := sparseRootArmIndex s root d
    let A (p : X) := localTorusPositionLift b.side (s.sparseWholePeriodAnchor root (z p) i.2)
    have hA : Measurable A := (measurePreserving_localTorusPositionLift b.side).measurable.comp
      ((measurable_sparseWholePeriodAnchor s root i.2).comp hz)
    exact (s.measurable_chronologicalFreezeArm i).comp
      (measurable_const.prodMk (hA.prodMk ((hy d).prodMk hβ)))
  exact hIns.prodMk (measurable_fst.snd.prodMk ((sparseRootArmCoordinate s root).symm.measurable.comp
    ((hArm 0 _ measurable_snd.snd.fst).prodMk (hArm 1 _ measurable_snd.snd.snd))))

/-- The volume-weighted probability of any incident support-radius contact
in a centered, independent two-bridge proposal. -/
def sparseWholePeriodCenteredContactLoss [Subsingleton s.Active] (root : s.Active) (radius : ℝ)
    (D : Set (Torus b.side)) (e : s.SparseRootExterior root) : ℝ :=
  (staticProbeRootDirectProposal b D).real {p | (s.reconstruct
    (s.sparseWholePeriodDirectSample root e.1 e.2 (s.sparseWholePeriodCenteredEnd root e.1 0)
      (s.sparseWholePeriodCenteredEnd root e.1 1) p)).2 ∉ s.sparseWholePeriodLiveClear radius}

theorem measurable_sparseWholePeriodCenteredContactLoss [Subsingleton s.Active] (root : s.Active)
    (radius : ℝ) (D : Set (Torus b.side)) : Measurable (s.sparseWholePeriodCenteredContactLoss root radius D) := by
  let A := (fun p : s.SparseRootExterior root × (Torus b.side × (Bridge.Noise × Bridge.Noise)) ↦ (s.reconstruct
      (s.sparseWholePeriodDirectSample root p.1.1 p.1.2 (s.sparseWholePeriodCenteredEnd root p.1.1 0)
        (s.sparseWholePeriodCenteredEnd root p.1.1 1) p.2)).2) ⁻¹' (s.sparseWholePeriodLiveClear radius)ᶜ
  have hA : MeasurableSet A := (s.measurable_reconstruct.snd.comp
    (measurable_sparseWholePeriodCenteredSample_joint s root)) (s.measurableSet_sparseWholePeriodLiveClear radius).compl
  let _ : IsFiniteMeasure (staticProbeRootDirectProposal b D) := by
    unfold staticProbeRootDirectProposal
    infer_instance
  exact (measurable_measure_prodMk_left hA).ennreal_toReal

set_option maxHeartbeats 2100000 in
/-- The exact bounded whole-period comparison uses the geometric support
test only on incident pairs. It has a uniform inverse coarse-volume gain
after the sparse-field action and the centered contact loss. -/
theorem exists_sparseWholePeriodBoundedRootMass_replant_contact {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν c₀ c₁ : ℝ} (hν : ν < 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ c F : ℝ, 0 < c ∧ 0 ≤ F ∧
      ∀ {ι : Type*} [Fintype ι] {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
        [Subsingleton s.Active] [Fintype s.Exterior] (root : s.Active) (a : BoundedRepulsion)
        (sites : ι → Torus b.side) {r K R : ℝ},
      0 < r → r ≤ K → 4 * K < b.side.val → s.armDuration.val ≤ 4 * K ^ 2 →
      SparseTorusGrowth b.side sites r K C ν → 0 < R → c₀ * R ^ 2 ≤ s.armDuration.val →
      s.armDuration.val ≤ c₁ * R ^ 2 → s.armDuration.val + s.armDuration.val ≤ b.side.val ^ 2 →
      ∀ {ε : ℝ}, 0 ≤ ε → ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
      ∀ {M : ℝ}, (∀ x, |w x| ≤ M) →
      (∀ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r sites x) →
      ∀ (e : s.SparseRootExterior root) {D : Set (Torus b.side)}, MeasurableSet D →
      (∀ x ∈ D, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root e.1 d) x ≤ 4 * R) →
      ∀ (old : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞), (∀ p, old p ≤ 1) →
      let G := ENNReal.ofReal (c / R ^ 3) * ENNReal.ofReal (max 0 ((1 - F * ε) *
        (volume : Measure (Torus b.side)).real D - s.sparseWholePeriodCenteredContactLoss root a.range D e))
      let W (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
          (p : LabelledEndpoints b × WholePeriodPathArray b) :=
        sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * f p
      G * s.sparseWholePeriodRootMass root (.bounded a) (W old) e.1 e.2 ≤
        s.sparseWholePeriodRootMass root (.bounded a) (W (s.sparseWholePeriodRootIn root D)) e.1 e.2 := by
  obtain ⟨c, hc, hGain⟩ := exists_sparseWholePeriodRootMass_boundedReplant_coarseWidth hc₀ hc₁
  obtain ⟨F, hF, hSurvive⟩ := exists_sparseWholePeriodDirectSurvival_sparse_lower hC hν
  refine ⟨c, F, hc, hF, ?_⟩
  intro ι _ b k s _ _ root a sites r K R hr hrK hSide hTime hGrowth hR hLo hHi hRoom ε hε w hw hw₀ M hwM hSparse
    e D hD hNear old hOld G W
  have hP := hSurvive s root sites hr hrK hSide hTime hGrowth ε hε hw hw₀ M hwM hSparse a.range e.1 e.2 D
    (s.measurable_sparseWholePeriodCenteredEnd root e.1 0) (s.measurable_sparseWholePeriodCenteredEnd root e.1 1)
  refine hGain s root a hw hw₀ hR hLo hHi hRoom e.1 e.2 hD hNear old hOld _ (hP.trans ?_)
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro β
  exact s.sparseWholePeriodLiveWeight_support_le_bounded a w _

end
end BoseEinstein.OpenArmWholePeriodStitch
