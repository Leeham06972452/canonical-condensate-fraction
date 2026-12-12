import BoseEinstein.SparseProbeBoundedQuarterBudget
import BoseEinstein.StaticProbeRootContactUnion
import BoseEinstein.SparseProbeWarmActualBinMajorant
import BoseEinstein.SparseProbeQuarterSubperiodSuffixLaw
import BoseEinstein.SparseProbeWarmUnitAnchorCover

/-! The actual centered replant and frozen bath on the cold subperiod arms. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

open private rootLiveArmCoordinate rootDirectLift from BoseEinstein.StaticProbeRootDirectWindings
open private measurable_staticProbeRootAnchor from BoseEinstein.SparseProbeSurvivingProposals

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- One of the two independently drawn physical centered replant paths. -/
def sparseProbeColdQuarterCenteredPath (b : Box) (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2)
    (x : Torus b.side) (β : Bridge.Noise) : ConfigurationPath 1 b.side :=
  openArmPinnedSamplePath b.side t
    (localTorusPositionLift b.side (staticProbeRootAnchor b τ σ root e.1.1 d),
      staticProbeRootCenteredEnd b τ σ root e d x, β)

theorem measurable_sparseProbeColdQuarterCenteredPath (b : Box) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (d : Fin 2) :
    Measurable (fun p : SubperiodFrozenMarkExterior b (Frozen root) × (Torus b.side × Bridge.Noise) ↦
      sparseProbeColdQuarterCenteredPath b t τ σ root p.1 d p.2.1 p.2.2) := by
  have hA : Measurable (fun p : SubperiodFrozenMarkExterior b (Frozen root) × (Torus b.side × Bridge.Noise) ↦
      localTorusPositionLift b.side (staticProbeRootAnchor b τ σ root p.1.1.1 d)) :=
    (measurePreserving_localTorusPositionLift b.side).measurable.comp
      ((measurable_staticProbeRootAnchor b τ σ root d).comp measurable_fst)
  refine (measurable_openArmPinnedSamplePath b.side t).comp (hA.prodMk ?_)
  exact ((measurable_staticProbeRootCenteredEnd_joint b τ σ root d).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    measurable_snd.snd

/-- The selected winding path is unchanged when both pins are expressed
in the same coarse Euclidean chart. -/
theorem sparseProbeColdQuarterCenteredPath_chart (b : Box) (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2)
    (x : Torus b.side) (β : Bridge.Noise) (origin : Point) {H : ℝ} (hSide : 6 * H < b.side.val)
    (hAnchor : ∀ k, dist (localTorusPositionProject b.side origin k)
      (staticProbeRootAnchor b τ σ root e.1.1 d k) ≤ 3 * H / 2)
    (hx : ∀ k, dist (localTorusPositionProject b.side origin k) (x k) ≤ 3 * H / 2) :
    sparseProbeColdQuarterCenteredPath b t τ σ root e d x β = openArmPinnedSamplePath b.side t
      (sparseProbeCoarseLift b.side origin (staticProbeRootAnchor b τ σ root e.1.1 d),
        sparseProbeCoarseLift b.side origin x, β) := by
  unfold sparseProbeColdQuarterCenteredPath staticProbeRootCenteredEnd
  exact sparseProbe_openArmPinnedSamplePath_centeredChart b.side t _ x _ _ β
    (sparseProbeCoarseLift_project b.side origin _) (sparseProbeCoarseLift_project b.side origin x)
    (sparseProbeCoarseLift_pair_sub_abs_lt_halfSide b.side origin hSide _ x hAnchor hx)

/-- The old frozen trajectories are indexed by their original mark labels
other than the replaced root. -/
def sparseProbeColdQuarterFrozenPath (b : Box) (t : ℝ) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (j : Frozen root) :
    ConfigurationPath 1 b.side := openArmPinnedSamplePath b.side t (e.2 ⟨(j, d), j.property⟩).2

theorem measurable_sparseProbeColdQuarterFrozenPath (b : Box) (t : ℝ) (root : Fin b.particles)
    (d : Fin 2) (j : Frozen root) : Measurable (fun e ↦ sparseProbeColdQuarterFrozenPath b t root e d j) :=
  (measurable_openArmPinnedSamplePath b.side t).comp
    (((measurable_pi_apply (⟨(j, d), j.property⟩ : FrozenArm (Frozen root))).comp measurable_snd).snd)

/-- The frozen path agrees with the corresponding trajectory in the
same actual incoming half array, before selecting a new root. -/
theorem sparseProbeColdQuarterFrozenPath_split (b : Box) (t : ℝ) (root : Fin b.particles)
    (p : CanonicalSubperiodArmArray b) (d : Fin 2) (j : Frozen root) :
    sparseProbeColdQuarterFrozenPath b t root (splitTiltedSubperiodArms b (Frozen root) p).1.1 d j =
      onePathAt j.val (sparseProbeQuarterSubperiodIncomingPath b t d p) := rfl

private theorem sparseProbeColdQuarterCenteredPath_direct (b : Box) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (d : Fin 2) (x : Torus b.side) (β : Bridge.Noise × Bridge.Noise) :
    openArmPinnedSamplePath b.side t ((staticProbeRootDirectSample b τ σ root e
      (staticProbeRootCenteredEnd b τ σ root e 0 x) (staticProbeRootCenteredEnd b τ σ root e 1 x) β)
        (subperiodRootArmEquiv b root d)).2 =
      sparseProbeColdQuarterCenteredPath b t τ σ root e d x (if d = 0 then β.1 else β.2) := by
  fin_cases d <;> simp [sparseProbeColdQuarterCenteredPath, staticProbeRootDirectSample, rootLiveArmCoordinate,
    rootDirectLift, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

end
end BoseEinstein
