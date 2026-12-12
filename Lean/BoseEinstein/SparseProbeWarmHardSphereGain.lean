import BoseEinstein.SparseProbeWarmSurvivalBathDrift
import BoseEinstein.SparseProbeWarmIntegratedBathUnion
import BoseEinstein.SparseProbeWholePeriodBoundedContactGain

/-! Convert the exact exterior-measurable warm bath loss into the
hard-sphere local replant gain. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion
open private measurable_sparseWholePeriodCenteredSample_joint from BoseEinstein.SparseProbeWholePeriodBoundedContactGain

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The volume-weighted bath failure mass depends only on the
unchanged exterior. -/
def sparseWholePeriodCenteredBathLoss [Subsingleton s.Active] (root : s.Active) (R : ℝ)
    (D : Set (Torus b.side)) (e : s.SparseRootExterior root) : ℝ≥0∞ :=
  staticProbeRootDirectProposal b D {p | s.sparseWholePeriodDirectSample root e.1 e.2 (s.sparseWholePeriodCenteredEnd root e.1 0)
    (s.sparseWholePeriodCenteredEnd root e.1 1) p ∈ s.sparseWholePeriodBathBad R}

theorem measurable_sparseWholePeriodCenteredBathLoss [Subsingleton s.Active] (root : s.Active) (R : ℝ)
    (D : Set (Torus b.side)) : Measurable (s.sparseWholePeriodCenteredBathLoss root R D) := by
  let A := (fun p : s.SparseRootExterior root × (Torus b.side × (Bridge.Noise × Bridge.Noise)) ↦
    s.sparseWholePeriodDirectSample root p.1.1 p.1.2 (s.sparseWholePeriodCenteredEnd root p.1.1 0)
      (s.sparseWholePeriodCenteredEnd root p.1.1 1) p.2) ⁻¹' s.sparseWholePeriodBathBad R
  have hA : MeasurableSet A := (measurable_sparseWholePeriodCenteredSample_joint s root)
    (s.measurableSet_sparseWholePeriodBathBad R)
  let _ : IsFiniteMeasure (staticProbeRootDirectProposal b D) := by unfold staticProbeRootDirectProposal; infer_instance
  exact measurable_measure_prodMk_left hA

set_option maxHeartbeats 2500000 in
/-- The exact hard-sphere local comparison has its inverse coarse
volume gain after field, microscopic self, winding, and bath losses. -/
theorem exists_sparseWholePeriodHardSphereRootMass_replant_bath {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν t₀ R₀ : ℝ} (hν : ν < 1) (ht₀ : 0 < t₀) (hR₀ : 0 ≤ R₀) :
    ∃ B J : ℝ, 0 ≤ B ∧ 0 ≤ J ∧ ∀ {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ → ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type*} [Fintype ι] {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
      [Subsingleton s.Active] [Fintype s.Exterior] (root : s.Active) (a : SideLength)
      (sites : ι → Torus b.side) {r K H : ℝ},
    0 < r → r ≤ K → 4 * K < b.side.val → t₀ ≤ s.halfTime.val → s.armDuration.val ≤ 4 * K ^ 2 →
    SparseTorusGrowth b.side sites r K C ν → 0 < H → c₀ * H ^ 2 ≤ s.armDuration.val →
    s.armDuration.val ≤ c₁ * H ^ 2 → s.armDuration.val + s.armDuration.val ≤ b.side.val ^ 2 →
    ∀ {ε : ℝ}, 0 ≤ ε → ∀ {w : Torus b.side → ℝ}, Measurable w → (∀ x, 0 ≤ w x) →
    ∀ {M : ℝ}, (∀ x, |w x| ≤ M) →
    (∀ x, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r sites x) →
    ∀ (e : s.SparseRootExterior root) {D : Set (Torus b.side)}, MeasurableSet D →
    (∀ x ∈ D, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root e.1 d) x ≤ 4 * H) →
    ∀ {G u : ℝ}, 0 ≤ G → G * Real.sqrt (2 * s.armDuration.val) ≤ s.armDuration.val →
    (∀ x ∈ D, ∀ d, torusDistance b.side (s.sparseWholePeriodAnchor root e.1 (sparseRootArmIndex s root d).2) x ≤
      (G / 2) * Real.sqrt (2 * s.armDuration.val)) →
    0 < u → u ≤ 1 → a.val ≤ R₀ * u → 4 * u ^ 2 ≤ s.halfTime.val →
    ∀ (old : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞), (∀ p, old p ≤ 1) →
    let m := sparseWarmPhysicalMeshSize u s.halfTime.val
    let T := (((m * (Fintype.card (SparseWarmPiece s)) ^ 2 : ℕ) : ℝ≥0∞) *
      sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * s.armDuration.val)) G).toReal
    let gain := ENNReal.ofReal (c / H ^ 3) * ENNReal.ofReal (max 0 (((1 - B * ε) - (J * u * s.armDuration.val + T)) *
      (volume : Measure (Torus b.side)).real D - (s.sparseWholePeriodCenteredBathLoss root a.val D e).toReal))
    let W (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
        (p : LabelledEndpoints b × WholePeriodPathArray b) := sparseWholePeriodFieldWeight b s.halfTime.val w p.2 * f p
    gain * s.sparseWholePeriodRootMass root (.hardSphere a) (W old) e.1 e.2 ≤
      s.sparseWholePeriodRootMass root (.hardSphere a) (W (s.sparseWholePeriodRootIn root D)) e.1 e.2 := by
  obtain ⟨B, J, hB, hJ, hSurvive⟩ := exists_sparseWholePeriodDirectSurvival_sparse_lower_bathOnly_of_pinSpeed hC hν ht₀ hR₀
  refine ⟨B, J, hB, hJ, ?_⟩
  intro c₀ c₁ hc₀ hc₁
  obtain ⟨c, hc, hGain⟩ := exists_sparseWholePeriodRootMass_replant_coarseWidth hc₀ hc₁
  refine ⟨c, hc, ?_⟩
  intro ι _ b k s _ _ root a sites r K H hr hrK hSide ht hTime hGrowth hH hLo hHi hRoom ε hε w hw hw₀ M hM hSparse
    e D hD hNear G u hG hSpeed hPins hu hu₁ hRadius hMesh old hOld m T gain W
  have hSurvival := hSurvive s root sites hr hrK hSide hTime hGrowth ε hε hw hw₀ M hM hSparse e.1 e.2 hD ht
    hG hSpeed hPins hu hu₁ a.property.le hRadius hMesh
  exact hGain s root a hw hw₀ hH hLo hHi hRoom e.1 e.2 hD hNear old hOld _ hSurvival

end
end BoseEinstein.OpenArmWholePeriodStitch
