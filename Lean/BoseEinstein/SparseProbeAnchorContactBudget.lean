import BoseEinstein.SparseProbeAnchorCongestion
import BoseEinstein.SparseProbeBathContact
import BoseEinstein.SparseProbeWholePeriodClock

/-! Cell congestion bounds the total contact loss for bath-dependent root proposals. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

variable {ι X C : Type*} [Fintype ι]

private abbrev BathPath (L : SideLength) := ConfigurationPath 1 L

/-- The retained labels whose two anchors pass and whose designated
anchor belongs to the cell used by the proposal majorant. -/
def sparseProbeRetainedAnchorCell (R : Finset ι) (cut : Fin 2 → ι → X)
    (label : Fin 2 → Equiv.Perm ι) (cell : C → Set X) (near : Set (X × X)) (M : ℕ)
    (d : Fin 2) (c : C) : Finset ι :=
  (sparseProbeGoodRoots R cut label cell near M).filter (fun i ↦ cut d (label d i) ∈ cell c)

/-- Sum the possibly bath-dependent proposal laws in a cell. One common
majorant suffices, multiplied by the physical maximum number of anchors. -/
theorem sparseProbeRetainedAnchorCell_sum_measure_le {Ω : Type*} [MeasurableSpace Ω]
    (R : Finset ι) (cut : Fin 2 → ι → X) (label : Fin 2 → Equiv.Perm ι) (cell : C → Set X)
    (near : Set (X × X)) (M : ℕ) (d : Fin 2) (c : C)
    (proposal : ι → Measure Ω) (ρ : Measure Ω)
    (hDom : ∀ i ∈ sparseProbeRetainedAnchorCell R cut label cell near M d c, proposal i ≤ ρ) :
    (∑ i ∈ sparseProbeRetainedAnchorCell R cut label cell near M d c, proposal i) ≤ (M : ℝ≥0∞) • ρ := by
  let A := sparseProbeRetainedAnchorCell R cut label cell near M d c
  apply Measure.le_iff.mpr
  intro U _
  rw [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ _i ∈ A, ρ U := Finset.sum_le_sum fun i hi ↦ hDom i hi U
    _ = (A.card : ℝ≥0∞) * ρ U := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_sparseProbeGoodRoots_anchorCell_le R cut label cell near M d c) zero_le

/-- The warm replant anchor labels on the unchanged midpoint configuration.
The first side is incoming, and the second side is outgoing. -/
def sparseProbeWarmAnchorLabel (b : Box) (k : ℕ) (d : Fin 2) (p : CanonicalLoopSample b) :
    Equiv.Perm (Fin b.particles) :=
  let α := wholePeriodCenteredStart p.1 k
  if d = 0 then α else (p.1 ^ halfPieces k) * α

/-- The long replacement uses actual old particles at the midpoint cut. -/
theorem sparseWholePeriodAnchor_eq_warmAnchorLabel (b : Box) (T : Temperature) (k : ℕ)
    (p : CanonicalLoopSample b) (root : Fin b.particles) (hLong : halfPieces k < rootedCycleLength p.1 root)
    (d : Fin 2) :
    let s := sparseWholePeriodStitch b T k p.1 root hLong
    let i := sparseWholePeriodActiveRoot b T k p.1 root hLong
    s.sparseWholePeriodAnchor i (s.splitRootExposed i (s.vertexRecords p.2.1).2).2 (d = 0) =
      p.2.1.1 (sparseProbeWarmAnchorLabel b k d p root) := by
  intro s i
  rw [s.sparseWholePeriodAnchor_eq_midpoint]
  fin_cases d
  · rfl
  · rfl

set_option maxHeartbeats 1200000 in
/-- The real anchor-filtered warm ensemble in one cell is bounded by its
common proposal majorant, without conditioning on the old anchors. -/
theorem sparseProbe_warmCellContact_le (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (q : ℝ≥0∞) (branch : Bool) (a d : Time) (R : ℝ)
    [SFinite (canonicalStaticFieldTiltedLaw b v T w (-1))]
    (k : ℕ) (roots : CanonicalLoopSample b → Finset (Fin b.particles)) (side : Fin 2)
    (cell : C → Set (Torus b.side)) (near : Set (Torus b.side × Torus b.side)) (M : ℕ) (c : C)
    (proposal : CanonicalLoopSample b → Fin b.particles → Measure (BathPath b.side))
    (ρ : Measure (BathPath b.side)) [SFinite ρ]
    (hDom : ∀ p i, i ∈ sparseProbeRetainedAnchorCell (roots p) (fun _ ↦ p.2.1.1)
      (fun d ↦ sparseProbeWarmAnchorLabel b k d p) cell near M side c → proposal p i ≤ ρ) :
    let A (p : CanonicalLoopSample b) := sparseProbeRetainedAnchorCell (roots p) (fun _ ↦ p.2.1.1)
      (fun d ↦ sparseProbeWarmAnchorLabel b k d p) cell near M side c
    (q * ∫⁻ p, ∑ i ∈ A p, ∫⁻ γ, (∑ j : Fin b.particles,
        (sparseProbeBinContact b.side R).indicator 1 (γ, sparseProbeBathBin b T branch a d j p))
      ∂proposal p i ∂canonicalStaticFieldTiltedLaw b v T w (-1)) ≤
      (M : ℝ≥0∞) * sparseProbeBinContactExpectation b.side R ρ (sparseProbeBathIntensity b v T w q branch a d) := by
  intro A
  let P (p : CanonicalLoopSample b) := ∑ i ∈ A p, proposal p i
  have hP (p : CanonicalLoopSample b) : P p ≤ (M : ℝ≥0∞) • ρ :=
    sparseProbeRetainedAnchorCell_sum_measure_le (roots p) (fun _ ↦ p.2.1.1)
      (fun d ↦ sparseProbeWarmAnchorLabel b k d p) cell near M side c (proposal p) ρ (hDom p)
  have h := sparseProbe_correlatedBinContact_le b v T w q branch a d R ρ P (M : ℝ≥0∞) hP
  simp only [P, lintegral_finsetSum_measure] at h
  exact h

end
end BoseEinstein
