import BoseEinstein.PinnedBridgeSupport
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compact families of pinned bridge targets
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

/-- Uniformly bounded pinned paths with a common modulus lie in a compact
family of pinned paths. -/
theorem exists_compact_pinnedPathFamily (A : Set C(Time, ℝ)) {R : ℝ}
    (hBound : ∀ g ∈ A, ∀ t, |g t| ≤ R)
    (hPin : ∀ g ∈ A, g 0 = 0 ∧ g 1 = 0)
    (hMod : ∀ ε > 0, ∃ δ > 0, ∀ g ∈ A, ∀ s t, dist s t < δ → dist (g s) (g t) < ε) :
    ∃ K : Set C(Time, ℝ), IsCompact K ∧ A ⊆ K ∧ ∀ g ∈ K, g 0 = 0 ∧ g 1 = 0 := by
  let E := (ContinuousMap.isometryEquivBoundedOfCompact Time ℝ).toHomeomorph
  let B : Set (BoundedContinuousFunction Time ℝ) := E '' A
  have hRange (f : BoundedContinuousFunction Time ℝ) (t : Time) (hf : f ∈ B) : f t ∈ Icc (-R) R := by
    obtain ⟨g, hg, he⟩ := hf
    rw [← he]
    change -R ≤ g t ∧ g t ≤ R
    exact abs_le.mp (hBound g hg t)
  have hEqui : Equicontinuous ((↑) : B → Time → ℝ) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hMod ε hε
    refine ⟨δ, hδ, fun s hst f ↦ ?_⟩
    obtain ⟨g, hg, he⟩ := f.property
    rw [← he]
    change dist (g t) (g s) < ε
    exact hδ' g hg t s (by rwa [dist_comm])
  have hCompact := BoundedContinuousFunction.arzela_ascoli (Icc (-R) R) isCompact_Icc B hRange hEqui
  let P : Set (BoundedContinuousFunction Time ℝ) := {f | E.symm f 0 = 0 ∧ E.symm f 1 = 0}
  have hClosed : IsClosed P :=
    (isClosed_eq ((continuous_eval_const (0 : Time)).comp E.symm.continuous) continuous_const).inter
      (isClosed_eq ((continuous_eval_const (1 : Time)).comp E.symm.continuous) continuous_const)
  have hBP : B ⊆ P := by
    rintro _ ⟨g, hg, rfl⟩
    change E.symm (E g) 0 = 0 ∧ E.symm (E g) 1 = 0
    rw [E.symm_apply_apply]
    exact hPin g hg
  refine ⟨E.symm '' closure B, hCompact.image E.symm.continuous, ?_, ?_⟩
  · intro g hg
    exact ⟨E g, subset_closure ⟨g, hg, rfl⟩, E.symm_apply_apply g⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact closure_minimal hBP hClosed hf

/-- A common bound and modulus give a positive uniform probability for
each coordinate to stay in its prescribed pinned tube. -/
theorem exists_coordinateBridge_tube_lower_of_common_modulus (A : Set C(Time, ℝ)) {R : ℝ}
    (hBound : ∀ g ∈ A, ∀ t, |g t| ≤ R)
    (hPin : ∀ g ∈ A, g 0 = 0 ∧ g 1 = 0)
    (hMod : ∀ ε > 0, ∃ δ > 0, ∀ g ∈ A, ∀ s t, dist s t < δ → dist (g s) (g t) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∀ (N : ℕ) (g : CoordinatePaths N), (∀ j, g j ∈ A) →
      p ^ (3 * N) ≤ coordinateBridge N (univ.pi (fun j ↦ Metric.ball (g j) ε)) := by
  obtain ⟨K, hK, hAK, hPK⟩ := exists_compact_pinnedPathFamily A hBound hPin hMod
  obtain ⟨p, hp, hp₁, hTube⟩ := exists_uniform_coordinateBridge_ball_lower K hK hPK hε
  exact ⟨p, hp, hp₁, fun N g hG ↦ hTube N g (fun j ↦ hAK (hG j))⟩

end BoseEinstein
