import BoseEinstein.CanonicalTerminalColumnKineticTail
import BoseEinstein.CanonicalTerminalNeumannColumns
import BoseEinstein.LocalNeumannRectangleBasis

/-! # Complete Neumann finite-mode cutoffs for sharp-cut columns -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private cutNeumannOrigin measurePreserving_cutNeumannFlat finite_cutNeumannCell
  finite_cutNeumannInside finite_cutNeumannOutside from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

variable (b : Box) (S : Finset (Fin b.particles)) (o : Fin 3 → ℝ) {l : ℝ}

private def physicalCutNeumannFlattenL2 :
    Lp ℂ 2 (localNeumannRectangleMeasure (cutNeumannOrigin b S o) l) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (cutInsideMeasure b S (localHalfOpenCube o l)) := by
  let e := cutNeumannFlat b S
  let h := measurePreserving_cutNeumannFlat b S o l
  let g := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ e h
  refine LinearIsometryEquiv.ofSurjective g (fun x ↦ ?_)
  refine ⟨Lp.compMeasurePreserving e.symm (h.symm e) x, ?_⟩
  change ((Lp.compMeasurePreserving e h).comp (Lp.compMeasurePreserving e.symm (h.symm e))) x = x
  rw [← Lp.compMeasurePreserving_comp]
  have he : (e.symm : (LocalCubeDirection b S → ℝ) → LocalCubeInside b S) ∘ e = id := by
    funext z
    exact e.symm_apply_apply z
  simp only [he, Lp.compMeasurePreserving_id, AddMonoidHom.id_apply]

/-- The Neumann basis is a complete Hilbert basis on the sharp-cut inside
space with the same physical measure used by the spectator partial trace. -/
def physicalCutNeumannBasis (hl : 0 < l) :
    HilbertBasis (LocalCubeDirection b S → ℕ) ℂ (Lp ℂ 2 (cutInsideMeasure b S (localHalfOpenCube o l))) :=
  HilbertBasis.ofRepr ((physicalCutNeumannFlattenL2 b S o (l := l)).symm.trans
    (localNeumannRectangleHilbertBasis (cutNeumannOrigin b S o) hl).repr)

@[simp] theorem physicalCutNeumannBasis_apply (hl : 0 < l) (k : LocalCubeDirection b S → ℕ) :
    physicalCutNeumannBasis b S o hl k = physicalCutNeumannMode b S o l k := by
  let A := localNeumannRectangleHilbertBasis (cutNeumannOrigin b S o) hl
  let e := physicalCutNeumannFlattenL2 b S o (l := l)
  calc
    _ = (physicalCutNeumannBasis b S o hl).repr.symm (lp.single 2 k 1) :=
      ((physicalCutNeumannBasis b S o hl).repr_symm_single k).symm
    _ = e (A.repr.symm (lp.single 2 k 1)) := rfl
    _ = e (localNeumannRectangleModeL2 (cutNeumannOrigin b S o) l k) := by
      rw [A.repr_symm_single]
      exact congrArg e (localNeumannRectangleHilbertBasis_apply _ hl k)
    _ = _ := rfl

/-- The retained finite-dimensional modes have coordinate frequencies at
most `N` in every retained Cartesian direction. -/
def physicalCutNeumannWindow (N : ℕ) : Finset (LocalCubeDirection b S → ℕ) :=
  Finset.Iic fun _ ↦ N

private theorem physicalCutNeumannWindow_threshold (hl : 0 < l) (N : ℕ)
    (k : LocalCubeDirection b S → ℕ) (hk : k ∉ physicalCutNeumannWindow b S N) :
    (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 ≤ physicalCutNeumannEnergy b S l k := by
  simp only [physicalCutNeumannWindow, Finset.mem_Iic, Pi.le_def, not_forall, not_le] at hk
  obtain ⟨p, hp⟩ := hk
  have hn : ((N + 1 : ℕ) : ℝ) ≤ (k p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hp
  have hω := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn Real.pi_pos.le) hl.le
  have hω₀ : 0 ≤ Real.pi * ((N + 1 : ℕ) : ℝ) / l := by positivity
  exact (pow_le_pow_left₀ hω₀ hω 2).trans
    (Finset.single_le_sum (f := fun p : LocalCubeDirection b S ↦ (Real.pi * (k p : ℝ) / l) ^ 2)
      (fun p _ ↦ sq_nonneg _) (Finset.mem_univ p))

set_option maxHeartbeats 750000 in
/-- Actual sharp-cut columns lose at most the localized kinetic budget divided
by the first omitted Neumann frequency squared. The finite-dimensional cutoff
depends only on the inside particle count, side length, and frequency window. -/
theorem physicalCutNeumann_omittedMass_le (hl : 0 < l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val)
    {J : Type*} (B : HilbertBasis J ℂ (Lp ℂ 2 (cutOutsideMeasure b S (localHalfOpenCube o l))))
    (N : ℕ) {v : Interaction} {u : Jet b} (hu : u ∈ formDomain b v) :
    let C := physicalCutColumn b S (measurableSet_localHalfOpenCube o l) hSub B u
    (∑' j, ‖C j - ∑ k ∈ physicalCutNeumannWindow b S N,
      ⟪physicalCutNeumannMode b S o l k, C j⟫_ℂ • physicalCutNeumannMode b S o l k‖ ^ 2) ≤
      (∑ p : LocalCubeDirection b S,
        ‖(localCubeCutRestrictJet b S (measurableSet_localHalfOpenCube o l) hSub u).2 p‖ ^ 2) /
        (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 := by
  dsimp only
  have hM : 0 < (Real.pi * ((N + 1 : ℕ) : ℝ) / l) ^ 2 := by positivity
  have h := physicalCutColumn_omittedMass_le b S (measurableSet_localHalfOpenCube o l) hSub
    (physicalCutNeumannBasis b S o hl) B (physicalCutNeumannWindow b S N)
    (physicalCutNeumannEnergy b S l) hM (physicalCutNeumannWindow_threshold b S hl N)
    (fun D f hf ↦ by
      simp only [physicalCutNeumannBasis_apply]
      exact physicalCutNeumann_kineticBessel b S o hl D f (hf.of_le (by simp))) hu
  simpa only [physicalCutNeumannBasis_apply] using h

end
end BoseEinstein
