import BoseEinstein.SparseProbeWarmCrossArmPhysicalBound

/-! Separate the two sources of rejected warm proposals on the actual
reconstructed paths, and bound the self term by the finite phase mesh. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseWarmPieceSlot SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Simultaneous contact of a modified arm piece against an unchanged
physical exterior entry in the reconstructed trajectory. -/
def sparseWholePeriodBathBad (r : ℝ) : Set s.PriorSample :=
  {p | ∃ q w : Bool × Fin b.particles, q.1 = w.1 ∧ q ∉ s.Exterior ∧ w ∈ s.Exterior ∧
    ∃ t : Time, torusDistance b.side ((s.reconstruct p).2 q t 0) ((s.reconstruct p).2 w t 0) ≤ r}

theorem not_mem_sparseWholePeriodLiveClear_iff (r : ℝ) (p : s.PriorSample) :
    (s.reconstruct p).2 ∉ s.sparseWholePeriodLiveClear r ↔
      p ∈ s.sparseWholePeriodSelfBad r ∪ s.sparseWholePeriodBathBad r := by
  classical
  change (¬ ∀ q w : Bool × Fin b.particles, q.1 = w.1 → q ≠ w →
    (q ∉ s.Exterior ∨ w ∉ s.Exterior) → ∀ t : Time,
      r < torusDistance b.side ((s.reconstruct p).2 q t 0) ((s.reconstruct p).2 w t 0)) ↔ _
  push Not
  constructor
  · rintro ⟨q, w, hPhase, hDiff, hLive, t, hHit⟩
    rcases hLive with hq | hw
    · by_cases hw : w ∈ s.Exterior
      · exact Or.inr ⟨q, w, hPhase, hq, hw, t, hHit⟩
      · exact Or.inl ⟨q, w, hPhase, hDiff, hq, hw, t, hHit⟩
    · by_cases hq : q ∈ s.Exterior
      · exact Or.inr ⟨w, q, hPhase.symm, hw, hq, t, by rwa [BoseEinstein.torusDistance_comm]⟩
      · exact Or.inl ⟨q, w, hPhase, hDiff, hq, hw, t, hHit⟩
  · rintro (⟨q, w, hPhase, hDiff, hq, _, t, hHit⟩ | ⟨q, w, hPhase, hq, hw, t, hHit⟩)
    · exact ⟨q, w, hPhase, hDiff, Or.inl hq, t, hHit⟩
    · exact ⟨q, w, hPhase, fun h ↦ hq (h ▸ hw), Or.inl hq, t, hHit⟩

set_option maxHeartbeats 1000000 in
/-- The finite sum of all true equal-phase bin bounds controls rejection
from live-to-live contact in the actual direct proposal. -/
theorem sparseWholePeriodDirectSelfBad_le_binSum [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (x : Torus b.side)
    (y : Fin 2 → Point) (r : ℝ) {m : ℕ} (hm : 0 < m)
    (B : SparseWarmPiece s → SparseWarmPiece s → ℝ≥0∞)
    (hBin : ∀ (a c : SparseWarmPiece s), (sparseWarmPieceSlot s root a).1 = (sparseWarmPieceSlot s root c).1 →
      a ≠ c → ∀ j : Fin m, (Bridge.law.prod Bridge.law) (s.sparseWarmBinHit root z y a c j r) ≤ B a c) :
    (Bridge.law.prod Bridge.law) {β | s.sparseWholePeriodDirectSample root z ξ
      (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodSelfBad r} ≤
      (m : ℝ≥0∞) * ∑ a : SparseWarmPiece s, ∑ c : SparseWarmPiece s,
        if (sparseWarmPieceSlot s root a).1 = (sparseWarmPieceSlot s root c).1 ∧ a ≠ c then B a c else 0 := by
  classical
  let μ := Bridge.law.prod Bridge.law
  let A (a c : SparseWarmPiece s) (j : Fin m) :=
    if (sparseWarmPieceSlot s root a).1 = (sparseWarmPieceSlot s root c).1 ∧ a ≠ c
    then s.sparseWarmBinHit root z y a c j r else ∅
  have hEval (a c : SparseWarmPiece s) (j : Fin m)
      (h : (sparseWarmPieceSlot s root a).1 = (sparseWarmPieceSlot s root c).1 ∧ a ≠ c) :
      A a c j = s.sparseWarmBinHit root z y a c j r := by
    unfold A
    exact ite_eq_left h
  have hEmpty (a c : SparseWarmPiece s) (j : Fin m)
      (h : ¬((sparseWarmPieceSlot s root a).1 = (sparseWarmPieceSlot s root c).1 ∧ a ≠ c)) :
      A a c j = ∅ := by
    unfold A
    exact ite_eq_right h
  have hUnion : {β | s.sparseWholePeriodDirectSample root z ξ
      (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β) ∈ s.sparseWholePeriodSelfBad r} =
      ⋃ a, ⋃ c, ⋃ j, A a c j := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [s.sparseWholePeriodDirectSelfBad_iff_exists_bin root z ξ x y β r hm]
    constructor
    · rintro ⟨a, c, hPhase, hDiff, j, q, hq⟩
      refine ⟨a, c, j, ?_⟩
      rw [hEval a c j ⟨hPhase, hDiff⟩]
      exact ⟨q, hq⟩
    · rintro ⟨a, c, j, h⟩
      by_cases hPair : (sparseWarmPieceSlot s root a).1 = (sparseWarmPieceSlot s root c).1 ∧ a ≠ c
      · rw [hEval a c j hPair] at h
        exact ⟨a, c, hPair.1, hPair.2, j, h⟩
      · rw [hEmpty a c j hPair] at h
        exact (Set.notMem_empty β h).elim
  rw [hUnion]
  calc
    _ ≤ ∑ a, ∑ c, ∑ j, μ (A a c j) := (measure_iUnion_fintype_le μ _).trans <|
      Finset.sum_le_sum fun a _ ↦ (measure_iUnion_fintype_le μ _).trans <|
        Finset.sum_le_sum fun c _ ↦ measure_iUnion_fintype_le μ _
    _ ≤ ∑ a, ∑ c, ∑ _j : Fin m,
        if (sparseWarmPieceSlot s root a).1 = (sparseWarmPieceSlot s root c).1 ∧ a ≠ c then B a c else 0 := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hPair : (sparseWarmPieceSlot s root a).1 = (sparseWarmPieceSlot s root c).1 ∧ a ≠ c
      · rw [hEval a c j hPair, ite_eq_left hPair]
        exact hBin a c hPair.1 hPair.2 j
      · rw [hEmpty a c j hPair, ite_eq_right hPair, measure_empty]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

end
end BoseEinstein.OpenArmWholePeriodStitch
