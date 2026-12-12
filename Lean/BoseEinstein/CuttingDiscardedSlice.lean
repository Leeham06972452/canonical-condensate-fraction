import BoseEinstein.CuttingRetainedDerivative

/-!
# Kinetic form of the discarded slices

With the retained positions fixed, the discarded slice is smooth on
its torus and preserves the allowed support. Its derivative in each
discarded coordinate is the corresponding derivative of the cut wave.
-/

namespace BoseEinstein

open Set MeasureTheory

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem mergeCutCoordinates_swap {N n m : ℕ} (e : Fin N ≃ Fin n ⊕ Fin m)
    (X : Fin n → Fin 3 → ℝ) (Y : Fin m → Fin 3 → ℝ) :
    mergeCutCoordinates (e.trans (Equiv.sumComm _ _)) Y X = mergeCutCoordinates e X Y := by
  funext i
  rcases h : e i with j | j <;> simp [mergeCutCoordinates, Equiv.trans_apply, h, Equiv.sumComm]

private theorem mergeCutCoordinates_add_direction_right {N n m : ℕ} (e : Fin N ≃ Fin n ⊕ Fin m)
    (X : Fin n → Fin 3 → ℝ) (Y : Fin m → Fin 3 → ℝ) (p : Fin m × Fin 3) (t : ℝ) :
    mergeCutCoordinates e X (Y + t • cellDirection p) =
      mergeCutCoordinates e X Y + t • cellDirection (e.symm (Sum.inr p.1), p.2) := by
  have h := mergeCutCoordinates_add_direction_left (e.trans (Equiv.sumComm _ _)) Y X p t
  rw [mergeCutCoordinates_swap, mergeCutCoordinates_swap] at h
  exact h

private theorem continuous_splitCut_right (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) (X : Configuration ⟨n, b.side⟩) :
    Continuous (fun Y : Configuration ⟨m, b.side⟩ ↦ (splitPi e.symm).symm (X, Y)) := by
  apply continuous_pi
  intro i
  simp_rw [splitCut_symm_apply]
  rcases h : e i with j | j
  · simp only [Sum.elim_inl]
    exact continuous_const
  · simp only [Sum.elim_inr]
    exact continuous_apply j

private theorem allowed_right_of_splitCut (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) (X : Configuration ⟨n, b.side⟩) (Y : Configuration ⟨m, b.side⟩)
    (hXY : (splitPi e.symm).symm (X, Y) ∈ v.allowed b) : Y ∈ v.allowed ⟨m, b.side⟩ := by
  cases v with
  | bounded r => exact mem_univ Y
  | hardSphere a =>
    apply (mem_hardSphereDomain_iff_ne ⟨m, b.side⟩ a.val Y).2
    intro i j hij
    have hNe : e.symm (Sum.inr i) ≠ e.symm (Sum.inr j) :=
      fun h ↦ hij (Sum.inr.inj (e.symm.injective h))
    have h := (mem_hardSphereDomain_iff_ne b a.val _).1 hXY _ _ hNe
    simpa only [splitCut_symm_apply, Equiv.apply_symm_apply, Sum.elim_inr] using h

set_option maxHeartbeats 600000 in
/-- The right slice of a smooth cut wave as a test on the discarded
particles' torus. -/
def cuttingDiscardedSmoothTest (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (X : Configuration ⟨n, b.side⟩) : SmoothTest ⟨m, b.side⟩ v := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let X' := liftConfiguration A X
  let c := cuttingSmoothTest b v hw f (cuttingAssignment e)
  let j (Y : Configuration D) : Configuration b := (splitPi e.symm).symm (X, Y)
  refine SmoothTest.ofContDiff D v (c.toFun ∘ j) ?_ ?_
  · have hEq (Y : LiftedConfiguration D) :
        c.toFun (j (projectConfiguration D Y)) =
          c.toFun (projectConfiguration b (mergeCutCoordinates e X' Y)) := by
      rw [project_mergeCutCoordinates, show projectConfiguration A X' = X from project_liftConfiguration A X]
    change ContDiff ℝ smoothOrder (fun Y : LiftedConfiguration D ↦ c.toFun (j (projectConfiguration D Y)))
    simp_rw [hEq]
    have h : ContDiff ℝ smoothOrder (fun Y : LiftedConfiguration D ↦ mergeCutCoordinates e X' Y) := by
      simpa only [mergeCutCoordinates_swap] using contDiff_mergeCutCoordinates (e.trans (Equiv.sumComm _ _)) X'
    exact c.smooth.comp h
  · have hj : Continuous j := continuous_splitCut_right b e X
    have hS : tsupport (c.toFun ∘ j) ⊆ j ⁻¹' tsupport c.toFun :=
      closure_minimal (fun Y hY ↦ subset_closure hY) (isClosed_tsupport _ |>.preimage hj)
    intro Y hY
    exact allowed_right_of_splitCut b v e X Y (c.support_allowed (hS hY))

theorem cuttingProductWave_right_slice (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (X : Configuration ⟨n, b.side⟩) (Y : Configuration ⟨m, b.side⟩) :
    cuttingProductWave b v e hw f (X, Y) = (cuttingDiscardedSmoothTest b v e hw f X).toFun Y := rfl

set_option maxHeartbeats 750000 in
theorem coordinateDerivative_cuttingDiscardedSmoothTest (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (X : Configuration ⟨n, b.side⟩) (Y : Configuration ⟨m, b.side⟩) (p : Direction ⟨m, b.side⟩) :
    coordinateDerivative ⟨m, b.side⟩ (cuttingDiscardedSmoothTest b v e hw f X).toFun p Y =
      coordinateDerivative b (cuttingSmoothTest b v hw f (cuttingAssignment e)).toFun
        (e.symm (Sum.inr p.1), p.2) ((splitPi e.symm).symm (X, Y)) := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let X' := liftConfiguration A X
  let Y' := liftConfiguration D Y
  let Z := (splitPi e.symm).symm (X, Y)
  let g := cuttingDiscardedSmoothTest b v e hw f X
  let c := cuttingSmoothTest b v hw f (cuttingAssignment e)
  let d := cellDirection (e.symm (Sum.inr p.1), p.2)
  have hEq (U : LiftedConfiguration D) :
      g.toFun (projectConfiguration D U) = c.toFun (projectConfiguration b (mergeCutCoordinates e X' U)) := by
    rw [project_mergeCutCoordinates, show projectConfiguration A X' = X from project_liftConfiguration A X]
    exact (cuttingProductWave_right_slice b v e hw f X (projectConfiguration D U)).symm
  have hMove (t : ℝ) : mergeCutCoordinates e X' (Y' + t • cellDirection p) = liftConfiguration b Z + t • d := by
    rw [mergeCutCoordinates_add_direction_right]
    exact congrArg (fun Q : LiftedConfiguration b ↦ Q + t • d) (lift_splitCut_symm b e X Y).symm
  change fderiv ℝ (fun U : LiftedConfiguration D ↦ g.toFun (projectConfiguration D U)) Y' (cellDirection p) =
    fderiv ℝ (fun U : LiftedConfiguration b ↦ c.toFun (projectConfiguration b U)) (liftConfiguration b Z) d
  rw [fderiv_apply_eq_deriv_line ((g.smooth.differentiable (by simp)) Y'),
    fderiv_apply_eq_deriv_line ((c.smooth.differentiable (by simp)) (liftConfiguration b Z))]
  congr 1
  funext t
  rw [hEq, hMove]

end
end BoseEinstein
