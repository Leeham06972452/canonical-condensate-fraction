import BoseEinstein.CuttingSeamGradient
import BoseEinstein.IdealAnnulusPhysicalCellTrace

/-!
# Retained slices as Euclidean Dirichlet waves

Fixing the discarded coordinates leaves a smooth function of the
retained coordinates. Using the single fundamental-cell version of
the interior cutoff gives compact support away from the seam.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def mergeCutCoordinates {N n m : ℕ} (e : Fin N ≃ Fin n ⊕ Fin m)
    (X : Fin n → Fin 3 → ℝ) (Y : Fin m → Fin 3 → ℝ) (i : Fin N) : Fin 3 → ℝ :=
  (e i).elim X Y

def cuttingAssignment {N n m : ℕ} (e : Fin N ≃ Fin n ⊕ Fin m) (i : Fin N) : Bool :=
  (e i).elim (fun _ ↦ true) (fun _ ↦ false)

private def cuttingEuclideanAngle (L : SideLength) (w : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (Real.pi / 2) * ∏ j, cuttingInteriorFactor L.val w (x j)

/-- A Dirichlet slice of a cut wave with the discarded coordinates fixed. -/
def cuttingRetainedSlice (b : Box) {n m : ℕ} (e : Fin b.particles ≃ Fin n ⊕ Fin m)
    (w : ℝ) (ψ : LiftedConfiguration b → ℂ) (Y : Fin m → Fin 3 → ℝ) (X : Fin n → Fin 3 → ℝ) : ℂ :=
  (∏ i, Real.sin (cuttingEuclideanAngle b.side w (X i))) •
    ((∏ j, Real.cos (liftedCuttingSeamAngle b.side w (Y j))) • ψ (mergeCutCoordinates e X Y))

theorem contDiff_mergeCutCoordinates {N n m : ℕ} (e : Fin N ≃ Fin n ⊕ Fin m)
    (Y : Fin m → Fin 3 → ℝ) :
    ContDiff ℝ smoothOrder (fun X : Fin n → Fin 3 → ℝ ↦ mergeCutCoordinates e X Y) := by
  let A : (Fin n → Fin 3 → ℝ) →L[ℝ] (Fin N → Fin 3 → ℝ) :=
    ContinuousLinearMap.pi (fun i ↦ (e i).elim ContinuousLinearMap.proj (fun _ ↦ 0))
  let Z (i : Fin N) : Fin 3 → ℝ := (e i).elim (fun _ ↦ 0) Y
  have h : (fun X : Fin n → Fin 3 → ℝ ↦ mergeCutCoordinates e X Y) = fun X ↦ A X + Z := by
    ext X i k
    rcases he : e i with j | j <;> simp [mergeCutCoordinates, A, Z, he]
  rw [h]
  exact A.contDiff.add contDiff_const

private theorem contDiff_cuttingEuclideanAngle (L : SideLength) (w : ℝ) :
    ContDiff ℝ smoothOrder (cuttingEuclideanAngle L w) := by
  apply contDiff_const.mul
  apply contDiff_prod
  intro j _
  let P : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact (contDiff_cuttingInteriorFactor L.val w).comp P.contDiff

theorem contDiff_cuttingRetainedSlice (b : Box) {n m : ℕ} (e : Fin b.particles ≃ Fin n ⊕ Fin m)
    (w : ℝ) {ψ : LiftedConfiguration b → ℂ} (hψ : ContDiff ℝ smoothOrder ψ)
    (Y : Fin m → Fin 3 → ℝ) :
    ContDiff ℝ smoothOrder (cuttingRetainedSlice b e w ψ Y) := by
  have hSin : ContDiff ℝ smoothOrder (fun X : Fin n → Fin 3 → ℝ ↦
      ∏ i, Real.sin (cuttingEuclideanAngle b.side w (X i))) := by
    apply contDiff_prod
    intro i _
    let P : (Fin n → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
    exact ((contDiff_cuttingEuclideanAngle b.side w).comp P.contDiff).sin
  let c := ∏ j, Real.cos (liftedCuttingSeamAngle b.side w (Y j))
  have hC : ContDiff ℝ smoothOrder (fun _ : Fin n → Fin 3 → ℝ ↦ c) := contDiff_const
  have hD : ContDiff ℝ smoothOrder (fun X ↦ ψ (mergeCutCoordinates e X Y)) :=
    hψ.comp (contDiff_mergeCutCoordinates e Y)
  exact hSin.smul (hC.smul hD)

theorem tsupport_cuttingRetainedSlice_subset_box (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w)
    (ψ : LiftedConfiguration b → ℂ) (Y : Fin m → Fin 3 → ℝ) :
    tsupport (cuttingRetainedSlice b e w ψ Y) ⊆
      Icc (fun (_ : Fin n) (_ : Fin 3) ↦ w / 2) (fun _ _ ↦ b.side.val - w / 2) := by
  apply closure_minimal _ isClosed_Icc
  intro X hX
  have hR (i : Fin n) (j : Fin 3) : w / 2 ≤ X i j ∧ X i j ≤ b.side.val - w / 2 := by
    by_contra h
    have hz : X i j ≤ w / 2 ∨ b.side.val - w / 2 ≤ X i j := by
      rcases not_and_or.mp h with h | h
      · exact Or.inl (lt_of_not_ge h).le
      · exact Or.inr (lt_of_not_ge h).le
    have hAngle : cuttingEuclideanAngle b.side w (X i) = 0 := by
      unfold cuttingEuclideanAngle
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (cuttingInteriorFactor_eq_zero hw hz), mul_zero]
    apply hX
    unfold cuttingRetainedSlice
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hAngle, Real.sin_zero]), zero_smul]
  exact ⟨fun i j ↦ (hR i j).1, fun i j ↦ (hR i j).2⟩

theorem hasCompactSupport_cuttingRetainedSlice (b : Box) {n m : ℕ} (e : Fin b.particles ≃ Fin n ⊕ Fin m)
    {w : ℝ} (hw : 0 < w) (ψ : LiftedConfiguration b → ℂ) (Y : Fin m → Fin 3 → ℝ) :
    HasCompactSupport (cuttingRetainedSlice b e w ψ Y) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_cuttingRetainedSlice_subset_box b e hw ψ Y)

theorem tsupport_cuttingRetainedSlice_subset_interior (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w)
    (ψ : LiftedConfiguration b → ℂ) (Y : Fin m → Fin 3 → ℝ) :
    tsupport (cuttingRetainedSlice b e w ψ Y) ⊆ fundamentalConfigurationInterior ⟨n, b.side⟩ := by
  intro X hX i j
  have h := tsupport_cuttingRetainedSlice_subset_box b e hw ψ Y hX
  exact ⟨lt_of_lt_of_le (by positivity : 0 < w / 2) (h.1 i j),
    lt_of_le_of_lt (h.2 i j) (by linarith)⟩

/-- In the fundamental chart the retained slice is the corresponding
labelled branch of the periodic cutoff. -/
theorem cuttingRetainedSlice_eq_liftedBranch (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) (w : ℝ) (ψ : LiftedConfiguration b → ℂ)
    (Y : Fin m → Fin 3 → ℝ) (X : Fin n → Fin 3 → ℝ) (hX : X ∈ fundamentalConfigurationBox ⟨n, b.side⟩) :
    cuttingRetainedSlice b e w ψ Y X =
      cuttingLiftedAssignedWave b w (cuttingAssignment e) ψ (mergeCutCoordinates e X Y) := by
  unfold cuttingRetainedSlice cuttingLiftedAssignedWave
  rw [← mul_smul]
  congr 1
  let A (i : Fin n ⊕ Fin m) :=
    i.elim (fun k ↦ Real.sin (cuttingEuclideanAngle b.side w (X k)))
      (fun k ↦ Real.cos (liftedCuttingSeamAngle b.side w (Y k)))
  have hEq (i : Fin b.particles) :
      cuttingBranchFactor (liftedCuttingSeamAngle b.side w (mergeCutCoordinates e X Y i))
        (cuttingAssignment e i) = A (e i) := by
    rcases he : e i with k | k
    · have h (j : Fin 3) : X k j ∈ Ico 0 b.side.val := mem_univ_pi.1 (mem_univ_pi.1 hX k) j
      simp only [mergeCutCoordinates, cuttingAssignment, cuttingBranchFactor, he, Sum.elim_inl, ite_true, A]
      congr 1
      simp only [liftedCuttingSeamAngle, cuttingSeamAngle, cuttingEuclideanAngle,
        liftedCoordinate_project_of_mem_Ico b.side (h _)]
    · simp only [A, mergeCutCoordinates, cuttingAssignment, cuttingBranchFactor, he, Sum.elim_inr,
        Bool.false_eq_true, ite_false]
  simp_rw [hEq]
  rw [Fintype.prod_equiv e (fun i ↦ A (e i)) A (fun _ ↦ rfl), Fintype.prod_sum_type]
  rfl

end
end BoseEinstein
