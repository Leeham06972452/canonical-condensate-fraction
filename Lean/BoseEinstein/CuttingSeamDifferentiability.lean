import BoseEinstein.CuttingSeamCutoff
import BoseEinstein.IdealAnnulusPeriodicCell

/-!
# Periodic regularity of the seam cutoff

The angle lifts to a globally smooth periodic function. Its one-coordinate
factors have the same inverse-width derivative estimate after periodizing.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The seam angle is smooth on the lifted periodic chart, including the seam. -/
theorem contDiff_cuttingSeamAngle_periodic (L : SideLength) {w : ℝ} (hw : 0 < w) :
    ContDiff ℝ smoothOrder
      (fun X : Fin 3 → ℝ ↦ cuttingSeamAngle L w (fun j ↦ (X j : AddCircle L.val))) := by
  let A : Box := ⟨1, L⟩
  let f (X : LiftedConfiguration A) := (Real.pi / 2) * ∏ j : Fin 3, cuttingInteriorFactor L.val w (X 0 j)
  let F (X : LiftedConfiguration A) : ℂ := f X
  have hf : ContDiff ℝ smoothOrder f := by
    have hP : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration A ↦
        ∏ j : Fin 3, cuttingInteriorFactor L.val w (X 0 j)) := by
      apply contDiff_prod
      intro j _
      let P : LiftedConfiguration A →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj (0 : Fin 1)
      let Q : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      exact (contDiff_cuttingInteriorFactor L.val w).comp (Q.contDiff.comp P.contDiff)
    exact contDiff_const.mul hP
  have hF : ContDiff ℝ smoothOrder F := Complex.ofRealCLM.contDiff.comp hf
  let K : Set (LiftedConfiguration A) := Icc (fun _ _ ↦ w / 2) (fun _ _ ↦ L.val - w / 2)
  have hSupp : Function.support F ⊆ K := by
    intro X hX
    have hB (j : Fin 3) : w / 2 ≤ X 0 j ∧ X 0 j ≤ L.val - w / 2 := by
      by_contra h
      have hGap : X 0 j ≤ w / 2 ∨ L.val - w / 2 ≤ X 0 j := by
        rcases not_and_or.mp h with h | h
        · exact Or.inl (lt_of_not_ge h).le
        · exact Or.inr (lt_of_not_ge h).le
      have hZ := cuttingInteriorFactor_eq_zero (L := L.val) hw hGap
      have hprod : (∏ k : Fin 3, cuttingInteriorFactor L.val w (X 0 k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hZ
      have hz : f X = 0 := by
        unfold f
        rw [hprod, mul_zero]
      exact hX (show F X = 0 from congrArg Complex.ofReal hz)
    exact ⟨fun i j ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; exact (hB j).1,
      fun i j ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; exact (hB j).2⟩
  have hK : tsupport F ⊆ K := closure_minimal hSupp isClosed_Icc
  have hFK : HasCompactSupport F := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hK
  have hFC : tsupport F ⊆ fundamentalConfigurationInterior A := by
    intro X hX i j
    change 0 < X i j ∧ X i j < L.val
    have h := hK hX
    exact ⟨(by positivity : 0 < w / 2).trans_le (h.1 i j),
      (h.2 i j).trans_lt (by linarith)⟩
  let E : (Fin 3 → ℝ) →L[ℝ] LiftedConfiguration A :=
    ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
  have hCont := Complex.reCLM.contDiff.comp
    ((contDiff_extendConfigurationCellWave A hF hFK hFC).comp E.contDiff)
  exact hCont

def cuttingPeriodicFactor (L : SideLength) (w x : ℝ) : ℝ :=
  cuttingInteriorFactor L.val w (liftedCoordinate L (x : AddCircle L.val))

theorem exists_cuttingPeriodicFactor_hasDerivAt_bound :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {w : ℝ}, 0 < w →
      ∀ x, HasDerivAt (cuttingPeriodicFactor L w) (deriv (cuttingPeriodicFactor L w) x) x ∧
        |deriv (cuttingPeriodicFactor L w) x| ≤ C / w := by
  obtain ⟨C, hC, hD⟩ := exists_cuttingInteriorFactor_deriv_bound
  refine ⟨C, hC, fun L w hw x ↦ ?_⟩
  let y := liftedCoordinate L (x : AddCircle L.val)
  have hy : y ∈ Ico 0 L.val := liftedCoordinate_mem_Ico L _
  have hyc : (y : AddCircle L.val) = (x : AddCircle L.val) := project_liftedCoordinate L _
  have hShift (z : ℝ) : ((z - x + y : ℝ) : AddCircle L.val) = (z : AddCircle L.val) := by
    rw [AddCircle.coe_add, AddCircle.coe_sub, hyc, sub_add_cancel]
  let f := cuttingInteriorFactor L.val w
  by_cases hy₀ : 0 < y
  · let g (z : ℝ) := z - x + y
    have hg : HasDerivAt g 1 x := ((hasDerivAt_id x).sub_const x).add_const y
    have hgy : g x = y := by dsimp only [g]; rw [sub_self, zero_add]
    have hgX : ∀ᶠ z in 𝓝 x, g z ∈ Ioo 0 L.val := by
      have hU : g x ∈ Ioo 0 L.val := by rw [hgy]; exact ⟨hy₀, hy.2⟩
      exact hg.continuousAt.eventually (isOpen_Ioo.mem_nhds hU)
    have hF : HasDerivAt (f ∘ g) (deriv f y) x := by
      have hDiff : Differentiable ℝ f := (contDiff_cuttingInteriorFactor L.val w).differentiable (by simp)
      simpa only [hgy, mul_one] using ((hDiff (g x)).hasDerivAt.comp x hg)
    have hEq : cuttingPeriodicFactor L w =ᶠ[𝓝 x] f ∘ g := by
      filter_upwards [hgX] with z hz
      unfold cuttingPeriodicFactor
      rw [← hShift z, liftedCoordinate_project_of_mem_Ico L (Ioo_subset_Ico_self hz)]
      rfl
    have h := hF.congr_of_eventuallyEq hEq
    rw [h.deriv]
    exact ⟨h, hD L.val hw y⟩
  · have hyz : y = 0 := le_antisymm (le_of_not_gt hy₀) hy.1
    let δ := min (w / 2) (L.val / 2)
    have hδ : 0 < δ := lt_min (by positivity) (div_pos L.property (by norm_num))
    have hEq : cuttingPeriodicFactor L w =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
      have hz' := abs_lt.mp (show |z - x| < δ by simpa only [Metric.mem_ball, Real.dist_eq] using hz)
      have hC₀ : ((z - x : ℝ) : AddCircle L.val) = (z : AddCircle L.val) := by
        simpa only [hyz, add_zero] using hShift z
      by_cases hzx : 0 ≤ z - x
      · have hDom : z - x ∈ Ico 0 L.val :=
          ⟨hzx, by linarith [hz'.2.trans_le (min_le_right (w / 2) (L.val / 2)), L.property]⟩
        unfold cuttingPeriodicFactor
        rw [← hC₀, liftedCoordinate_project_of_mem_Ico L hDom]
        exact cuttingInteriorFactor_eq_zero hw (Or.inl (hz'.2.le.trans (min_le_left _ _)))
      · have hC₁ : ((z - x + L.val : ℝ) : AddCircle L.val) = (z : AddCircle L.val) := by
          rw [AddCircle.coe_add, AddCircle.coe_period, add_zero, hC₀]
        have hδL : δ ≤ L.val / 2 := min_le_right _ _
        have hDom : z - x + L.val ∈ Ico 0 L.val :=
          ⟨by linarith [hz'.1, L.property], by linarith [lt_of_not_ge hzx]⟩
        unfold cuttingPeriodicFactor
        rw [← hC₁, liftedCoordinate_project_of_mem_Ico L hDom]
        exact cuttingInteriorFactor_eq_zero hw (Or.inr (by linarith [hz'.1, min_le_left (w / 2) (L.val / 2)]))
    have h := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
    rw [h.deriv, abs_zero]
    exact ⟨h, div_nonneg hC.le hw.le⟩

theorem exists_cuttingPeriodicFactor_deriv_bound :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {w : ℝ}, 0 < w →
      ∀ x, |deriv (cuttingPeriodicFactor L w) x| ≤ C / w := by
  obtain ⟨C, hC, h⟩ := exists_cuttingPeriodicFactor_hasDerivAt_bound
  exact ⟨C, hC, fun L _ hw x ↦ (h L hw x).2⟩

end
end BoseEinstein
