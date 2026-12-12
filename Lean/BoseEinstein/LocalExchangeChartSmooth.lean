import BoseEinstein.LocalExchangeChartPairs

/-!
# Cutoffs supported inside an exchange chart

A smooth angle on the common Cartesian cell, supported away from its
faces, gives a smooth periodic angle on either torus. Its values agree
under the chart transport.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Read a common exchange angle on one of the tori. -/
def localExchangeAngle (L : SideLength) (a : Torus L) (φ : (Fin 3 → ℝ) → ℝ) : Torus L → ℝ :=
  φ ∘ localExchangeLift L a

theorem measurable_localExchangeAngle (L : SideLength) (a : Torus L)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : Measurable φ) :
    Measurable (localExchangeAngle L a φ) :=
  hφ.comp (measurePreserving_localExchangeLift L a).measurable

theorem localExchangeAngle_transport (L M : SideLength) (a : Torus L) (b : Torus M)
    (φ : (Fin 3 → ℝ) → ℝ) {s : ℝ} (hM : s ≤ M.val)
    {x : Torus L} (hx : x ∈ localExchangeCell L a s) :
    localExchangeAngle M b φ (localExchangeTransport L M a b x) = localExchangeAngle L a φ x :=
  congrArg φ (localExchangeLift_transport L M a b hM hx)

theorem localExchangeAngle_eq_zero_of_notMem (L : SideLength) (a : Torus L)
    {φ : (Fin 3 → ℝ) → ℝ} {s δ : ℝ} (hδ : 0 < δ)
    (hSupport : Function.support φ ⊆ localExchangeInset s δ)
    {x : Torus L} (hx : x ∉ localExchangeCell L a s) :
    localExchangeAngle L a φ x = 0 := by
  by_contra h
  exact hx (localExchangeInset_subset hδ (hSupport h))

/-- The angle has the original Euclidean derivative inside the chart. -/
theorem fderiv_localExchangeAngle_project (L : SideLength) (a : Torus L)
    (φ : (Fin 3 → ℝ) → ℝ) {x : Fin 3 → ℝ} (hx : ∀ j, 0 < x j ∧ x j < L.val) :
    fderiv ℝ (fun y ↦ localExchangeAngle L a φ (localExchangeProject L a y)) x =
      fderiv ℝ φ x := by
  let U := ⋂ j : Fin 3, {y : Fin 3 → ℝ | 0 < y j ∧ y j < L.val}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j ↦
    (isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (continuous_apply j) continuous_const)
  have hxU : x ∈ U := mem_iInter.mpr hx
  have hEq : (fun y ↦ localExchangeAngle L a φ (localExchangeProject L a y)) =ᶠ[𝓝 x] φ := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    have hy' : y ∈ localHalfOpenCube 0 L.val := by
      intro j _
      have hj : 0 < y j ∧ y j < L.val := mem_iInter.mp hy j
      simpa only [mem_Ico, Pi.zero_apply, zero_add] using And.intro hj.1.le hj.2
    exact congrArg φ (localExchangeLift_project L a y hy')
  exact hEq.fderiv_eq

/-- Lifting a smooth exchange angle to the covering coordinates gives
a globally smooth periodic function, even at the identified faces. -/
theorem contDiff_localExchangeAngle_project (L : SideLength) (a : Torus L)
    {φ : (Fin 3 → ℝ) → ℝ} {s δ : ℝ} (hδ : 0 < δ) (hL : s ≤ L.val)
    (hφ : ContDiff ℝ smoothOrder φ) (hSupport : Function.support φ ⊆ localExchangeInset s δ) :
    ContDiff ℝ smoothOrder (fun x ↦ localExchangeAngle L a φ (localExchangeProject L a x)) := by
  let A : Box := ⟨1, L⟩
  let P : LiftedConfiguration A →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj (0 : Fin 1)
  let F (X : LiftedConfiguration A) : ℂ := φ (X 0)
  have hF : ContDiff ℝ smoothOrder F := Complex.ofRealCLM.contDiff.comp (hφ.comp P.contDiff)
  let K : Set (LiftedConfiguration A) := Icc (fun _ _ ↦ δ) (fun _ _ ↦ s - δ)
  have hK : tsupport F ⊆ K := by
    apply closure_minimal _ isClosed_Icc
    intro X hX
    have hφX : φ (X 0) ≠ 0 := by
      intro hz
      apply hX
      simp [F, hz]
    have hBounds (j : Fin 3) : δ ≤ X 0 j ∧ X 0 j ≤ s - δ :=
      hSupport hφX j (mem_univ j)
    exact ⟨fun i j ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; exact (hBounds j).1,
      fun i j ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; exact (hBounds j).2⟩
  have hCompact : HasCompactSupport F := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hK
  have hInterior : tsupport F ⊆ fundamentalConfigurationInterior A := by
    intro X hX i j
    change 0 < X i j ∧ X i j < L.val
    exact ⟨hδ.trans_le ((hK hX).1 i j), ((hK hX).2 i j).trans_lt (by linarith)⟩
  let E : (Fin 3 → ℝ) →L[ℝ] LiftedConfiguration A :=
    ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
  have h := Complex.reCLM.contDiff.comp
    ((contDiff_extendConfigurationCellWave A hF hCompact hInterior).comp E.contDiff)
  have hEq (x : Fin 3 → ℝ) :
      localExchangeAngle L a φ (localExchangeProject L a x) =
        Complex.reCLM (extendConfigurationCellWave A F (projectConfiguration A (E x))) := by
    change φ (localTorusPositionLift L (localTorusPositionProject L x + a - a)) =
      (Complex.ofReal (φ (localTorusPositionLift L (localTorusPositionProject L x)))).re
    rw [add_sub_cancel_right, Complex.ofReal_re]
  rw [show (fun x ↦ localExchangeAngle L a φ (localExchangeProject L a x)) =
      (fun x ↦ Complex.reCLM (extendConfigurationCellWave A F (projectConfiguration A (E x))))
      from funext hEq]
  exact h

end
end BoseEinstein
