import BoseEinstein.LocalExchangeChartSmooth

/-!
# Smooth chart transfers with spectator coordinates

A uniform interior support for the transferred coordinate makes periodic
extension smooth jointly with any spectator variables. This allows the
chart sine multiplier to carry the complete configuration wave as payload.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

open private continuous_projectConfiguration lift_projectConfiguration_of_mem_interior
  projectConfiguration_affine_branch from BoseEinstein.IdealAnnulusPeriodicCell

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The periodic extension of a jointly smooth payload is jointly smooth,
provided the chart coordinate has a common compact interior support. -/
theorem contDiff_exchangeFilling_parametricCellExtension (b : Box) {G : E × LiftedConfiguration b → ℂ}
    (hG : ContDiff ℝ smoothOrder G) {K : Set (LiftedConfiguration b)}
    (hK : IsCompact K) (hInterior : K ⊆ fundamentalConfigurationInterior b)
    (hSupport : ∀ z, G z ≠ 0 → z.2 ∈ K) :
    ContDiff ℝ smoothOrder (fun z : E × LiftedConfiguration b ↦
      G (z.1, liftConfiguration b (projectConfiguration b z.2))) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let y := liftConfiguration b (projectConfiguration b z.2)
  by_cases hy : y ∈ fundamentalConfigurationInterior b
  · let T (w : E × LiftedConfiguration b) : E × LiftedConfiguration b :=
      (w.1, w.2 - z.2 + y)
    have hSecond : ContDiff ℝ smoothOrder (fun w : E × LiftedConfiguration b ↦ w.2 - z.2 + y) :=
      (contDiff_snd.sub contDiff_const).add contDiff_const
    have hT : ContDiff ℝ smoothOrder T := contDiff_fst.prodMk hSecond
    have hz : (T z).2 = y := by simp [T]
    have hNear : ∀ᶠ w in 𝓝 z, (T w).2 ∈ fundamentalConfigurationInterior b := by
      apply ((isOpen_fundamentalConfigurationInterior b).preimage hSecond.continuous).mem_nhds
      change (T z).2 ∈ fundamentalConfigurationInterior b
      rwa [hz]
    apply (hG.comp hT).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hNear] with w hw
    have hProj : projectConfiguration b (T w).2 = projectConfiguration b w.2 :=
      projectConfiguration_affine_branch b z.2 y w.2 (project_liftConfiguration b _)
    change G (w.1, liftConfiguration b (projectConfiguration b w.2)) = G (w.1, (T w).2)
    rw [← hProj, lift_projectConfiguration_of_mem_interior b _ hw]
  · let P := projectConfiguration b
    have hClosed : IsClosed (P '' K) := (hK.image (continuous_projectConfiguration b)).isClosed
    have hOutside : P z.2 ∉ P '' K := by
      rintro ⟨w, hw, hPw⟩
      have heq : y = w := by
        change liftConfiguration b (P z.2) = w
        rw [← hPw]
        exact lift_projectConfiguration_of_mem_interior b w (hInterior hw)
      apply hy
      rw [heq]
      exact hInterior hw
    have hNear : ∀ᶠ w : E × LiftedConfiguration b in 𝓝 z, P w.2 ∉ P '' K :=
      (hClosed.isOpen_compl.preimage ((continuous_projectConfiguration b).comp continuous_snd)).mem_nhds hOutside
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hNear] with w hw
    by_contra hne
    have hLocated := hSupport (w.1, liftConfiguration b (P w.2)) hne
    refine hw ⟨liftConfiguration b (P w.2), hLocated, ?_⟩
    exact project_liftConfiguration b (P w.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A smooth chart-supported coefficient multiplying a jointly smooth
configuration payload extends smoothly through the identified faces.
The receiving coordinates can be included directly in the payload. -/
theorem contDiff_exchangeFilling_chartPayload (L : SideLength) (o : Torus L)
    {H δ : ℝ} (hδ : 0 < δ) (hH : H ≤ L.val)
    {χ : (Fin 3 → ℝ) → ℂ} (hχ : ContDiff ℝ smoothOrder χ)
    (hχSupport : Function.support χ ⊆ localExchangeInset H δ)
    {F : E × (Fin 3 → ℝ) → ℂ} (hF : ContDiff ℝ smoothOrder F) :
    ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      χ (localExchangeLift L o (localExchangeProject L o z.2)) *
        F (z.1, localExchangeLift L o (localExchangeProject L o z.2))) := by
  let b : Box := ⟨1, L⟩
  let Q : LiftedConfiguration b →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj (0 : Fin 1)
  let G (z : E × LiftedConfiguration b) := χ (z.2 0) * F (z.1, z.2 0)
  have hEval : ContDiff ℝ smoothOrder (fun z : E × LiftedConfiguration b ↦ z.2 0) :=
    Q.contDiff.comp contDiff_snd
  have hG : ContDiff ℝ smoothOrder G :=
    (hχ.comp hEval).mul (hF.comp (contDiff_fst.prodMk hEval))
  let K : Set (LiftedConfiguration b) := Icc (fun _ _ ↦ δ) (fun _ _ ↦ H - δ)
  have hK : IsCompact K := isCompact_Icc
  have hInterior : K ⊆ fundamentalConfigurationInterior b := by
    intro z hz i j
    exact ⟨hδ.trans_le (hz.1 i j), (hz.2 i j).trans_lt (by linarith)⟩
  have hSupport (z : E × LiftedConfiguration b) (hz : G z ≠ 0) : z.2 ∈ K := by
    have h := hχSupport (left_ne_zero_of_mul hz)
    exact ⟨fun i j ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; exact (h j (mem_univ j)).1,
      fun i j ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; exact (h j (mem_univ j)).2⟩
  let P : (Fin 3 → ℝ) →L[ℝ] LiftedConfiguration b :=
    ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
  have hLift := (contDiff_exchangeFilling_parametricCellExtension b hG hK hInterior hSupport).comp
    (contDiff_fst.prodMk (P.contDiff.comp contDiff_snd))
  convert hLift using 1
  funext z
  have hEq : localExchangeLift L o (localExchangeProject L o z.2) =
      (liftConfiguration b (projectConfiguration b (P z.2))) 0 := by
    change localTorusPositionLift L (localTorusPositionProject L z.2 + o - o) =
      localTorusPositionLift L (localTorusPositionProject L z.2)
    rw [add_sub_cancel_right]
  rw [hEq]
  rfl

end
end BoseEinstein
