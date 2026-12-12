import BoseEinstein.SharpScatteringCartesianObservable
import BoseEinstein.LocalCubeRestrictionForm

/-!
# Transferring an annular shell row through a labelled cut

The centre and distinguished coordinate are in the enlarged cube. On a
fixed cut branch the Cartesian shell row uses the interior bath alone,
and the exterior torus coordinates are carried as spectators.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped Classical ComplexConjugate

noncomputable section

variable {b : Box} {S : Finset (Fin b.particles)}

/-- When the side exceeds four times the cut width, displacements anywhere
in the cut lie strictly inside the half-period ball. -/
theorem annularScatteringCutCube_displacement_bound (L : SideLength) {l : ℝ}
    (hl : 0 < l) (hL : 4 * (1 + 6 * l) ≤ L.val)
    (x : Fin 3 → ℝ) (hx : x ∈ annularScatteringCutCube l)
    (y : Fin 3 → ℝ) (hy : y ∈ annularScatteringCutCube l) :
    positionDisplacementNorm (x - y) < L.val / 2 := by
  let a := 1 + 6 * l
  have ha : 0 < a := by dsimp only [a]; linarith
  have hSq (k : Fin 3) : (x k - y k) ^ 2 ≤ a ^ 2 := by
    have hxk : x k ∈ Ico 0 a := by simpa only [Pi.zero_apply, zero_add] using hx k (mem_univ k)
    have hyk : y k ∈ Ico 0 a := by simpa only [Pi.zero_apply, zero_add] using hy k (mem_univ k)
    have hAbs : |x k - y k| ≤ a := abs_le.mpr
      ⟨by linarith [hxk.1, hyk.2], by linarith [hxk.2, hyk.1]⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  have hSum : (∑ k : Fin 3, (x k - y k) ^ 2) ≤ 3 * a ^ 2 := by
    calc
      _ ≤ ∑ _k : Fin 3, a ^ 2 := Finset.sum_le_sum fun k _ ↦ hSq k
      _ = _ := by simp
  calc
    positionDisplacementNorm (x - y) < Real.sqrt ((2 * a) ^ 2) := by
      unfold positionDisplacementNorm
      apply Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      change (∑ k : Fin 3, (x k - y k) ^ 2) < _
      nlinarith only [hSum, sq_pos_of_pos ha]
    _ = 2 * a := Real.sqrt_sq (by positivity)
    _ ≤ L.val / 2 := by dsimp only [a]; linarith only [hL]

/-- Regard a local bath label as a bath label of the full sector. -/
def annularCutBathLabel (i : S) (j : {k : S // k ≠ i}) : {k : Fin b.particles // k ≠ i.val} :=
  ⟨j.val.val, fun h ↦ j.property (Subtype.ext h)⟩

/-- Assemble the torus bath from the Cartesian bath inside the cut and the exterior labels. -/
def annularCutBathJoin (i : S) (Y : {k : S // k ≠ i} → Fin 3 → ℝ)
    (Z : LocalCubeOutside b S) : {k : Fin b.particles // k ≠ i.val} → Torus b.side :=
  fun k ↦ if hk : k.val ∈ S then
    localTorusPositionProject b.side (Y ⟨⟨k.val, hk⟩, fun h ↦ k.property (congrArg Subtype.val h)⟩)
    else Z ⟨k.val, hk⟩

@[simp] theorem annularCutBathJoin_local (i : S) (Y : {k : S // k ≠ i} → Fin 3 → ℝ)
    (Z : LocalCubeOutside b S) (j : {k : S // k ≠ i}) :
    annularCutBathJoin i Y Z (annularCutBathLabel i j) = localTorusPositionProject b.side (Y j) := by
  unfold annularCutBathJoin annularCutBathLabel
  rw [dite_eq_left j.val.property]

theorem merge_annularCutBathJoin (i : S) (Y : {k : S // k ≠ i} → Fin 3 → ℝ)
    (Z : LocalCubeOutside b S) (x : Fin 3 → ℝ) :
    (splitShellConfiguration i.val).symm (localTorusPositionProject b.side x, annularCutBathJoin i Y Z) =
      localCubeCutJoin b S ((splitShellConfiguration i).symm (x, Y), Z) := by
  funext k
  rw [localCubeCutJoin_apply]
  by_cases hk : k = i.val
  · subst k
    rw [mergeShellConfiguration_root, dite_eq_left i.property]
    exact congrArg (localTorusPositionProject b.side) (mergeShellConfiguration_root i x Y).symm
  · rw [show (splitShellConfiguration i.val).symm
      (localTorusPositionProject b.side x, annularCutBathJoin i Y Z) k =
        annularCutBathJoin i Y Z ⟨k, hk⟩ from mergeShellConfiguration_bath _ _ _ ⟨k, hk⟩]
    by_cases hS : k ∈ S
    · rw [annularCutBathJoin, dite_eq_left hS, dite_eq_left hS]
      congr 1
      exact (mergeShellConfiguration_bath i x Y
        ⟨⟨k, hS⟩, fun h ↦ hk (congrArg Subtype.val h)⟩).symm
    · rw [annularCutBathJoin, dite_eq_right hS, dite_eq_right hS]

section Chart

variable {l : ℝ} (hl : 0 < l) (hL : 1 + 6 * l ≤ b.side.val)
  (hChart : ∀ x ∈ annularScatteringCutCube l, ∀ y ∈ annularScatteringCutCube l,
    positionDisplacementNorm (x - y) < b.side.val / 2)
  (i : S) (j : {k : S // k ≠ i}) (Y : {k : S // k ≠ i} → Fin 3 → ℝ)
  (Z : LocalCubeOutside b S)
  (hY : ∀ k, Y k ∈ annularScatteringCutCube l)
  (hZ : Z ∈ localCubeOutsideSet b S (annularScatteringCutCube l))

local notation "R" => annularScatteringCutCube l
local notation "P" => annularScatteringPartnerCube l
local notation "Pₜ" => localTorusPositionLift b.side ⁻¹' P
local notation "Kₜ" => torusScatteringShellKernel b.side (sharpScatteringAnnulusDensity l)
local notation "Dₜ" => torusScatteringExclusion b.side l
local notation "Kₑ" => annularScatteringCartesianKernel l
local notation "Dₑ" => annularScatteringCartesianExclusion l

private theorem annularCutBathLabel_injective : Function.Injective (annularCutBathLabel i) := by
  intro u v huv
  have hVal := congrArg (fun k : {k : Fin b.particles // k ≠ i.val} ↦ k.val) huv
  exact Subtype.ext (Subtype.ext hVal)

include hl hL hChart hY hZ in
theorem annularCutBathJoin_isolated_iff :
    annularCutBathJoin i Y Z ∈ isolatedShellConfigurations Pₜ Dₜ (annularCutBathLabel i j) ↔
      Y ∈ isolatedShellConfigurations P Dₑ j := by
  let jₜ := annularCutBathLabel i j
  let Yₜ := annularCutBathJoin i Y Z
  have hj : Yₜ jₜ = localTorusPositionProject b.side (Y j) := annularCutBathJoin_local i Y Z j
  have hProj (k : {k : S // k ≠ i}) :
      localTorusPositionLift b.side (localTorusPositionProject b.side (Y k)) = Y k :=
    localTorusPositionLift_project_of_mem _ _ (annularScatteringCutCube_subset_fundamental _ hL (hY k))
  have hCenter : Yₜ jₜ ∈ Pₜ ↔ Y j ∈ P := by
    change localTorusPositionLift b.side (Yₜ jₜ) ∈ P ↔ _
    rw [hj, hProj]
  change (Yₜ jₜ ∈ Pₜ ∧ ∀ k : {k // k ≠ jₜ}, (Yₜ jₜ, Yₜ k) ∉ Dₜ) ↔
    (Y j ∈ P ∧ ∀ k : {k // k ≠ j}, (Y j, Y k) ∉ Dₑ)
  constructor
  · rintro ⟨hCenterₜ, hIso⟩
    refine ⟨hCenter.mp hCenterₜ, fun k hk ↦ ?_⟩
    have hkt : annularCutBathLabel i k.val ≠ jₜ :=
      fun he ↦ k.property (annularCutBathLabel_injective i he)
    apply hIso ⟨annularCutBathLabel i k.val, hkt⟩
    rw [hj, show Yₜ (annularCutBathLabel i k.val) =
      localTorusPositionProject b.side (Y k.val) from annularCutBathJoin_local i Y Z k.val]
    exact (annularScatteringCartesianExclusion_project _ _ _ _ (hChart _ (hY j) _ (hY k)).le).mpr hk
  · rintro ⟨hCenterₑ, hIso⟩
    refine ⟨hCenter.mpr hCenterₑ, fun k hk ↦ ?_⟩
    by_cases hS : k.val.val ∈ S
    · let kₑ : {k : S // k ≠ i} :=
        ⟨⟨k.val.val, hS⟩, fun h ↦ k.val.property (congrArg Subtype.val h)⟩
      have hkₑ : kₑ ≠ j := fun he ↦ k.property (congrArg (annularCutBathLabel i) he)
      have hYₜ : Yₜ k.val = localTorusPositionProject b.side (Y kₑ) := annularCutBathJoin_local i Y Z kₑ
      rw [hj, hYₜ] at hk
      exact hIso ⟨kₑ, hkₑ⟩
        ((annularScatteringCartesianExclusion_project _ _ _ _ (hChart _ (hY j) _ (hY kₑ)).le).mp hk)
    · have hYₜ : Yₜ k.val = Z ⟨k.val.val, hS⟩ := by
        dsimp only [Yₜ, annularCutBathJoin]
        rw [dite_eq_right hS]
      have hOut : localTorusPositionLift b.side (Z ⟨k.val.val, hS⟩) ∉ R :=
        (mem_univ_pi.mp hZ) ⟨k.val.val, hS⟩
      apply hOut
      rw [← hYₜ]
      exact annularScattering_cut_of_torusDistance_le b.side hl hL (hCenter.mpr hCenterₑ) hk

include hl hL hChart hY hZ in
theorem annularScatteringRow_cutJoin (x : Fin 3 → ℝ) (hx : x ∈ R) :
    isolatedShellRow Kₜ Pₜ Dₜ (annularCutBathLabel i j)
        (localTorusPositionProject b.side x, annularCutBathJoin i Y Z) =
      isolatedShellRow Kₑ P Dₑ j (x, Y) := by
  have hIso := annularCutBathJoin_isolated_iff hl hL hChart i j Y Z hY hZ
  unfold isolatedShellRow
  by_cases h : Y ∈ isolatedShellConfigurations P Dₑ j
  · rw [ite_eq_left h, ite_eq_left (hIso.mpr h)]
    change Kₜ (localTorusPositionProject b.side x, annularCutBathJoin i Y Z (annularCutBathLabel i j)) =
      Kₑ (x, Y j)
    rw [annularCutBathJoin_local]
    exact annularScatteringCartesianKernel_project b.side l x (Y j) (hChart x hx (Y j) (hY j))
  · rw [ite_eq_right h, ite_eq_right (mt hIso.mp h)]

include hl hL in
private theorem annularScatteringKernel_zero_outside_cut {y : Torus b.side} (hy : y ∈ Pₜ)
    (x : Torus b.side) (hx : x ∉ localTorusPositionLift b.side ⁻¹' R) :
    Kₜ (x, y) = 0 := by
  have hFar : 2 * l < torusDistance b.side y x := lt_of_not_ge
    (fun h ↦ hx (annularScattering_cut_of_torusDistance_le b.side hl hL hy h))
  have hOut : torusLocalPosition b.side y x ∉ ball (0 : Position) l := by
    rw [mem_ball, dist_zero_right, norm_torusLocalPosition]
    exact not_lt_of_ge (by linarith)
  simp [torusScatteringShellKernel, sharpScatteringAnnulusDensity_zero hl _ hOut]

include hl hL hChart hY hZ in
/-- The physical annular shell integral on one cut branch equals the
Cartesian shell integral with the same exterior configuration fixed. -/
theorem annularScatteringFibre_cutJoin {f : Configuration b → ℂ} (hf : Measurable f) :
    shellFibreAmplitude (μ := (volume : Measure (Torus b.side)))
        (isolatedShellRow Kₜ Pₜ Dₜ (annularCutBathLabel i j))
        (fun p ↦ f ((splitShellConfiguration i.val).symm p)) (annularCutBathJoin i Y Z) =
      shellFibreAmplitude (μ := (volume : Measure (Fin 3 → ℝ)).restrict R)
        (isolatedShellRow Kₑ P Dₑ j)
        (fun p ↦ f (localCubeCutJoin b S ((splitShellConfiguration i).symm p, Z))) Y := by
  have hR : MeasurableSet R := measurableSet_localHalfOpenCube _ _
  have hP : MeasurableSet Pₜ :=
    (measurePreserving_localTorusPositionLift b.side).measurable (measurableSet_localHalfOpenCube _ _)
  have hT : MeasurableSet (localTorusPositionLift b.side ⁻¹' R) :=
    (measurePreserving_localTorusPositionLift b.side).measurable hR
  rw [shellFibreAmplitude_isolatedShellRow_eq_setIntegral hT
    (fun _ hy x hx ↦ annularScatteringKernel_zero_outside_cut hl hL hy x hx)]
  let F (x : Torus b.side) := conj (isolatedShellRow Kₜ Pₜ Dₜ (annularCutBathLabel i j)
      (x, annularCutBathJoin i Y Z)) * f ((splitShellConfiguration i.val).symm (x, annularCutBathJoin i Y Z))
  have hmF : Measurable F := ((continuous_star.measurable.comp
    (measurable_isolatedShellRow (measurable_torusScatteringShellKernel b.side
      (measurable_sharpScatteringAnnulusDensity l)) hP (measurableSet_torusScatteringExclusion _ _) _)).comp
      measurable_prodMk_right).mul
      ((hf.comp (splitShellConfiguration i.val).symm.measurable).comp measurable_prodMk_right)
  change (∫ x in localTorusPositionLift b.side ⁻¹' R, F x) = _
  rw [← setIntegral_localTorusPositionProject b.side hR
    (annularScatteringCutCube_subset_fundamental _ hL) F
    (hmF.comp (continuous_localTorusPositionProject b.side).measurable).aestronglyMeasurable]
  apply setIntegral_congr_fun hR
  intro x hx
  simp only [F]
  rw [annularScatteringRow_cutJoin hl hL hChart i j Y Z hY hZ x hx, merge_annularCutBathJoin]

end Chart

end
end BoseEinstein
