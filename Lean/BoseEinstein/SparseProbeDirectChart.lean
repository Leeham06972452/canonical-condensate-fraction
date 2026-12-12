import BoseEinstein.SparseProbeWarmDirectBathBins

/-! The direct bridge may be represented in the common Euclidean chart
of a coarse probe cell. -/

namespace BoseEinstein

open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

open private staticProbeCenteredDisplacement staticProbeCenteredDisplacement_project
  from BoseEinstein.StaticProbeRootCenteredGeometry
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

/-- A simultaneous shift of the two pins by a torus period leaves
the physical sampled path invariant. -/
theorem sparseProbe_openArmPinnedSamplePath_add_period (L : SideLength) (t : ℝ) (u v q : Point)
    (β : Bridge.Noise) (hQ : localTorusPositionProject L q = 0) :
    openArmPinnedSamplePath L t (u + q, v + q, β) = openArmPinnedSamplePath L t (u, v, β) := by
  ext s i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply]
  have hLeg : Bridge.leg t (u + q) (v + q) β s = Bridge.leg t u v β s + q := by
    funext l
    change (1 - (s : ℝ)) * (u l + q l) + (s : ℝ) * (v l + q l) + Real.sqrt (2 * t) * β l s =
      ((1 - (s : ℝ)) * u l + (s : ℝ) * v l + Real.sqrt (2 * t) * β l s) + q l
    ring
  rw [hLeg, localTorusPositionProject_add, hQ, add_zero]

/-- A chart in which the Euclidean displacement lies in the central
period realizes the same centered displacement as the canonical lift. -/
theorem sparseProbe_centeredDisplacement_eq_of_project (L : SideLength) (u v : Point)
    (h : ∀ j, |v j - u j| < L.val / 2) :
    staticProbeCenteredDisplacement L (localTorusPositionProject L u) (localTorusPositionProject L v) = v - u := by
  funext j
  let E := AddCircle.equivIoc L.val (-L.val / 2)
  have hh := abs_lt.mp (h j)
  let x : Set.Ioc (-L.val / 2) (-L.val / 2 + L.val) :=
    ⟨v j - u j, by linarith only [hh.1], by linarith only [hh.2]⟩
  have hEq : E ((localTorusPositionProject L v) j - (localTorusPositionProject L u) j) = x := by
    apply E.symm.injective
    rw [Equiv.symm_apply_apply]
    exact congrFun (localTorusPositionProject_sub L v u).symm j
  exact congrArg Subtype.val hEq

/-- The direct centered lift and the same two pins in a common chart
give exactly the same sampled path for every noise. -/
theorem sparseProbe_openArmPinnedSamplePath_centeredChart (L : SideLength) (t : ℝ)
    (a x : Torus L) (u v : Point) (β : Bridge.Noise)
    (hu : localTorusPositionProject L u = a) (hv : localTorusPositionProject L v = x)
    (h : ∀ j, |v j - u j| < L.val / 2) :
    openArmPinnedSamplePath L t
      (localTorusPositionLift L a, localTorusPositionLift L a + staticProbeCenteredDisplacement L a x, β) =
    openArmPinnedSamplePath L t (u, v, β) := by
  let p := localTorusPositionLift L a
  let q := p - u
  have hQ : localTorusPositionProject L q = 0 := by
    unfold q p
    rw [localTorusPositionProject_sub, localTorusPositionProject_lift, hu, sub_self]
  have hDisp : staticProbeCenteredDisplacement L a x = v - u := by
    rw [← hu, ← hv]
    exact sparseProbe_centeredDisplacement_eq_of_project L u v h
  change openArmPinnedSamplePath L t (p, p + staticProbeCenteredDisplacement L a x, β) = _
  rw [hDisp, show p = u + q by unfold q; abel, show u + q + (v - u) = v + q by abel]
  exact sparseProbe_openArmPinnedSamplePath_add_period L t u v q β hQ

end
end BoseEinstein
