import BoseEinstein.DeletionTransportRouteDeletion
import BoseEinstein.DeletionTransportRetainedUnary
import BoseEinstein.DeletionTransportSingleSite

/-! # The deleted coordinate costs a single-site exclusion integral -/

namespace BoseEinstein

open Filter MeasureTheory Set

noncomputable section

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- The endpoint factor in the surviving density after deletion. -/
def deletionRouteAnchorFactor (μ : Measure X) (bad : X → X → Prop) (fixed : Set X)
    (h : X → ℝ) (y : Fin m → X) : ℝ :=
  ∫ z, (deletionRouteEndpointAllowed bad y).indicator (fixed.indicator h) z ∂μ

theorem measurable_deletionRouteAnchorFactor (μ : Measure X) [SigmaFinite μ]
    (bad : X → X → Prop) (hBad : MeasurableSet {p : X × X | bad p.1 p.2})
    {fixed : Set X} (hFixed : MeasurableSet fixed) {h : X → ℝ} (hMeas : Measurable h) :
    Measurable (deletionRouteAnchorFactor (m := m) μ bad fixed h) := by
  let B : Set ((Fin m → X) × X) := {p | p.2 ∈ deletionRouteEndpointAllowed bad p.1}
  have hB : B = ⋂ i : Fin m, (fun p : (Fin m → X) × X ↦ (p.2, p.1 i)) ⁻¹'
      {p | ¬ bad p.1 p.2} := by
    ext p
    simp [B, deletionRouteEndpointAllowed]
  have hBM : MeasurableSet B := by
    rw [hB]
    exact MeasurableSet.iInter fun i ↦
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)) hBad.compl
  have hF : Measurable fun p : (Fin m → X) × X ↦
      (deletionRouteEndpointAllowed bad p.1).indicator (fixed.indicator h) p.2 := by
    convert ((hMeas.indicator hFixed).comp measurable_snd).indicator hBM using 1
    funext p
    by_cases hp : p ∈ B
    · have hp' : p.2 ∈ deletionRouteEndpointAllowed bad p.1 := hp
      simp [hp, hp']
    · have hp' : p.2 ∉ deletionRouteEndpointAllowed bad p.1 := hp
      simp [hp, hp']
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

/-- The deleted endpoint loses at most one exclusion-ball volume times the density cap
for each fixed or surviving anchor within `13 * r`. -/
theorem deletionRouteAnchorFactor_torus_bounds (L : SideLength) {K : Type*} [Fintype K]
    (ext : K → Torus L) (y : Fin m → Torus L) (a : Torus L)
    (anchor : K ⊕ Fin m → Torus L) {r s M : ℝ} {d : ℕ} {h : Torus L → ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hInt : Integrable h volume)
    (hNorm : (∫ z, h z) = 1) (hNonneg : ∀ z, 0 ≤ h z) (hBound : ∀ z, h z ≤ M)
    (hSupport : ∀ z, h z ≠ 0 → torusDistance L a z ≤ 6 * r)
    (hAnchor : ∀ j, torusDistance L (anchor j) (Sum.elim ext y j) ≤ 6 * r)
    (hCount : ((Finset.univ : Finset (K ⊕ Fin m)).filter
      fun j ↦ torusDistance L a (anchor j) ≤ 13 * r).card ≤ d) :
    deletionRouteAnchorFactor volume (fun z w ↦ torusDistance L z w ≤ s)
      (deletionRetainedFixedAllowed L Finset.univ ext s) h y ∈
      Icc (1 - M * (d : ℝ) * (4 * Real.pi * s ^ 3)) 1 := by
  classical
  let center : K ⊕ Fin m → Torus L := Sum.elim ext y
  let nearby := Finset.univ.filter fun j ↦ torusDistance L a (center j) ≤ 7 * r
  let B j := deletionTorusExclusionBall L (center j) s
  let C := deletionRetainedFixedAllowed L nearby center s
  let Cfixed := deletionRetainedFixedAllowed L Finset.univ ext s
  let Croute := deletionRouteEndpointAllowed (fun z w ↦ torusDistance L z w ≤ s) y
  have hFull (z : Torus L) : z ∈ Croute ∩ Cfixed ↔
      z ∈ deletionRetainedFixedAllowed L Finset.univ center s := by
    simp [Croute, Cfixed, deletionRouteEndpointAllowed, deletionRetainedFixedAllowed,
      deletionTorusExclusionBall, center, Sum.forall, torusDistance_comm L z, and_comm]
  have hRestricted : Croute.indicator (Cfixed.indicator h) = C.indicator h := by
    rw [Set.indicator_indicator]
    funext z
    by_cases hz : h z = 0
    · simp [Set.indicator_apply, hz]
    · have hLocal := mem_deletionRetainedFixedAllowed_iff_local L Finset.univ center hsr
        (hSupport z hz)
      have hMem : z ∈ Croute ∩ Cfixed ↔ z ∈ C := (hFull z).trans hLocal
      simp only [Set.indicator_apply, hMem]
  have hCard : nearby.card ≤ d := by
    refine (Finset.card_le_card ?_).trans hCount
    intro j hj
    have hNear := (Finset.mem_filter.mp hj).2
    have hReverse : torusDistance L (center j) (anchor j) ≤ 6 * r := by
      rw [torusDistance_comm]
      exact hAnchor j
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    linarith only [torusDistance_triangle L a (center j) (anchor j), hNear, hReverse]
  have hM : 0 ≤ M := (hNonneg a).trans (hBound a)
  have hPartition := deletionSingleSite_partition_ge (μ := (volume : Measure (Torus L)))
    nearby B hInt hNorm (fun j _ ↦ measurableSet_deletionTorusExclusionBall L (center j) s)
    (fun j _ ↦ volume_deletionTorusExclusionBall_le L (center j) hs) hM
    (Eventually.of_forall hBound)
  change (∫ z, Croute.indicator (Cfixed.indicator h) z) ∈ _
  rw [hRestricted]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hCard) (by positivity)) hM) 1).trans hPartition
  · rw [← hNorm]
    exact integral_mono
      (hInt.indicator (measurableSet_deletionRetainedFixedAllowed L nearby center s)) hInt
      (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun z _ ↦ hNonneg z))

end
end BoseEinstein
