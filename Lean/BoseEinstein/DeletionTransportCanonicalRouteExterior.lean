import BoseEinstein.DeletionTransportCanonicalRetainedBase
import BoseEinstein.DeletionTransportSubperiodRouteUnary

/-! # The physical route-section exterior cap for the accepted moment -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) {β : ℝ} (hβ : 0 < β)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "paired" => canonicalSubperiodPairedArmFactor b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "raw" => canonicalSubperiodRouteUnary b v hβ τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The actual retained Gibbs law supplies the route-section exclusion cap
in the accepted second moment. The already exposed labels enter the same
physical cap as the exterior of either sampled route. -/
theorem canonicalSubperiodFrozenTorusRoute_exteriorCap_ae
    (e : Obs) (hPins : CanonicalSubperiodFrozenIncomingPins b (t := β) F e)
    (hr : 0 < radius) (R : Finset Live)
    (z : {i // i ∉ R} → Pos) (hz : ∀ j, paired e j.val (z j) ≠ 0)
    (S : Finset R) {M : ℝ}
    (hf : DeletionGibbsUnaryBounds volume M (fun i : R ↦ fun (_ : Unit) ↦ raw e i.val)) :
    let μ := (volume : Measure Pos)
    let fixed := (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
    let center := Sum.elim (fun j : F ↦ e.1.2 j) z
    let W := deletionFrozenTorusWeight b.side clearance fixed center (fun i : R ↦ raw e i.val)
    let split := splitConfinedGroups (fun _ : R ↦ Pos) S
    ∀ᵐ y ∂deletionExteriorMeasure (Measure.pi (fun _ : {i // i ∉ S} ↦ μ))
        (Measure.pi (fun _ : S ↦ μ)) (W ∘ split.symm),
      ∀ i : S, (deletionRouteLocalCenters b.side radius S fixed center y
        (canonicalSubperiodRouteArmAnchor b τ σ F e i.val.val 0)).card ≤ visitorCap + anchorCap := by
  intro μ fixed center W split
  let allowed := deletionRetainedFixedAllowed b.side fixed center clearance
  let f (i : R) := allowed.indicator (raw e i.val)
  let bad (x y : Pos) := torusDistance b.side x y ≤ clearance
  have hBad : MeasurableSet {p : Pos × Pos | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hAllowed := measurableSet_deletionRetainedFixedAllowed b.side fixed center clearance
  have hSupport (i : R) (x : Pos) (hx : f i x ≠ 0) : paired e i.val x ≠ 0 := by
    intro h
    exact hx (by simp [f, canonicalSubperiodRouteUnary, deletionNormalizedDensity, h])
  obtain ⟨hMeas, _, hNonneg⟩ := deletionCompleteGibbsWeight_properties (μ := μ) bad hBad f
    (fun i ↦ (hf.measurable i ()).indicator hAllowed)
    (fun i ↦ (hf.integrable i ()).indicator hAllowed)
    (fun i x ↦ Set.indicator_nonneg (fun y _ ↦ hf.nonneg i () y) x)
  have hW : W = deletionCompleteGibbsWeight bad f := by
    unfold W deletionFrozenTorusWeight f allowed deletionRetainedFixedAllowed
    rfl
  rw [hW]
  simpa only [μ, split, fixed, center, canonicalSubperiodRouteArmAnchor_zero] using
    canonicalSubperiodRetainedRouteExteriorCap_ae b v hβ τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e hPins hr R z hz S bad f hSupport hMeas hNonneg

end
end BoseEinstein
