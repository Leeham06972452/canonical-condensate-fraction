import BoseEinstein.DeletionTransportSubperiodRouteCaps
import BoseEinstein.DeletionTransportAcceptedTorusMixture

/-! # Normalized torus base law of the canonical retained positions -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal
open private measurable_deletionRetainedPositionWeight from BoseEinstein.DeletionTransportRetainedConditional

noncomputable section

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "paired" => canonicalSubperiodPairedArmFactor b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "unary" => canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- The canonical retained Gibbs kernel, after the nonretained marks are
exposed, is the frozen-mask torus base in the actual accepted-mixture theorem.
Each raw paired factor can be given unit mass before the fixed masks, since
its positive scaling cancels in the resulting Gibbs law. -/
theorem canonicalSubperiodRetainedConditional_eq_frozenTorusWeight
    (R : Finset Live) (e : Obs) (z : {i // i ∉ R} → Pos)
    (hMass : ∀ i : R, (∫ x, (paired e i.val x).toReal) ≠ 0) :
    let μ := (volume : Measure Pos)
    let μR := Measure.pi (fun _ : R ↦ μ)
    let bad := fun x y : Pos ↦ torusDistance b.side x y ≤ clearance
    let fixed := (Finset.univ : Finset (F ⊕ {i // i ∉ R}))
    let center := Sum.elim (fun k : F ↦ e.1.2 k) z
    let f := fun i : R ↦ deletionNormalizedDensity μ (fun x ↦ (paired e i.val x).toReal)
    let W := deletionFrozenTorusWeight b.side clearance fixed center f
    deletionExteriorConditional μR (deletionRetainedPositionWeight R bad (unary e)) z =
      μR.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μR W u)) := by
  intro μ μR bad fixed center f W
  let raw (i : R) (x : Pos) := (paired e i.val x).toReal
  let mass (i : R) := ∫ x, raw i x ∂μ
  let mask := (⋃ k ∈ fixed, deletionTorusExclusionBall b.side (center k) clearance)ᶜ
  have hFixed : canonicalSubperiodFixedAllowed b F clearance e =
      (⋃ j : F, deletionTorusExclusionBall b.side (e.1.2 j) clearance)ᶜ := by
    ext x
    simp [canonicalSubperiodFixedAllowed, deletionTorusExclusionBall, torusDistance_comm b.side x]
  have hUnion : mask = (⋃ j : {i // i ∉ R},
      deletionTorusExclusionBall b.side (z j) clearance)ᶜ ∩ canonicalSubperiodFixedAllowed b F clearance e := by
    rw [hFixed]
    ext x
    simp only [mask, fixed, Finset.mem_univ, Set.iUnion_true, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_inter_iff, center, not_exists]
    constructor
    · intro h
      exact ⟨fun j ↦ h (Sum.inr j), fun j ↦ h (Sum.inl j)⟩
    · rintro ⟨hR, hF⟩ (j | j)
      · exact hF j
      · exact hR j
  have hMasked (i : R) : deletionRetainedPositionUnary R bad (unary e) z i =
      mask.indicator (raw i) := by
    rw [deletionRetainedPositionUnary, deletionRetainedPositionMask_torus, hUnion,
      ← Set.indicator_indicator]
    rfl
  have hUnary (i : R) (x : Pos) :
      deletionRetainedPositionUnary R bad (unary e) z i x = mass i * mask.indicator (f i) x := by
    rw [hMasked]
    by_cases hx : x ∈ mask
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      change raw i x = mass i * (raw i x / mass i)
      rw [← mul_div_assoc, mul_comm (mass i), mul_div_cancel_right₀ _ (hMass i)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hWeight (w : R → Pos) : deletionRetainedPositionWeight R bad (unary e) (z, w) =
      (∏ i, mass i) * W w := by
    unfold W deletionRetainedPositionWeight deletionFrozenTorusWeight deletionCompleteGibbsWeight
      deletionPositionGibbsWeight
    simp_rw [hUnary, Finset.prod_mul_distrib, mul_assoc]
    rfl
  have hMeasUnary (i : Live) : Measurable (unary e i) := by
    have hJoint : Measurable (fun p : Obs × Pos ↦ unary p.1 i p.2) :=
      measurable_canonicalSubperiodRetainedUnary b v hr τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill i
    have hPoint : Measurable (fun x : Pos ↦ (e, x)) := measurable_const.prodMk measurable_id
    change Measurable ((fun p : Obs × Pos ↦ unary p.1 i p.2) ∘ fun x : Pos ↦ (e, x))
    exact hJoint.comp hPoint
  have hMeasMask : MeasurableSet {q : Pos × Pos | bad q.1 q.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hMeas := measurable_deletionRetainedPositionWeight R bad hMeasMask (unary e) hMeasUnary
  rw [deletionExteriorConditional_apply μR hMeas]
  congr 1
  funext w
  have hW : (fun w ↦ deletionRetainedPositionWeight R bad (unary e) (z, w)) =
      fun w ↦ (∏ i, mass i) * W w := funext hWeight
  rw [hW, deletionNormalizedDensity_const_mul μR W (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hMass i)]

end
end BoseEinstein
