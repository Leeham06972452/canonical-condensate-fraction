import BoseEinstein.ShortCycleOccupationReroot
import BoseEinstein.ShortCycleOccupationIntegral
import BoseEinstein.SoftPathSplit
import BoseEinstein.FreePinnedPathLaw

/-!
# Re-rooting a closed torus bridge in a fixed winding sector

Rotating the centered noise and translating the spatial root preserve the
free bridge law integrated over its starting point. The integral of a
spatial test along the bridge is unchanged.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

theorem measurable_cyclicBridgeTime (r : Time) : Measurable (cyclicBridgeTime r) := by
  let a (s : Time) := (r : ℝ) + s
  have ha : Measurable a := continuous_subtype_val.measurable.const_add _
  have h₁ : MeasurableSet {s | a s ≤ 1} := measurableSet_le ha measurable_const
  have h : Measurable (fun s ↦ if a s ≤ 1 then a s else a s - 1) :=
    Measurable.ite h₁ ha (ha.sub_const 1)
  have he (s : Time) : ((cyclicBridgeTime r s : Time) : ℝ) =
      if a s ≤ 1 then a s else a s - 1 := by
    unfold cyclicBridgeTime a
    split <;> simp_all
  have h' : Measurable (fun s ↦ (cyclicBridgeTime r s : ℝ)) := by
    rw [funext he]
    exact h
  exact h'.subtype_mk

/-- Rotating time does not change an integral over one full period. -/
theorem integral_cyclicBridgeTime (f : Time → ℝ) (hf : Measurable f)
    {C : ℝ} (hbound : ∀ s, ‖f s‖ ≤ C) (hEnds : f 0 = f 1) (r : Time) :
    (∫ s : Time, f (cyclicBridgeTime r s)) = ∫ s : Time, f s := by
  let u : Time := ⟨1 - (r : ℝ), sub_nonneg.mpr r.property.2,
    by linarith [r.property.1]⟩
  have hPre (s : Time) : cyclicBridgeTime r (prefixTime u s) = suffixTime r s := by
    have hle : (r : ℝ) + (prefixTime u s : ℝ) ≤ 1 := by
      change (r : ℝ) + (1 - (r : ℝ)) * s ≤ 1
      linarith [mul_le_mul_of_nonneg_left s.property.2 (sub_nonneg.mpr r.property.2)]
    apply Subtype.ext
    rw [cyclicBridgeTime, dite_eq_left hle]
    rfl
  have hPost (s : Time) : f (cyclicBridgeTime r (suffixTime u s)) =
      f (prefixTime r s) := by
    have hv : (r : ℝ) + (suffixTime u s : ℝ) = 1 + (r : ℝ) * s := by
      change (r : ℝ) + (1 - (r : ℝ) + (1 - (1 - (r : ℝ))) * s) = 1 + (r : ℝ) * s
      ring
    by_cases h : (r : ℝ) + (suffixTime u s : ℝ) ≤ 1
    · have hz : (r : ℝ) * s = 0 := by
        linarith [mul_nonneg r.property.1 s.property.1]
      have he₁ : cyclicBridgeTime r (suffixTime u s) = 1 := by
        apply Subtype.ext
        rw [cyclicBridgeTime, dite_eq_left h]
        change (r : ℝ) + (suffixTime u s : ℝ) = 1
        linarith
      have he₀ : prefixTime r s = 0 := Subtype.ext hz
      rw [he₁, he₀, hEnds]
    · congr 1
      apply Subtype.ext
      rw [cyclicBridgeTime, dite_eq_right h]
      change (r : ℝ) + (suffixTime u s : ℝ) - 1 = (r : ℝ) * s
      linarith
  have hL := integral_time_split (f ∘ cyclicBridgeTime r) (hf.comp (measurable_cyclicBridgeTime r))
    (fun s ↦ hbound (cyclicBridgeTime r s)) u
  simp only [Function.comp_apply] at hL
  rw [← hL, ← integral_time_split f hf hbound r]
  simp only [hPre, hPost]
  change (1 - (r : ℝ)) * (∫ s, f (suffixTime r s)) +
    (1 - (1 - (r : ℝ))) * (∫ s, f (prefixTime r s)) = _
  ring

/-- A point of a torus bridge over a fixed integer displacement. -/
def torusWindingBridgePosition (L : SideLength) (t : ℝ) (n : Direction ⟨1, L⟩ → ℤ)
    (p : Torus L × CoordinatePaths 1) (s : Time) : Torus L :=
  bridgeTrajectory ⟨1, L⟩ t ((fun j ↦ (n j : ℝ) * L.val, p.2), fun _ ↦ p.1) s 0

theorem continuous_torusWindingBridgePosition (L : SideLength) (t : ℝ)
    (n : Direction ⟨1, L⟩ → ℤ) :
    Continuous (fun q : (Torus L × CoordinatePaths 1) × Time ↦
      torusWindingBridgePosition L t n q.1 q.2) := by
  let F (q : (Torus L × CoordinatePaths 1) × Time) : BridgeSample ⟨1, L⟩ :=
    ((fun j ↦ (n j : ℝ) * L.val, q.1.2), fun _ ↦ q.1.1)
  have hF : Continuous F := (continuous_const.prodMk continuous_fst.snd).prodMk
    (continuous_pi (fun _ ↦ continuous_fst.fst))
  exact (continuous_apply (0 : Fin 1)).comp
    (((continuous_bridgeTrajectory ⟨1, L⟩ t).comp hF).eval continuous_snd)

private theorem coe_winding_multiple (L : SideLength) (n : ℤ) :
    (((n : ℝ) * L.val : ℝ) : AddCircle L.val) = 0 :=
  (AddCircle.coe_eq_zero_iff (p := L.val)).mpr ⟨n, by rw [zsmul_eq_mul]⟩

private def rerootTorusWindingBridge (L : SideLength) (t : ℝ)
    (n : Direction ⟨1, L⟩ → ℤ) (r : Time) (p : Torus L × CoordinatePaths 1) :
    Torus L × CoordinatePaths 1 :=
  (torusWindingBridgePosition L t n p r, fun j ↦ cyclicBridgeIncrement r (p.2 j))

set_option maxHeartbeats 650000 in
private theorem rerootTorusWindingBridge_preserving (L : SideLength) (t : ℝ)
    (n : Direction ⟨1, L⟩ → ℤ) (r : Time) :
    MeasurePreserving (rerootTorusWindingBridge L t n r)
      ((volume : Measure (Torus L)).prod (coordinateBridge 1))
      ((volume : Measure (Torus L)).prod (coordinateBridge 1)) := by
  let μ : Measure (Torus L) := volume
  let ν := coordinateBridge 1
  let P (q : CoordinatePaths 1 × Torus L) := torusWindingBridgePosition L t n q.swap r
  have hP : Measurable P :=
    (continuous_torusWindingBridgePosition L t n).measurable.comp
      (measurable_swap.prodMk measurable_const)
  have hShift (β : CoordinatePaths 1) : MeasurePreserving (fun x ↦ P (β, x)) μ μ := by
    let d : Torus L := fun j ↦
      (((r : ℝ) * ((n (0, j) : ℝ) * L.val) + Real.sqrt (2 * t) * β (0, j) r : ℝ) :
        AddCircle L.val)
    exact measurePreserving_add_right μ d
  have hS : MeasurePreserving (fun q ↦ (q.1, P q)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hP
      (Eventually.of_forall fun β ↦ (hShift β).map_eq)
  have hR : MeasurePreserving (fun β : CoordinatePaths 1 ↦
      fun j ↦ cyclicBridgeIncrement r (β j)) ν ν := by
    refine ⟨measurable_pi_iff.mpr fun j ↦
      (cyclicBridgeIncrement_preserving r).measurable.comp (measurable_pi_apply j), ?_⟩
    unfold ν coordinateBridge
    rw [Measure.pi_map_pi (f := fun _ ↦ cyclicBridgeIncrement r)
      (fun _ ↦ (cyclicBridgeIncrement_preserving r).measurable.aemeasurable)]
    simp only [(cyclicBridgeIncrement_preserving r).map_eq]
  exact (Measure.measurePreserving_swap.comp ((hR.prod (MeasurePreserving.id μ)).comp hS)).comp
    Measure.measurePreserving_swap

private theorem torusWindingBridgePosition_reroot (L : SideLength) (t : ℝ)
    (n : Direction ⟨1, L⟩ → ℤ) (r s : Time) (p : Torus L × CoordinatePaths 1)
    (hEnd : ∀ j, p.2 j 1 = p.2 j 0) :
    torusWindingBridgePosition L t n (rerootTorusWindingBridge L t n r p) s =
      torusWindingBridgePosition L t n p (cyclicBridgeTime r s) := by
  funext j
  let d := (n (0, j) : ℝ) * L.val
  let f := p.2 (0, j)
  let c := Real.sqrt (2 * t)
  change p.1 j + (↑((r : ℝ) * d + c * f r) : AddCircle L.val) +
      (↑((s : ℝ) * d + c * cyclicBridgeIncrement r f s) : AddCircle L.val) =
    p.1 j + (↑((cyclicBridgeTime r s : ℝ) * d + c * f (cyclicBridgeTime r s)) : AddCircle L.val)
  rw [cyclicBridgeIncrement_apply r s f (hEnd (0, j)), add_assoc, ← AddCircle.coe_add]
  congr 1
  by_cases h : (r : ℝ) + s ≤ 1
  · have he : (cyclicBridgeTime r s : ℝ) = (r : ℝ) + s := by
      rw [cyclicBridgeTime, dite_eq_left h]
    apply congrArg (fun x : ℝ ↦ (x : AddCircle L.val))
    rw [he]
    ring
  · have he : (cyclicBridgeTime r s : ℝ) = (r : ℝ) + s - 1 := by
      rw [cyclicBridgeTime, dite_eq_right h]
    have hreal :
        (r : ℝ) * d + c * f r + ((s : ℝ) * d + c * (f (cyclicBridgeTime r s) - f r)) =
        (cyclicBridgeTime r s : ℝ) * d + c * f (cyclicBridgeTime r s) + d := by
      rw [he]
      ring
    rw [hreal, AddCircle.coe_add, coe_winding_multiple L (n (0, j)), add_zero]

/-- The normalized occupation of a torus probe under a fixed winding. -/
def torusWindingBridgeOccupation (L : SideLength) (t : ℝ) (n : Direction ⟨1, L⟩ → ℤ)
    (D : Set (Torus L)) (p : Torus L × CoordinatePaths 1) : ℝ :=
  ∫ s : Time, D.indicator (fun _ ↦ (1 : ℝ)) (torusWindingBridgePosition L t n p s)

theorem measurable_torusWindingBridgeOccupation (L : SideLength) (t : ℝ)
    (n : Direction ⟨1, L⟩ → ℤ) {D : Set (Torus L)} (hD : MeasurableSet D) :
    Measurable (torusWindingBridgeOccupation L t n D) :=
  ((measurable_const.indicator hD).comp
    (continuous_torusWindingBridgePosition L t n).measurable).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Time)) |>.measurable

private theorem torusWindingBridgePosition_endpoints (L : SideLength) (t : ℝ)
    (n : Direction ⟨1, L⟩ → ℤ) (p : Torus L × CoordinatePaths 1)
    (hEnd : ∀ j, p.2 j 0 = 0 ∧ p.2 j 1 = 0) :
    torusWindingBridgePosition L t n p 0 = p.1 ∧
      torusWindingBridgePosition L t n p 1 = p.1 := by
  constructor
  · funext j
    change p.1 j +
      (↑((0 : ℝ) * ((n (0, j) : ℝ) * L.val) + Real.sqrt (2 * t) * p.2 (0, j) 0) :
        AddCircle L.val) = p.1 j
    simp [hEnd]
  · funext j
    change p.1 j +
      (↑((1 : ℝ) * ((n (0, j) : ℝ) * L.val) + Real.sqrt (2 * t) * p.2 (0, j) 1) :
        AddCircle L.val) = p.1 j
    rw [one_mul, (hEnd (0, j)).2, mul_zero, add_zero, coe_winding_multiple, add_zero]

set_option maxHeartbeats 650000 in
/-- Under the spatially integrated bridge law, an occupation weight and
a test at any phase have the same integral as the test at the new root. -/
theorem lintegral_torusWindingBridgeOccupation_reroot (L : SideLength) (t a : ℝ)
    (n : Direction ⟨1, L⟩ → ℤ) {D : Set (Torus L)} (hD : MeasurableSet D)
    (r : Time) {g : Torus L → ℝ≥0∞} (hg : Measurable g) :
    let μ := (volume : Measure (Torus L)).prod (coordinateBridge 1)
    let W := fun p ↦ ENNReal.ofReal (Real.exp (a * t * torusWindingBridgeOccupation L t n D p))
    (∫⁻ p, g (torusWindingBridgePosition L t n p r) * W p ∂μ) =
      ∫⁻ p, g p.1 * W p ∂μ := by
  intro μ W
  let R := rerootTorusWindingBridge L t n r
  have hR := rerootTorusWindingBridge_preserving L t n r
  have hNoise : ∀ᵐ β : CoordinatePaths 1 ∂coordinateBridge 1,
      ∀ j, β j 0 = 0 ∧ β j 1 = 0 := by
    exact ae_all_iff.mpr (fun j ↦
      (measurePreserving_eval (fun _ : Direction ⟨1, L⟩ ↦ bridgeLaw) j).quasiMeasurePreserving.ae
        bridge_endpoints)
  have hEnd : ∀ᵐ p ∂μ, ∀ j, p.2 j 0 = 0 ∧ p.2 j 1 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hNoise
  have hW : Measurable W :=
    ((measurable_torusWindingBridgeOccupation L t n hD).const_mul (a * t)).exp.ennreal_ofReal
  calc
    _ = ∫⁻ p, g (R p).1 * W (R p) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hEnd] with p hp
      have hShift (s : Time) := torusWindingBridgePosition_reroot L t n r s p
        (fun j ↦ (hp j).2.trans (hp j).1.symm)
      let f (s : Time) := D.indicator (fun _ ↦ (1 : ℝ)) (torusWindingBridgePosition L t n p s)
      have hf : Measurable f := (measurable_const.indicator hD).comp
        ((continuous_torusWindingBridgePosition L t n).measurable.comp
          (measurable_const.prodMk measurable_id))
      have hF (s : Time) : ‖f s‖ ≤ 1 := by
        by_cases hs : torusWindingBridgePosition L t n p s ∈ D <;> simp [f, hs]
      obtain ⟨h₀, h₁⟩ := torusWindingBridgePosition_endpoints L t n p hp
      have hEq : f 0 = f 1 := by simp only [f, h₀, h₁]
      have hOcc : torusWindingBridgeOccupation L t n D (R p) =
          torusWindingBridgeOccupation L t n D p := by
        unfold torusWindingBridgeOccupation
        simp_rw [show ∀ s, torusWindingBridgePosition L t n (R p) s =
          torusWindingBridgePosition L t n p (cyclicBridgeTime r s) from hShift]
        exact integral_cyclicBridgeTime f hf hF hEq r
      change g (R p).1 * W p = g (R p).1 * W (R p)
      simp only [W, hOcc]
    _ = _ := hR.lintegral_comp ((hg.comp measurable_fst).mul hW)

end
end BoseEinstein
