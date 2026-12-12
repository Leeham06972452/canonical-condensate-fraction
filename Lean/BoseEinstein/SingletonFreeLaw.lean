import BoseEinstein.SingletonInteraction
import BoseEinstein.IdentityZeroWinding
import BoseEinstein.CycleHeatDecay

/-!
# Free singleton mass and position marginals

The free insertion measure includes all torus windings. Its total
mass is the one-particle heat trace. At every point of either branch,
its position marginal is proportional to Haar volume.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

theorem measurePreserving_singletonConfiguration_apply (b : Box) :
    MeasurePreserving (fun X : Configuration (b.withParticles 1) ↦ X 0) volume volume :=
  volume_preserving_funUnique (Fin 1) (Torus b.side)

private theorem lintegral_freeLoopBranchWeight (b : Box) (t : ℝ) (p : LabelledEndpoints b) :
    (∫⁻ r, freeLoopBranchWeight b t p r ∂loopBranchReference b) =
      bridgeEndpointKernel b t (fun _ ↦ 1) p := by
  let F (n : Direction b → ℤ) := displacementPDF b t (windingDisplacement b p n)
  change (∫⁻ r, F r.1 ∂Measure.count.prod (coordinateBridge b.particles)) = _
  rw [(measurePreserving_fst (μ := (Measure.count : Measure (Direction b → ℤ)))
    (ν := coordinateBridge b.particles)).lintegral_comp (measurable_of_countable F), lintegral_count]
  unfold bridgeEndpointKernel
  simp only [bridgeWeightAverage, lintegral_const, measure_univ, mul_one, F]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem freeSingletonLoopMeasure_univ (b : Box) {t : ℝ} (ht : 0 < t) :
    freeSingletonLoopMeasure b t univ =
      ENNReal.ofReal b.volume * freeTorusHeatKernel b.side (t + t) 0 0 := by
  let A := b.withParticles 1
  let V := (volume : Measure (Configuration A))
  let μ := loopBranchReference A
  let K := freeTorusHeatKernel b.side t
  let B (p : LabelledEndpoints A) := K (p.1 0) (p.2 0) * K (p.1 0) (p.2 0)
  have hVol : V univ = ENNReal.ofReal b.volume := by
    simpa only [V, A, Box.withParticles, Box.volume, pow_one] using configuration_volume_univ A
  have hK : Measurable (fun q : Torus b.side × Torus b.side ↦ K q.1 q.2) :=
    measurable_freeTorusHeatKernel b.side t
  have hB : Measurable B := by
    let D (X : Configuration A) : Torus b.side := X 0
    let E (p : LabelledEndpoints A) := (D p.1, D p.2)
    let K' (q : Torus b.side × Torus b.side) := K q.1 q.2
    have hD : Measurable D := (measurePreserving_singletonConfiguration_apply b).measurable
    have hE : Measurable E := hD.prodMap hD
    have hK' : Measurable K' := hK
    have hEK : Measurable (K' ∘ E) := hK'.comp hE
    change Measurable ((K' ∘ E) * (K' ∘ E))
    exact hEK.mul hEK
  have hInner (p : LabelledEndpoints A) :
      (∫⁻ r : LoopBranch A × LoopBranch A, freeLoopSampleWeight A t 1 (p, r) ∂μ.prod μ) = B p := by
    have hW : Measurable (freeLoopBranchWeight A t p) := by
      let F (n : Direction A → ℤ) := displacementPDF A t (windingDisplacement A p n)
      change Measurable (F ∘ (Prod.fst : LoopBranch A → (Direction A → ℤ)))
      exact (measurable_of_countable F).comp measurable_fst
    change (∫⁻ r : LoopBranch A × LoopBranch A, freeLoopBranchWeight A t p r.1 *
      freeLoopBranchWeight A t p r.2 ∂μ.prod μ) = _
    rw [lintegral_prod_mul hW.aemeasurable hW.aemeasurable]
    have hInt : (∫⁻ r, freeLoopBranchWeight A t p r ∂μ) = K (p.1 0) (p.2 0) := by
      rw [show μ = loopBranchReference A from rfl, lintegral_freeLoopBranchWeight,
        bridgeEndpointKernel_const_one_eq_prod]
      exact Fin.prod_univ_one _
    rw [hInt]
  calc
    _ = ∫⁻ p : LabelledEndpoints A, ∫⁻ r : LoopBranch A × LoopBranch A,
        freeLoopSampleWeight A t 1 (p, r) ∂μ.prod μ ∂EndpointVolume A := by
      change ((loopPathReference A).withDensity (freeLoopSampleWeight A t 1)) univ = _
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_prod _ (measurable_freeLoopSampleWeight A t 1).aemeasurable
    _ = ∫⁻ p : LabelledEndpoints A, B p ∂EndpointVolume A := lintegral_congr hInner
    _ = ∫⁻ X : Configuration A, ∫⁻ Y : Configuration A, B (X, Y) ∂V ∂V :=
      lintegral_prod B hB.aemeasurable
    _ = ∫⁻ _X : Configuration A, freeTorusHeatKernel b.side (t + t) 0 0 ∂V := by
      apply lintegral_congr
      intro X
      let Z (y : Torus b.side) := (X 0, y)
      let K' (q : Torus b.side × Torus b.side) := K q.1 q.2
      have hZ : Measurable Z := measurable_const.prodMk measurable_id
      have hK' : Measurable K' := hK
      have hKZ : Measurable (K' ∘ Z) := hK'.comp hZ
      have hD : Measurable ((K' ∘ Z) * (K' ∘ Z)) := hKZ.mul hKZ
      have hMap := (measurePreserving_singletonConfiguration_apply b).lintegral_comp hD
      calc
        _ = ∫⁻ y : Torus b.side, K (X 0) y * K (X 0) y := hMap
        _ = _ := by
          have heq (y : Torus b.side) : K (X 0) y * K (X 0) y = K (X 0) y * K y (X 0) :=
            congrArg (K (X 0) y * ·) (freeTorusHeatKernel_symm b.side t (X 0) y)
          simp_rw [heq]
          change (∫⁻ y, freeTorusHeatKernel b.side t (X 0) y * freeTorusHeatKernel b.side t y (X 0)) = _
          rw [lintegral_freeTorusHeatKernel_convolution b.side ht ht]
          simp only [freeTorusHeatKernel, sub_self]
    _ = _ := by rw [lintegral_const, hVol, mul_comm]

theorem freeSingletonLoopMeasure_isFinite (b : Box) {t : ℝ} (ht : 0 < t) :
    IsFiniteMeasure (freeSingletonLoopMeasure b t) := by
  constructor
  rw [freeSingletonLoopMeasure_univ b ht]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (freeTorusHeatKernel_ne_top b.side (add_pos ht ht) 0 0).lt_top

theorem freeSingletonLoopMeasure_univ_lower (b : Box) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (b.volume * (Real.sqrt (4 * Real.pi * (t + t)))⁻¹ ^ 3) ≤
      freeSingletonLoopMeasure b t univ := by
  rw [← freeSingletonLoopMeasure_matchingWindings b ht]
  exact measure_mono (subset_univ _)

theorem freeSingletonLoopMeasure_univ_pos (b : Box) {t : ℝ} (ht : 0 < t) :
    0 < freeSingletonLoopMeasure b t univ :=
  (ENNReal.ofReal_pos.mpr (mul_pos b.volume_pos (pow_pos
    (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 4 * Real.pi * (t + t)))) 3))).trans_le
      (freeSingletonLoopMeasure_univ_lower b ht)

theorem exists_freeSingletonLoopMeasure_univ_upper {t : ℝ} (ht : 0 < t) :
    ∃ C > (0 : ℝ), ∀ b : Box, 1 ≤ b.side.val →
      (freeSingletonLoopMeasure b t univ).toReal ≤ C * b.volume := by
  obtain ⟨C, c, q, hC, _, hq, hq₁, h⟩ := exists_cycleHeat_exponential_envelope (add_pos ht ht)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨2 * C, by positivity, fun b hL ↦ ?_⟩
  have hbound := h b.side hL 1 Nat.one_pos 0 0
  have hD : Real.exp (-(c * torusDistance b.side 0 0)) = 1 := by
    have hzero : torusDistance b.side 0 0 = 0 := by simp [torusDistance]
    rw [hzero, mul_zero, neg_zero, Real.exp_zero]
  simp only [Nat.cast_one, one_mul, pow_one, neg_mul, hD, mul_one] at hbound
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (mul_nonneg hC.le hq.le)] at hr
  rw [freeSingletonLoopMeasure_univ b ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal b.volume_pos.le, mul_comm b.volume]
  apply mul_le_mul_of_nonneg_right _ b.volume_pos.le
  nlinarith

private def singletonRelativeEndpoints (b : Box) : LabelledEndpoints b ≃ᵐ LabelledEndpoints b where
  toFun q := (q.1, q.2 - q.1)
  invFun q := (q.1, q.2 + q.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)

private theorem singletonRelativeEndpoints_preserving (b : Box) :
    MeasurePreserving (singletonRelativeEndpoints b) (EndpointVolume b) (EndpointVolume b) := by
  let V := (volume : Measure (Configuration b))
  let _ : IsFiniteMeasure V := ⟨by rw [configuration_volume_univ b]; exact ENNReal.ofReal_lt_top⟩
  exact (MeasurePreserving.id V).skew_product (g := fun X Y : Configuration b ↦ Y - X)
    (measurable_snd.sub measurable_fst)
    (Filter.Eventually.of_forall (fun X ↦ (measurePreserving_configuration_sub b X).map_eq))

private abbrev SingletonShape (b : Box) :=
  Configuration (b.withParticles 1) × (LoopBranch (b.withParticles 1) × LoopBranch (b.withParticles 1))

private def singletonOriginSplit (b : Box) :
    LoopPathSample (b.withParticles 1) ≃ᵐ Configuration (b.withParticles 1) × SingletonShape b :=
  ((singletonRelativeEndpoints (b.withParticles 1)).prodCongr (MeasurableEquiv.refl _)).trans
    MeasurableEquiv.prodAssoc

private def singletonShapeReference (b : Box) : Measure (SingletonShape b) :=
  let A := b.withParticles 1
  volume.prod ((loopBranchReference A).prod (loopBranchReference A))

set_option synthInstance.maxHeartbeats 100000 in
private theorem singletonShapeReference_sfinite (b : Box) :
    SFinite (singletonShapeReference b) := by
  let A := b.withParticles 1
  let V := (volume : Measure (Configuration A))
  let _ : IsFiniteMeasure V := ⟨by rw [configuration_volume_univ A]; exact ENNReal.ofReal_lt_top⟩
  let γ := (Measure.count : Measure (Direction A → ℤ))
  let ξ := coordinateBridge A.particles
  let _ : SFinite γ := inferInstanceAs (SFinite (Measure.count : Measure (Direction A → ℤ)))
  let _ : SFinite ξ := inferInstanceAs (SFinite (coordinateBridge A.particles))
  let _ : SFinite (loopBranchReference A) := Measure.prod.instSFinite (μ := γ) (ν := ξ)
  let _ : SFinite ((loopBranchReference A).prod (loopBranchReference A)) :=
    Measure.prod.instSFinite (μ := loopBranchReference A) (ν := loopBranchReference A)
  exact Measure.prod.instSFinite (μ := V) (ν := (loopBranchReference A).prod (loopBranchReference A))

private theorem singletonOriginSplit_preserving (b : Box) :
    MeasurePreserving (singletonOriginSplit b) (loopPathReference (b.withParticles 1))
      (volume.prod (singletonShapeReference b)) := by
  let A := b.withParticles 1
  let V := (volume : Measure (Configuration A))
  let μ := (loopBranchReference A).prod (loopBranchReference A)
  let _ : IsFiniteMeasure V := ⟨by rw [configuration_volume_univ A]; exact ENNReal.ofReal_lt_top⟩
  exact (measurePreserving_prodAssoc V V μ).comp
    ((singletonRelativeEndpoints_preserving A).prod (MeasurePreserving.id μ))

private def singletonShapeWeight (b : Box) (t : ℝ) (q : SingletonShape b) : ℝ≥0∞ :=
  freeLoopSampleWeight (b.withParticles 1) t 1 ((0, q.1), q.2)

private theorem measurable_singletonShapeWeight (b : Box) (t : ℝ) :
    Measurable (singletonShapeWeight b t) :=
  (measurable_freeLoopSampleWeight (b.withParticles 1) t 1).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private def singletonShapeMeasure (b : Box) (t : ℝ) : Measure (SingletonShape b) :=
  (singletonShapeReference b).withDensity (singletonShapeWeight b t)

private theorem singletonShapeMeasure_sfinite (b : Box) (t : ℝ) :
    SFinite (singletonShapeMeasure b t) := by
  let _ := singletonShapeReference_sfinite b
  unfold singletonShapeMeasure
  infer_instance

private theorem singletonOriginSplit_free_preserving (b : Box) (t : ℝ) :
    MeasurePreserving (singletonOriginSplit b) (freeSingletonLoopMeasure b t)
      (volume.prod (singletonShapeMeasure b t)) := by
  let E := singletonOriginSplit b
  let A := b.withParticles 1
  let V := (volume : Measure (Configuration A))
  let G (q : Configuration A × SingletonShape b) := singletonShapeWeight b t q.2
  have hE := singletonOriginSplit_preserving b
  have hG : Measurable G := (measurable_singletonShapeWeight b t).comp measurable_snd
  have h : freeLoopSampleWeight A t 1 = G ∘ E := by
    funext p
    change freeLoopSampleWeight A t 1 p =
      freeLoopSampleWeight A t 1 ((0, p.1.2 - p.1.1), p.2)
    have hW (n : Direction A → ℤ) : windingDisplacement A p.1 n =
        windingDisplacement A (0, p.1.2 - p.1.1) n := by
      unfold windingDisplacement
      simp only [sub_zero]
    simp only [freeLoopSampleWeight, freeLoopBranchWeight,
      show ∀ X : Configuration A, relabelConfiguration A 1 X = X from fun _ ↦ rfl, hW]
  let _ : IsFiniteMeasure V := ⟨by rw [configuration_volume_univ A]; exact ENNReal.ofReal_lt_top⟩
  let _ := singletonShapeReference_sfinite b
  refine ⟨E.measurable, ?_⟩
  change ((loopPathReference A).withDensity (freeLoopSampleWeight A t 1)).map E = _
  rw [h, map_withDensity_comp_of_preserving hE hG]
  exact (prod_withDensity_right (measurable_singletonShapeWeight b t)).symm

/-- Position of the free singleton on one of its two half-bridges. -/
def singletonBranchPosition (b : Box) (t : ℝ) (second : Bool) (u : Time)
    (η : LoopPathSample (b.withParticles 1)) : Torus b.side :=
  (if second then (singletonInsertedBranches b t η).2 else (singletonInsertedBranches b t η).1) u 0

theorem measurable_singletonBranchPosition (b : Box) (t : ℝ) (second : Bool) (u : Time) :
    Measurable (singletonBranchPosition b t second u) := by
  let P := ConfigurationPath 1 b.side
  let X := Configuration (b.withParticles 1)
  let F (ω : P) : X := ω u
  let E (x : X) : Torus b.side := x 0
  have hF : Continuous F := continuous_eval_const u
  have hE : Measurable E := (measurePreserving_singletonConfiguration_apply b).measurable
  have h : Measurable (E ∘ F) := hE.comp hF.measurable
  cases second with
  | false => exact h.comp (measurable_singletonInsertedBranches b t).fst
  | true => exact h.comp (measurable_singletonInsertedBranches b t).snd

private theorem singletonBranchPosition_origin_add (b : Box) (t : ℝ) (second : Bool) (u : Time)
    (q : Configuration (b.withParticles 1) × SingletonShape b) :
    singletonBranchPosition b t second u ((singletonOriginSplit b).symm q) =
      q.1 0 + singletonBranchPosition b t second u ((singletonOriginSplit b).symm (0, q.2)) := by
  let A := b.withParticles 1
  have hW (n : Direction A → ℤ) : windingDisplacement A (q.1, q.2.1 + q.1) n =
      windingDisplacement A (0, q.2.1 + 0) n := by
    unfold windingDisplacement
    simp only [add_sub_cancel_right, add_zero, sub_zero]
  dsimp only [A] at hW
  have hRoot (r : Configuration A × SingletonShape b) :
      (singletonOriginSplit b).symm r = ((r.1, r.2.1 + r.1), r.2.2) := rfl
  funext j
  cases second <;>
    simp only [singletonBranchPosition, Bool.false_eq_true, ite_false, ite_true,
      hRoot, singletonInsertedBranches, loopBranchPath, bridgeTrajectory, displaceConfiguration,
      ContinuousMap.coe_mk, hW, Pi.add_apply, Pi.zero_apply, zero_add]

theorem measurePreserving_torus_translate_singleton (L : SideLength) (a : Torus L) :
    MeasurePreserving (fun x : Torus L ↦ x + a) volume volume := by
  let _ : ∀ _ : Fin 3, (volume : Measure (AddCircle L.val)).IsAddHaarMeasure :=
    fun _ ↦ circleVolume_isAddHaarMeasure L
  let _ : (volume : Measure (Torus L)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
  let _ : (volume : Measure (Torus L)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  exact measurePreserving_add_right volume a

set_option maxHeartbeats 750000 in
theorem lintegral_freeSingletonLoopMeasure_position (b : Box) (t : ℝ) (second : Bool) (u : Time)
    {f : Torus b.side → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ η, f (singletonBranchPosition b t second u η) ∂freeSingletonLoopMeasure b t) =
      (freeSingletonLoopMeasure b t univ / ENNReal.ofReal b.volume) * ∫⁻ x, f x := by
  let A := b.withParticles 1
  let V := (volume : Measure (Configuration A))
  let E := singletonOriginSplit b
  let μ := singletonShapeMeasure b t
  let G (q : Configuration A × SingletonShape b) := f (singletonBranchPosition b t second u (E.symm q))
  have hE := singletonOriginSplit_free_preserving b t
  have hG : Measurable G := hf.comp ((measurable_singletonBranchPosition b t second u).comp E.symm.measurable)
  let _ : IsFiniteMeasure V := ⟨by rw [configuration_volume_univ A]; exact ENNReal.ofReal_lt_top⟩
  let _ := singletonShapeMeasure_sfinite b t
  have hVol : V univ = ENNReal.ofReal b.volume := by
    simpa only [V, A, Box.withParticles, Box.volume, pow_one] using configuration_volume_univ A
  have hMass : freeSingletonLoopMeasure b t univ = ENNReal.ofReal b.volume * μ univ := by
    calc
      _ = (V.prod μ) univ := by
        simpa only [preimage_univ] using hE.measure_preimage (s := univ) MeasurableSet.univ
      _ = _ := by rw [← univ_prod_univ, Measure.prod_prod, hVol]
  calc
    _ = ∫⁻ p, G (E p) ∂freeSingletonLoopMeasure b t := by
      apply lintegral_congr
      intro p
      simp only [G, MeasurableEquiv.symm_apply_apply]
    _ = ∫⁻ q, G q ∂V.prod μ := hE.lintegral_comp hG
    _ = ∫⁻ q, ∫⁻ X, G (X, q) ∂V ∂μ := lintegral_prod_symm' _ hG
    _ = ∫⁻ _q, (∫⁻ x, f x) ∂μ := by
      apply lintegral_congr
      intro q
      let a := singletonBranchPosition b t second u (E.symm (0, q))
      have hq : ∀ X : Configuration A, G (X, q) = f (X 0 + a) :=
        fun X ↦ congrArg f (singletonBranchPosition_origin_add b t second u (X, q))
      simp_rw [hq]
      exact ((measurePreserving_torus_translate_singleton b.side a).comp
        (measurePreserving_singletonConfiguration_apply b)).lintegral_comp hf
    _ = _ := by
      rw [lintegral_const, hMass, mul_comm (ENNReal.ofReal b.volume),
        ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr b.volume_pos).ne' ENNReal.ofReal_ne_top,
        mul_comm]

end
end BoseEinstein
