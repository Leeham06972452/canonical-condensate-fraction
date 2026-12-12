import BoseEinstein.WindingHeatSquare

/-!
# A winding label is the unique lift at a fixed pair of endpoints

At fixed start, the torus endpoint and its winding label give exactly
one Euclidean displacement. This change of variables preserves the
product of volume with the counting measure.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem windingDisplacement_injective (b : Box) (p : LabelledEndpoints b) :
    Function.Injective (windingDisplacement b p) := by
  intro m n h
  funext i
  have hi := congrFun h i
  change liftedCoordinate b.side (configurationFlat b (p.2 - p.1) i) + (m i : ℝ) * b.side.val =
    liftedCoordinate b.side (configurationFlat b (p.2 - p.1) i) + (n i : ℝ) * b.side.val at hi
  exact_mod_cast mul_right_cancel₀ b.side.property.ne' (add_left_cancel hi)

theorem existsUnique_windingDisplacement (b : Box) (p : LabelledEndpoints b)
    (z : ConfigurationDisplacement b) (h : displaceConfiguration b p.1 z = p.2) :
    ∃! n : Direction b → ℤ, windingDisplacement b p n = z := by
  have hN (i : Direction b) : ∃ n : ℤ,
      liftedCoordinate b.side (configurationFlat b (p.2 - p.1) i) + (n : ℝ) * b.side.val = z i := by
    let y := configurationFlat b (p.2 - p.1) i
    let x := liftedCoordinate b.side y
    have hx : (x : AddCircle b.side.val) = y := (AddCircle.equivIco b.side.val 0).symm_apply_apply y
    have hz : (z i : AddCircle b.side.val) = y := by
      have hi := congrFun (congrFun h i.1) i.2
      change p.1 i.1 i.2 + (z i : AddCircle b.side.val) = p.2 i.1 i.2 at hi
      change (z i : AddCircle b.side.val) = p.2 i.1 i.2 - p.1 i.1 i.2
      exact (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans hi)
    have hzero : ((z i - x : ℝ) : AddCircle b.side.val) = 0 := by
      rw [AddCircle.coe_sub, hz, hx, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := b.side.val) (x := z i - x)).mp hzero
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul] at hn
    change x + (n : ℝ) * b.side.val = z i
    linarith
  choose n hn using hN
  have he : windingDisplacement b p n = z := funext hn
  exact ⟨n, he, fun m hm ↦ windingDisplacement_injective b p (hm.trans he.symm)⟩

/-- Lift the displacement of an edge whose end and winding are integration variables. -/
def liftWindingEndpoint (b : Box) (X : Configuration b)
    (q : Configuration b × (Direction b → ℤ)) : ConfigurationDisplacement b :=
  windingDisplacement b (X, q.1) q.2

theorem measurable_liftWindingEndpoint_uncurry (b : Box) :
    Measurable (fun p : Configuration b × (Configuration b × (Direction b → ℤ)) ↦
      liftWindingEndpoint b p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have hX : Measurable (fun p : Configuration b × (Configuration b × (Direction b → ℤ)) ↦
      liftedCoordinate b.side (configurationFlat b (p.2.1 - p.1) i)) :=
    (measurable_liftedCoordinate b.side).comp ((measurable_pi_apply i).comp
      ((configurationFlat b).measurable.comp (measurable_snd.fst.sub measurable_fst)))
  have hn : Measurable (fun p : Configuration b × (Configuration b × (Direction b → ℤ)) ↦
      (p.2.2 i : ℝ) * b.side.val) :=
    ((measurable_of_countable (fun n : ℤ ↦ (n : ℝ))).comp
      ((measurable_pi_apply i).comp measurable_snd.snd)).mul_const _
  exact hX.add hn

set_option maxHeartbeats 400000 in
theorem liftWindingEndpoint_preserving (b : Box) (X : Configuration b) :
    MeasurePreserving (liftWindingEndpoint b X)
      ((volume : Measure (Configuration b)).prod (Measure.count : Measure (Direction b → ℤ))) volume := by
  let μ := (volume : Measure (Configuration b)).prod (Measure.count : Measure (Direction b → ℤ))
  let W := liftWindingEndpoint b X
  have hW : Measurable W :=
    (measurable_liftWindingEndpoint_uncurry b).comp (measurable_const.prodMk measurable_id)
  refine ⟨hW, ?_⟩
  ext S hS
  rw [Measure.map_apply hW hS]
  let F := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hS
  have hI : μ (W ⁻¹' S) = ∫⁻ q, F (W q) ∂μ := by
    have h : (fun q ↦ F (W q)) = (W ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext q
      by_cases hq : W q ∈ S <;> simp [F, hq]
    rw [h, lintegral_indicator (hW hS), lintegral_const, Measure.restrict_apply_univ, one_mul]
  calc
    μ (W ⁻¹' S) = ∫⁻ q, F (W q) ∂μ := hI
    _ = ∫⁻ Y : Configuration b, ∫⁻ n : Direction b → ℤ, F (W (Y, n)) ∂Measure.count :=
      lintegral_prod _ (hF.comp hW).aemeasurable
    _ = ∫⁻ z, F z := by
      simp_rw [lintegral_count]
      exact lintegral_sum_windingDisplacement_eq b X hF
    _ = _ := by
      dsimp only [F]
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, one_mul]

end
end BoseEinstein
