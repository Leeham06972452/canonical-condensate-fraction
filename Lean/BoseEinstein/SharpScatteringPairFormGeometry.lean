import BoseEinstein.TorusLocalPosition
import BoseEinstein.LocalGridMeasureAssembly
import BoseEinstein.CuttingPotentialTransplant
import BoseEinstein.InteractionEnergy

/-!
# Torus charts and disjointness for isolated scattering partners
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal

noncomputable section

/-- The torus ball defined by the Euclidean length of the wrapped displacement. -/
def scatteringTorusBall (L : SideLength) (z : Torus L) (l : ℝ) : Set (Torus L) :=
  {x | torusDistance L z x < l}

theorem measurableSet_scatteringTorusBall (L : SideLength) (z : Torus L) (l : ℝ) :
    MeasurableSet (scatteringTorusBall L z l) := by
  unfold scatteringTorusBall
  simp_rw [torusDistance_comm L z]
  exact measurableSet_lt (continuous_torusDistance_right L z).measurable measurable_const

private theorem measurePreserving_centeredPosition_restrict_ball (L : SideLength)
    {l : ℝ} (hl : l ≤ L.val / 2) :
    MeasurePreserving (centeredPosition L)
      ((volume : Measure (Torus L)).restrict (centeredPosition L ⁻¹' ball 0 l))
      ((volume : Measure Position).restrict (ball 0 l)) := by
  let Q : Set (Fin 3 → ℝ) := univ.pi fun _ ↦ Ioc (-L.val / 2) (-L.val / 2 + L.val)
  let f (x : Torus L) := WithLp.ofLp (centeredPosition L x)
  let e : (Fin 3 → ℝ) → Position := WithLp.toLp 2
  have hf : MeasurePreserving f (volume : Measure (Torus L)) ((volume : Measure (Fin 3 → ℝ)).restrict Q) := by
    change MeasurePreserving f (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
      ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).restrict Q)
    dsimp only [Q]
    rw [Measure.restrict_pi_pi]
    apply measurePreserving_pi
    intro j
    exact (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc L.val)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hSub : e ⁻¹' ball (0 : Position) l ⊆ Q := by
    intro x hx j _
    have hNorm : ‖e x‖ < l := by simpa only [mem_preimage, mem_ball, dist_zero_right] using hx
    have hAbs : |x j| < L.val / 2 := ((abs_position_apply_le_norm (e x) j).trans_lt hNorm).trans_le hl
    have hSide := abs_lt.mp hAbs
    exact ⟨by linarith only [hSide.1], by linarith only [hSide.2]⟩
  have hBall : MeasurableSet (ball (0 : Position) l) := measurableSet_ball
  have hF := hf.restrict_preimage (he.measurable hBall)
  rw [Measure.restrict_restrict_of_subset hSub] at hF
  have hComp := (he.restrict_preimage hBall).comp hF
  exact hComp

/-- The centered Euclidean chart preserves unnormalized volume on balls
of radius at most half the torus side. -/
theorem measurePreserving_torusProjectLocalPosition_scatteringBall (L : SideLength)
    (z : Torus L) {l : ℝ} (hl : l ≤ L.val / 2) :
    MeasurePreserving (torusProjectLocalPosition L z)
      ((volume : Measure Position).restrict (ball 0 l))
      ((volume : Measure (Torus L)).restrict (scatteringTorusBall L z l)) := by
  have hTranslate := measurePreserving_add_right (volume : Measure (Torus L)) (-z)
  have hLift := measurePreserving_centeredPosition_restrict_ball L hl
  have hPre : (fun x : Torus L ↦ x + -z) ⁻¹' (centeredPosition L ⁻¹' ball (0 : Position) l) =
      scatteringTorusBall L z l := by
    ext x
    change centeredPosition L (x + -z) ∈ ball 0 l ↔ torusDistance L z x < l
    rw [← sub_eq_add_neg, mem_ball, dist_zero_right]
    exact (congrArg (· < l) (norm_torusLocalPosition L z x)).to_iff
  have hLoc := hLift.comp (hTranslate.restrict_preimage (hLift.measurable measurableSet_ball))
  rw [hPre] at hLoc
  have hLoc' : MeasurePreserving (torusLocalPosition L z)
      ((volume : Measure (Torus L)).restrict (scatteringTorusBall L z l))
      ((volume : Measure Position).restrict (ball 0 l)) := by
    have hEq : centeredPosition L ∘ (fun x : Torus L ↦ x + -z) = torusLocalPosition L z := by
      funext x
      simp only [comp_apply, torusLocalPosition, sub_eq_add_neg]
    rwa [hEq] at hLoc
  have hMeas : Measurable (torusProjectLocalPosition L z) := by
    have hCont : Continuous (torusProjectLocalPosition L z) := continuous_pi fun j ↦
      ((AddCircle.continuous_mk' L.val).comp (PiLp.continuous_apply 2 _ j)).add continuous_const
    exact hCont.measurable
  refine ⟨hMeas, ?_⟩
  rw [← hLoc'.map_eq, Measure.map_map hMeas hLoc'.measurable]
  rw [show torusProjectLocalPosition L z ∘ torusLocalPosition L z = id from
    funext (torusProjectLocalPosition_torusLocalPosition L z), Measure.map_id]

theorem integral_torusProjectLocalPosition_scatteringBall_eq (L : SideLength) (z : Torus L)
    {l : ℝ} (hl : l ≤ L.val / 2) (F : Torus L → ℝ) (hF : Measurable F) :
    (∫ x in ball (0 : Position) l, F (torusProjectLocalPosition L z x)) =
      ∫ x in scatteringTorusBall L z l, F x := by
  have h := measurePreserving_torusProjectLocalPosition_scatteringBall L z hl
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hF.aestronglyMeasurable).symm

theorem volume_scatteringTorusBall_eq (L : SideLength) (z : Torus L)
    {l : ℝ} (hl : l ≤ L.val / 2) :
    volume (scatteringTorusBall L z l) = volume (ball (0 : Position) l) := by
  have h := measurePreserving_torusProjectLocalPosition_scatteringBall L z hl
  have hVol := congrArg (fun (μ : Measure (Torus L)) ↦ μ univ) h.map_eq
  simpa only [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ] using hVol.symm

/-- The centered unperiodized potential is dominated by the directed
torus potential term, with the same factor `1/2`. -/
theorem scatteringPotentialDensity_le_periodized (L : SideLength) (v : BoundedRepulsion)
    (z : Torus L) (x : Position) (ψ : Torus L → ℂ) :
    v.value x / 2 * ‖ψ (torusProjectLocalPosition L z x)‖ ^ 2 ≤
      v.periodize L (torusProjectLocalPosition L z x - z) / 2 *
        ‖ψ (torusProjectLocalPosition L z x)‖ ^ 2 := by
  have hX : torusProjectLocalPosition L z x - z = fun d ↦ ((x d : ℝ) : AddCircle L.val) := by
    funext d
    change ((x d : ℝ) : AddCircle L.val) + z d - z d = (x d : ℝ)
    exact add_sub_cancel_right _ _
  rw [hX]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (boundedRepulsion_le_periodize_coe v L (WithLp.ofLp x)) (by norm_num)) (sq_nonneg _)

/-- The partners farther than `2*l` from every other partner in the bath. -/
def isolatedTorusScatteringPartners {ι : Type*} (L : SideLength)
    (s : Finset ι) (Y : ι → Torus L) (l : ℝ) : Finset ι :=
  s.filter fun j ↦ ∀ k ∈ s, k ≠ j → 2 * l < torusDistance L (Y j) (Y k)

theorem disjoint_scatteringTorusBall_of_isolated {ι : Type*} (L : SideLength)
    {s : Finset ι} {Y : ι → Torus L} {l : ℝ} {j k : ι}
    (hj : j ∈ isolatedTorusScatteringPartners L s Y l) (hk : k ∈ s) (hjk : j ≠ k) :
    Disjoint (scatteringTorusBall L (Y j) l) (scatteringTorusBall L (Y k) l) := by
  have hGap := (Finset.mem_filter.mp hj).2 k hk hjk.symm
  refine Set.disjoint_left.mpr (fun x hxj hxk ↦ ?_)
  change torusDistance L (Y j) x < l at hxj
  change torusDistance L (Y k) x < l at hxk
  rw [torusDistance_comm L (Y k) x] at hxk
  linarith only [hGap, hxj, hxk, torusDistance_triangle L (Y j) x (Y k)]

/-- The doubled balls used in the derivative estimates have the same
volume packing bound on the torus as in Euclidean three-space. -/
theorem card_isolatedTorusScatteringPartners_double_le {ι : Type*} (L : SideLength)
    (s : Finset ι) (Y : ι → Torus L) {l : ℝ} (hl : 0 < l) (hSmall : 3 * l ≤ L.val / 2)
    (x : Torus L) :
    ((isolatedTorusScatteringPartners L s Y l).filter
      (fun j ↦ torusDistance L (Y j) x ≤ 2 * l)).card ≤ 27 := by
  let t := (isolatedTorusScatteringPartners L s Y l).filter (fun j ↦ torusDistance L (Y j) x ≤ 2 * l)
  let B (j : ι) := scatteringTorusBall L (Y j) l
  have hDisj : PairwiseDisjoint (↑t : Set ι) B := by
    intro j hj k hk hjk
    exact disjoint_scatteringTorusBall_of_isolated L (Finset.mem_filter.mp hj).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1 hjk
  have hSub : (⋃ j ∈ t, B j) ⊆ scatteringTorusBall L x (3 * l) := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨j, hj⟩
    rcases mem_iUnion.mp hj with ⟨hjt, hzj⟩
    have hxj := (Finset.mem_filter.mp hjt).2
    rw [torusDistance_comm L (Y j) x] at hxj
    change torusDistance L (Y j) z < l at hzj
    change torusDistance L x z < 3 * l
    linarith only [hxj, hzj, torusDistance_triangle L x (Y j) z]
  let k : ℝ := Real.pi * 4 / 3
  have hk : 0 < k := by dsimp [k]; positivity
  have hVol (z : Torus L) {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ L.val / 2) :
      volume (scatteringTorusBall L z r) = ENNReal.ofReal (r ^ 3 * k) := by
    rw [volume_scatteringTorusBall_eq L z hR, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_mul (pow_nonneg hr _), ENNReal.ofReal_pow hr]
  have hPack := measure_mono (μ := (volume : Measure (Torus L))) hSub
  rw [measure_biUnion_finset hDisj (fun _ _ ↦ measurableSet_scatteringTorusBall L _ _),
    hVol x (by positivity) hSmall] at hPack
  have hHalf : l ≤ L.val / 2 := by linarith only [hSmall, hl.le]
  simp only [B, hVol _ hl.le hHalf, Finset.sum_const, nsmul_eq_mul] at hPack
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPack
  have hR : 0 ≤ (3 * l) ^ 3 * k := by positivity
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hl.le 3) hk.le), ENNReal.toReal_ofReal hR] at hReal
  have hBound : (t.card : ℝ) * (l ^ 3 * k) ≤ 27 * (l ^ 3 * k) := hReal.trans_eq (by ring)
  exact_mod_cast le_of_mul_le_mul_right hBound (mul_pos (pow_pos hl _) hk)

/-- A position gradient can be spent once over the disjoint isolated balls. -/
theorem sum_setIntegral_scatteringTorusBall_le {ι : Type*} (L : SideLength)
    (s : Finset ι) (Y : ι → Torus L) (l : ℝ) {F : Torus L → ℝ}
    (hF : Integrable F) (hF₀ : ∀ x, 0 ≤ F x) :
    (∑ j ∈ isolatedTorusScatteringPartners L s Y l,
      ∫ x in scatteringTorusBall L (Y j) l, F x) ≤ ∫ x, F x := by
  let J := isolatedTorusScatteringPartners L s Y l
  let B (j : ι) := scatteringTorusBall L (Y j) l
  have hOverlap (x : Torus L) : (J.filter fun j ↦ x ∈ B j).card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun j hj k hk ↦ ?_)
    by_contra hne
    have hj' := Finset.mem_filter.mp hj
    have hk' := Finset.mem_filter.mp hk
    exact Set.disjoint_left.mp (disjoint_scatteringTorusBall_of_isolated L hj'.1
      (Finset.mem_filter.mp hk'.1).1 hne) hj'.2 hk'.2
  simpa only [Nat.cast_one, one_mul] using sum_setIntegral_le_of_card_overlap J B
    (fun j ↦ measurableSet_scatteringTorusBall L (Y j) l) F hF hF₀ 1 hOverlap

/-- The sum of unperiodized potential costs on the centered scattering
balls is dominated by the full sum of potential costs for this position. -/
theorem sum_scatteringTorusSlice_ball_potential_le {ι : Type*} (L : SideLength)
    (s : Finset ι) (Y : ι → Torus L) {l : ℝ} (hl : l ≤ L.val / 2)
    (v : BoundedRepulsion) (ψ : Torus L → ℂ) (hψ : Measurable ψ)
    (hψ₂ : Integrable (fun x ↦ ‖ψ x‖ ^ 2)) :
    (∑ j ∈ isolatedTorusScatteringPartners L s Y l,
      ∫ x in ball (0 : Position) l,
        v.value x / 2 * ‖ψ (torusProjectLocalPosition L (Y j) x)‖ ^ 2) ≤
      ∑ j ∈ s, ∫ x, v.periodize L (x - Y j) / 2 * ‖ψ x‖ ^ 2 := by
  let Q (j : ι) (x : Torus L) := v.periodize L (x - Y j) / 2 * ‖ψ x‖ ^ 2
  let J := isolatedTorusScatteringPartners L s Y l
  have hQ₀ (j : ι) (x : Torus L) : 0 ≤ Q j x :=
    mul_nonneg (div_nonneg (v.periodize_nonneg L _) (by norm_num)) (sq_nonneg _)
  have hQm (j : ι) : Measurable (Q j) :=
    (((v.measurable_periodize L).comp (measurable_id.sub_const _)).div_const _).mul (hψ.norm.pow_const _)
  obtain ⟨C, _, hC⟩ := v.periodize_bounded L
  have hQ (j : ι) : Integrable (Q j) := by
    refine (hψ₂.const_mul (C / 2)).mono' (hQm j).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hQ₀ j x)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hC _) (by norm_num)) (sq_nonneg _)
  have hOne (j : ι) :
      (∫ x in ball (0 : Position) l,
        v.value x / 2 * ‖ψ (torusProjectLocalPosition L (Y j) x)‖ ^ 2) ≤ ∫ x, Q j x := by
    let p := torusProjectLocalPosition L (Y j)
    have hp := measurePreserving_torusProjectLocalPosition_scatteringBall L (Y j) hl
    have hCart : Measurable (fun x ↦ v.value x / 2 * ‖ψ (p x)‖ ^ 2) :=
      (v.measurable.div_const _).mul ((hψ.comp hp.measurable).norm.pow_const _)
    have hDom (x : Position) : v.value x / 2 * ‖ψ (p x)‖ ^ 2 ≤ Q j (p x) :=
      scatteringPotentialDensity_le_periodized L v (Y j) x ψ
    have hUp := hp.integrable_comp_of_integrable (hQ j).integrableOn
    have hLow := hUp.mono' hCart.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (v.nonnegative x) (by norm_num)) (sq_nonneg _))]
      exact hDom x)
    calc
      _ ≤ ∫ x in ball (0 : Position) l, Q j (p x) :=
        integral_mono_ae hLow hUp (Eventually.of_forall hDom)
      _ = ∫ x in scatteringTorusBall L (Y j) l, Q j x :=
        integral_torusProjectLocalPosition_scatteringBall_eq L (Y j) hl (Q j) (hQm j)
      _ ≤ ∫ x, Q j x := setIntegral_le_integral (hQ j) (Eventually.of_forall (hQ₀ j))
  calc
    _ ≤ ∑ j ∈ J, ∫ x, Q j x := Finset.sum_le_sum fun j _ ↦ hOne j
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ ↦ integral_nonneg (hQ₀ j))

end
end BoseEinstein
