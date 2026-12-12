import BoseEinstein.IdealAnnulusContinuum

/-!
# Limits of the continuum annular density

Sending the mass to zero on a fixed annulus is continuous in the inverse
temperature and mass. The omitted momentum contribution vanishes
uniformly when the inverse temperature is bounded below.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

private theorem continuousDensity_denom (x : Fin 3 → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ Real.exp (continuumIdealGap p.1 p.2 x) - 1) := by
  unfold continuumIdealGap
  exact (Real.continuous_exp.comp (continuous_fst.mul
    (continuous_const.add continuous_snd))).sub continuous_const

private theorem measurable_continuumBose (β m : ℝ) :
    Measurable (fun x ↦ boseOccupation (continuumIdealGap β m x)) :=
  ((Real.continuous_exp.comp (continuous_continuumIdealGap β m)).measurable.sub measurable_const).inv

private theorem continuumBose_nonneg {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) (x : Fin 3 → ℝ) :
    0 ≤ boseOccupation (continuumIdealGap β m x) :=
  inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hβ
    (add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm))))

private theorem boseOccupation_antitone_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    boseOccupation b ≤ boseOccupation a := by
  unfold boseOccupation
  apply inv_anti₀ (sub_pos.2 (Real.one_lt_exp_iff.2 ha))
  exact sub_le_sub_right (Real.exp_le_exp.2 hab) _

private theorem volume_momentumAnnulus_ne_top (r R : ℝ) :
    volume (momentumAnnulus r R) ≠ ⊤ := by
  have hsub : momentumAnnulus r R ⊆ Metric.closedBall (0 : Fin 3 → ℝ) R := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (coordinate_supNorm_le_momentumEuclideanNorm x).trans hx.2
  exact ((measure_mono hsub).trans_lt (isCompact_closedBall (0 : Fin 3 → ℝ) R).measure_lt_top).ne

private theorem continuumIdealGap_lower_bound_on_annulus {β₀ β m r R : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ : β₀ ≤ β) (hm : 0 ≤ m) (hr : 0 ≤ r)
    {x : Fin 3 → ℝ} (hx : x ∈ momentumAnnulus r R) :
    β₀ * (rescaledKineticCoefficient * r ^ 2) ≤ continuumIdealGap β m x := by
  have hm' : rescaledKineticCoefficient * r ^ 2 ≤
      rescaledKineticCoefficient * momentumEuclideanNorm x ^ 2 + m :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hx.1 2) rescaledKineticCoefficient_pos.le).trans
      (le_add_of_nonneg_right hm)
  calc
    _ ≤ β * (rescaledKineticCoefficient * r ^ 2) :=
      mul_le_mul_of_nonneg_right hβ (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (hβ₀.trans hβ)

/-- On the nonzero annulus the massive Bose density is jointly continuous
under positive limiting inverse temperature and nonnegative mass. -/
theorem tendsto_idealAnnulusDensity_params {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {β m : ι → ℝ} {β₀ m₀ r R : ℝ} (hβ₀ : 0 < β₀) (hm₀ : 0 ≤ m₀) (hr : 0 < r)
    (hβ : Tendsto β l (𝓝 β₀)) (hm : Tendsto m l (𝓝 m₀))
    (hm_nonneg : ∀ᶠ i in l, 0 ≤ m i) :
    Tendsto (fun i ↦ idealAnnulusDensity (β i) (m i) r R) l
      (𝓝 (idealAnnulusDensity β₀ m₀ r R)) := by
  let A := momentumAnnulus r R
  let p := β₀ / 2
  have hp : 0 < p := half_pos hβ₀
  let C := boseOccupation (p * (rescaledKineticCoefficient * r ^ 2))
  have hC : IntegrableOn (fun _ : Fin 3 → ℝ ↦ C) A volume :=
    integrableOn_const (volume_momentumAnnulus_ne_top r R)
  have hA : MeasurableSet A := (isClosed_momentumAnnulus r R).measurableSet
  refine (tendsto_integral_filter_of_dominated_convergence (l := l) (μ := volume.restrict A)
    (F := fun i x ↦ boseOccupation (continuumIdealGap (β i) (m i) x))
    (f := fun x ↦ boseOccupation (continuumIdealGap β₀ m₀ x))
    (fun _ ↦ C) ?_ ?_ hC ?_).div_const _
  · exact Filter.Eventually.of_forall (fun i ↦ (measurable_continuumBose (β i) (m i)).aestronglyMeasurable)
  · filter_upwards [(tendsto_order.1 hβ).1 p (half_lt_self hβ₀), hm_nonneg] with i hbi hmi
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Real.norm_of_nonneg (continuumBose_nonneg (hp.le.trans hbi.le) hmi x)]
    exact boseOccupation_antitone_of_pos (mul_pos hp
      (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr)))
      (continuumIdealGap_lower_bound_on_annulus hp.le hbi.le hmi hr.le hx)
  · filter_upwards [ae_restrict_mem hA] with x hx
    have hgap : 0 < continuumIdealGap β₀ m₀ x :=
      (mul_pos hβ₀ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr))).trans_le
        (continuumIdealGap_lower_bound_on_annulus hβ₀.le le_rfl hm₀ hr.le hx)
    have hc := (continuousDensity_denom x).continuousAt (x := (β₀, m₀))
    exact (hc.inv₀ (sub_pos.2 (Real.one_lt_exp_iff.2 hgap)).ne').tendsto.comp (hβ.prodMk_nhds hm)

/-- In the massless reference the annulus exhausts the ideal density. -/
theorem tendsto_idealAnnulusDensity_widening {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ε : ℝ ↦ idealAnnulusDensity β 0 ε ε⁻¹) (𝓝[>] 0)
      (𝓝 (zetaThreeHalves * β ^ (-(3 / 2 : ℝ)))) := by
  let F (x : Fin 3 → ℝ) := boseOccupation (continuumIdealGap β 0 x)
  let G (ε : ℝ) := (momentumAnnulus ε ε⁻¹).indicator F
  have hF := integral_continuumIdealBose hβ
  have hmeas (ε : ℝ) : Measurable (G ε) :=
    (measurable_continuumBose β 0).indicator (isClosed_momentumAnnulus ε ε⁻¹).measurableSet
  have hdom (ε : ℝ) (x : Fin 3 → ℝ) : ‖G ε x‖ ≤ F x := by
    by_cases hx : x ∈ momentumAnnulus ε ε⁻¹
    · rw [show G ε x = F x from indicator_of_mem hx _,
        Real.norm_of_nonneg (continuumBose_nonneg hβ.le le_rfl x)]
    · rw [show G ε x = 0 from indicator_of_notMem hx _, norm_zero]
      exact continuumBose_nonneg hβ.le le_rfl x
  have hlim (x : Fin 3 → ℝ) : Tendsto (fun ε ↦ G ε x) (𝓝[>] 0) (𝓝 (F x)) := by
    by_cases hx : momentumEuclideanNorm x = 0
    · have hz : F x = 0 := by simp only [F, continuumIdealGap, hx, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, add_zero, boseOccupation, Real.exp_zero, sub_self, inv_zero]
      refine tendsto_const_nhds.congr' (Eventually.of_forall (fun ε ↦ ?_))
      by_cases hmem : x ∈ momentumAnnulus ε ε⁻¹
      · exact (indicator_of_mem hmem _).symm
      · change F x = G ε x
        rw [show G ε x = 0 from indicator_of_notMem hmem _, hz]
    · have hx' : 0 < momentumEuclideanNorm x := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h ↦ hx h.symm)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        (gt_mem_nhds hx').filter_mono nhdsWithin_le_nhds,
        (gt_mem_nhds (inv_pos.2 hx')).filter_mono nhdsWithin_le_nhds] with ε hε h₁ h₂
      have he : x ∈ momentumAnnulus ε ε⁻¹ := ⟨le_of_lt h₁, (le_inv_comm₀ hx' hε).2 h₂.le⟩
      exact (indicator_of_mem he _).symm
  have h := (tendsto_integral_filter_of_dominated_convergence F
    (Filter.Eventually.of_forall (fun ε ↦ (hmeas ε).aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun ε ↦ Filter.Eventually.of_forall (hdom ε)))
    hF.1 (Filter.Eventually.of_forall hlim)).div_const ((2 * Real.pi) ^ 3)
  have hnorm : (2 * Real.pi) ^ 3 ≠ 0 := by positivity
  have hval : (∫ x, F x) / (2 * Real.pi) ^ 3 = zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
    rw [hF.2, mul_div_cancel_left₀ _ hnorm]
  rw [hval] at h
  refine h.congr' (Filter.Eventually.of_forall (fun ε ↦ ?_))
  change (∫ x, (momentumAnnulus ε ε⁻¹).indicator F x) / (2 * Real.pi) ^ 3 =
    idealAnnulusDensity β 0 ε ε⁻¹
  rw [integral_indicator (isClosed_momentumAnnulus ε ε⁻¹).measurableSet]
  rfl

private theorem continuumBose_massless_anti {β₀ β : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β)
    (x : Fin 3 → ℝ) :
    boseOccupation (continuumIdealGap β 0 x) ≤ boseOccupation (continuumIdealGap β₀ 0 x) := by
  by_cases hx : momentumEuclideanNorm x = 0
  · simp [continuumIdealGap, hx]
  · have hx' : 0 < momentumEuclideanNorm x := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h ↦ hx h.symm)
    apply boseOccupation_antitone_of_pos
    · exact mul_pos hβ₀ (add_pos_of_pos_of_nonneg
        (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hx')) le_rfl)
    · exact mul_le_mul_of_nonneg_right hβ (add_nonneg
        (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) le_rfl)

private theorem idealAnnulusDensity_deficit_eq {β : ℝ} (hβ : 0 < β) (r R : ℝ) :
    zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) - idealAnnulusDensity β 0 r R =
      (∫ x in (momentumAnnulus r R)ᶜ, boseOccupation (continuumIdealGap β 0 x)) /
        (2 * Real.pi) ^ 3 := by
  have hF := integral_continuumIdealBose hβ
  have hnorm : (2 * Real.pi) ^ 3 ≠ 0 := by positivity
  have hval : (∫ x, boseOccupation (continuumIdealGap β 0 x)) / (2 * Real.pi) ^ 3 =
      zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by rw [hF.2, mul_div_cancel_left₀ _ hnorm]
  rw [← hval, idealAnnulusDensity, ← sub_div, setIntegral_compl (isClosed_momentumAnnulus r R).measurableSet hF.1]

/-- Widening the annulus recovers the ideal density uniformly for all
inverse temperatures at or above a given positive lower bound. -/
theorem eventually_idealAnnulusDensity_uniform_widening {β₀ η : ℝ}
    (hβ₀ : 0 < β₀) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ β ≥ β₀,
      |idealAnnulusDensity β 0 ε ε⁻¹ - zetaThreeHalves * β ^ (-(3 / 2 : ℝ))| < η := by
  have hlim := tendsto_idealAnnulusDensity_widening hβ₀
  filter_upwards [(tendsto_order.1 hlim).1 (zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) - η)
    (sub_lt_self _ hη)] with ε hε
  intro β hβ
  have hb := hβ₀.trans_le hβ
  have hdef₁ := idealAnnulusDensity_deficit_eq hb ε ε⁻¹
  have hdef₀ := idealAnnulusDensity_deficit_eq hβ₀ ε ε⁻¹
  have hn : 0 ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) - idealAnnulusDensity β 0 ε ε⁻¹ := by
    rw [hdef₁]
    exact div_nonneg (integral_nonneg (continuumBose_nonneg hb.le le_rfl)) (by positivity)
  have hcomp : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) - idealAnnulusDensity β 0 ε ε⁻¹ ≤
      zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) - idealAnnulusDensity β₀ 0 ε ε⁻¹ := by
    rw [hdef₁, hdef₀]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact integral_mono (integral_continuumIdealBose hb).1.integrableOn
      (integral_continuumIdealBose hβ₀).1.integrableOn (continuumBose_massless_anti hβ₀ hβ)
  rw [abs_sub_comm, abs_of_nonneg hn]
  exact hcomp.trans_lt (by linarith only [hε])

end
end BoseEinstein
