import BoseEinstein.HardSphereVacancyTilt
import BoseEinstein.HardSphereBackwardSecants
import BoseEinstein.ConfinedVacancyWeightBounds

/-!
# The canonical gain tails beyond the one-sided bulk derivatives
-/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

private theorem le_exp_neg_of_log_comparison {p R E c : ℝ} (hR : 0 < R)
    (hExp : Real.exp E * p ≤ R) (hLog : Real.log R ≤ E - c) : p ≤ Real.exp (-c) := by
  apply (mul_le_mul_iff_of_pos_left (Real.exp_pos E)).mp
  calc
    _ ≤ R := hExp
    _ = Real.exp (Real.log R) := (Real.exp_log hR).symm
    _ ≤ Real.exp (E - c) := Real.exp_le_exp.mpr hLog
    _ = Real.exp E * Real.exp (-c) := by rw [sub_eq_add_neg, Real.exp_add]

private theorem tendsto_vacancy_floor_span_atTop (d t : ℝ) (ht : 0 < t) :
    Tendsto (fun b : Box ↦ (⌊t * b.volume⌋₊ : ℝ)) (thermodynamic d) atTop := by
  have hV : Tendsto Box.volume (thermodynamic d) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d)
  apply tendsto_atTop.2
  intro M
  filter_upwards [(tendsto_atTop.1 hV) ((M + 1) / t)] with b hb
  have h := (div_le_iff₀ ht).mp hb
  linarith [Nat.lt_floor_add_one (t * b.volume)]

set_option maxHeartbeats 3200000 in
/-- Among extensive count pairs, the upper tail past the right
derivative and the lower tail past the left derivative both vanish. -/
theorem eventually_hardSphere_vacancyLogGain_tails_small
    (a : {a : ℝ // 0 < a}) (T : Temperature) {D d γ η θ : ℝ}
    (hd : d ∈ Ioo 0 D) (hDilute : 8 * D * (20 * a.val) ^ 3 ≤ 1)
    (hγ : 0 < γ) (hη : 0 < η) (hθ : 0 < θ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo 0 D) f)
    (hLim : ∀ x ∈ Ioo 0 D,
      Tendsto (fun b : Box ↦ canonicalFreeEnergy b (.hardSphere a) T / b.volume) (thermodynamic x) (𝓝 (f x))) :
    let xL := -(derivWithin f (Iio d) d) / T.val
    let xR := -(derivWithin f (Ioi d) d) / T.val
    ∀ᶠ b : Box in thermodynamic d, ∀ (I : Type) [Fintype I] (z : I → Torus b.side),
      (∀ c c', c ≠ c' → 10 * a.val ≤ torusDistance b.side (z c) (z c')) →
      let μ := canonicalLoopMeasure b (.hardSphere a) T
      let e := γ * b.volume
      let w := confinedVacancyWeight b a T
      μ.real {p | let q := vacancySiteCounts b a.val (T.val⁻¹ / 2) z p
        e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧ xR + η ≤ vacancyLogGain w q} < θ ∧
      μ.real {p | let q := vacancySiteCounts b a.val (T.val⁻¹ / 2) z p
        e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧ vacancyLogGain w q ≤ xL - η} < θ := by
  intro xL xR
  let δ := min d (min (D - d) (min (γ / 2) (γ * η / 12)))
  have hδ : 0 < δ := lt_min hd.1 (lt_min (sub_pos.mpr hd.2)
    (lt_min (by positivity) (by positivity)))
  let t := δ / 2
  have ht : 0 < t := div_pos hδ (by norm_num)
  have htδ : t < δ := by dsimp only [t]; linarith
  have htd : t < d := htδ.trans_le (min_le_left _ _)
  have htD : d + t < D := by linarith [htδ.trans_le ((min_le_right d _).trans (min_le_left (D - d) _))]
  have htγ : t < γ / 2 := htδ.trans_le ((min_le_right d _).trans
    ((min_le_right (D - d) _).trans (min_le_left _ _)))
  have htη : t < γ * η / 12 := htδ.trans_le ((min_le_right d _).trans
    ((min_le_right (D - d) _).trans (min_le_right _ _)))
  have hdR : d + t ∈ Ioo 0 D := ⟨add_pos hd.1 ht, htD⟩
  have hdL : d - t ∈ Ioo 0 D := ⟨sub_pos.mpr htd, (sub_lt_self d ht).trans hd.2⟩
  have hInterior : d ∈ interior (Ioo 0 D) := by simpa only [interior_Ioo] using hd
  have hRight : -(slope f d (d + t)) / T.val ≤ xR :=
    div_le_div_of_nonneg_right
      (neg_le_neg (hf.rightDeriv_le_slope_of_mem_interior hInterior hdR (lt_add_of_pos_right d ht))) T.property.le
  have hLeft : slope f d (d - t) / T.val ≤ -xL := by
    have h := hf.slope_le_leftDeriv_of_mem_interior hdL hInterior (sub_lt_self d ht)
    rw [slope_comm f (d - t) d] at h
    change slope f d (d - t) / T.val ≤ -(-(derivWithin f (Iio d) d) / T.val)
    rw [← neg_div, neg_neg]
    exact div_le_div_of_nonneg_right h T.property.le
  have hRight' := (tendsto_order.1
    (tendsto_hardSphere_log_partitionRatio_add_floor a T hd.1 ht htD hDilute hLim)).2
      (xR + η / 4) (hRight.trans_lt (by linarith))
  have hLeft' := (tendsto_order.1
    (tendsto_hardSphere_log_partitionRatio_sub_floor a T ht htd hd.2 hDilute hLim)).2
      (-xL + η / 4) (hLeft.trans_lt (by linarith))
  let k (b : Box) := ⌊t * b.volume⌋₊
  have hs := tendsto_floor_span d t ht.le
  have hVol : Tendsto Box.volume (thermodynamic d) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d)
  have hInv := tendsto_inv_atTop_zero.comp hVol
  have hLoss := (hs.add hInv).const_mul (3 / γ)
  have hLimit : (3 / γ) * (t + 0) < η / 4 := by
    have h₁ := (lt_div_iff₀ (show (0 : ℝ) < 12 by norm_num)).mp htη
    rw [add_zero, div_mul_eq_mul_div]
    apply (div_lt_iff₀ hγ).mpr
    nlinarith only [h₁]
  have hLoss' := (tendsto_order.1 hLoss).2 (η / 4) hLimit
  have hkTop := tendsto_vacancy_floor_span_atTop d t ht
  have hRate : Tendsto (fun b : Box ↦ (k b : ℝ) * (η / 2)) (thermodynamic d) atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [(tendsto_atTop.1 hkTop) (M / (η / 2))] with b hb
    exact (div_le_iff₀ (div_pos hη (by norm_num))).mp hb
  have hSmall := (tendsto_order.1 (Real.tendsto_exp_neg_atTop_nhds_zero.comp hRate)).2 θ hθ
  obtain ⟨w₀, _, hw₀, _, hW⟩ := exists_uniform_confinedVacancyWeight_bounds a T
  filter_upwards [hRight', hLeft', hLoss', hSmall, (tendsto_order.1 hs).1 0 ht,
    eventually_hardSphere_partitionFunction_pos_through_add_floor a T ht.le htD hDilute,
    eventually_hardSphere_partitionFunction_pos_through_sub_floor a T ht.le htd hd.2 hDilute,
    (tendsto_atTop.1 (tendsto_side_thermodynamic d)) (max 1 (20 * a.val))]
    with b hLogR hLogL hLossB hSmallB hK bR bL hb
  intro I _ z hSep μ e w
  let Z (j : ℕ) := interactionPartitionFunction (b.withParticles j) (.hardSphere a) T
  let n := b.particles
  let K : ℝ := k b
  let err := (3 / e) * (K ^ 2 + K)
  have hw : 0 < w := hw₀.trans_le (hW b ((le_max_left _ _).trans hb) ((le_max_right _ _).trans hb)).1
  have he : 0 < e := mul_pos hγ b.volume_pos
  have hk : 2 * K ≤ e := by
    have hF : K ≤ t * b.volume := Nat.floor_le (mul_nonneg ht.le b.volume_pos.le)
    have h := mul_le_mul_of_nonneg_right htγ.le b.volume_pos.le
    change 2 * K ≤ γ * b.volume
    linarith
  have hK₀ : 0 < K := by simpa only [zero_mul] using (lt_div_iff₀ b.volume_pos).mp hK
  have hErr : err ≤ K * (η / 4) := by
    have hEq : err = K * ((3 / γ) * ((k b : ℝ) / b.volume + b.volume⁻¹)) := by
      dsimp only [err, K, e]
      field_simp [hγ.ne', b.volume_pos.ne']
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hLossB.le hK₀.le
  have hZ₀ : 0 < Z n := by simpa only [Nat.add_zero] using bR 0 (Nat.zero_le _)
  let Rplus := Z (n + k b) / Z n
  let Rminus := Z (n - k b) / Z n
  have hRplus : 0 < Rplus := div_pos (bR (k b) le_rfl) hZ₀
  have hRminus : 0 < Rminus := div_pos (by simpa only [Nat.add_zero] using bL.2 0 (Nat.zero_le _)) hZ₀
  have hLogPlus : Real.log Rplus ≤ (xR + η / 4) * K := by
    apply (div_le_iff₀ hK₀).mp
    exact hLogR.le
  have hLogMinus : Real.log Rminus ≤ (-xL + η / 4) * K := by
    apply (div_le_iff₀ hK₀).mp
    exact hLogL.le
  let U := {p : CanonicalLoopSample b | let q := vacancySiteCounts b a.val (T.val⁻¹ / 2) z p
    e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧ xR + η ≤ vacancyLogGain w q}
  let L := {p : CanonicalLoopSample b | let q := vacancySiteCounts b a.val (T.val⁻¹ / 2) z p
    e ≤ (q.1 : ℝ) ∧ e ≤ (q.2 : ℝ) ∧ vacancyLogGain w q ≤ xL - η}
  have hUp : Real.exp (K * (xR + η) - err) * μ.real U ≤ Rplus :=
    hardSphere_vacancyLogGain_upper_tail_insert_le b a T n (k b) z hSep hw bR he hk (xR + η)
  have hDown : Real.exp (-K * (xL - η) - err) * μ.real L ≤ Rminus :=
    hardSphere_vacancyLogGain_lower_tail_delete_le b a T n (k b) z hSep hw bL.1 bL.2 he hk (xL - η)
  have hLogUp : Real.log Rplus ≤ (K * (xR + η) - err) - K * (η / 2) := by linarith only [hLogPlus, hErr]
  have hLogDown : Real.log Rminus ≤ (-K * (xL - η) - err) - K * (η / 2) := by linarith only [hLogMinus, hErr]
  exact ⟨(le_exp_neg_of_log_comparison hRplus hUp hLogUp).trans_lt hSmallB,
    (le_exp_neg_of_log_comparison hRminus hDown hLogDown).trans_lt hSmallB⟩

end
end BoseEinstein
