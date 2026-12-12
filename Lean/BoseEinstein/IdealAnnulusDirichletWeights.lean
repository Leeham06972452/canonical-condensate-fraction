import BoseEinstein.IdealAnnulusCappedModes
import BoseEinstein.IdealAnnulusDirichletModes
import BoseEinstein.IdealAnnulusPressureSeries

/-!
# Pressure carried by the Dirichlet cell occupations

The nonzero thermal modes are taken from a finite annulus. The particle
cap leaves room for a fixed total number in the cell, with excess
particles placed into the lowest sine mode.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-- The dimensionless kinetic gap of a Dirichlet sine mode. -/
def dirichletModeGap (L : SideLength) (β : ℝ) (k : Mode) : ℝ :=
  β * (rescaledKineticCoefficient * dirichletMomentumNorm L k ^ 2)

/-- The lowest sine mode has indices `(1, 1, 1)`. -/
def dirichletGroundGap (L : SideLength) (β : ℝ) : ℝ :=
  β * (rescaledKineticCoefficient * (3 * (Real.pi / L.val) ^ 2))

theorem dirichletModeGap_one (L : SideLength) (β : ℝ) :
    dirichletModeGap L β (fun _ ↦ 1) = dirichletGroundGap L β := by
  unfold dirichletModeGap dirichletGroundGap dirichletMomentumNorm momentumEuclideanNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [momentumGridPoint, Int.cast_one, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem tendsto_dirichletGroundGap (d β : ℝ) :
    Tendsto (fun b : Box ↦ dirichletGroundGap b.side β) (thermodynamic d) (𝓝 0) := by
  have hh : Tendsto (fun b : Box ↦ Real.pi / b.side.val) (thermodynamic d) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := Real.pi)).mul (tendsto_inv_atTop_zero.comp (tendsto_side_thermodynamic d))
  simpa only [dirichletGroundGap, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
    (tendsto_const_nhds (x := β)).mul ((tendsto_const_nhds (x := rescaledKineticCoefficient)).mul
      ((tendsto_const_nhds (x := (3 : ℝ))).mul (hh.pow 2)))

theorem dirichletModeGap_pos_on_annulus (L : SideLength) {β r R : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (k : dirichletAnnulusModes L r R) : 0 < dirichletModeGap L β k.val :=
  mul_pos hβ (mul_pos rescaledKineticCoefficient_pos
    (sq_pos_of_pos (hr.trans_le ((mem_dirichletAnnulusModes L r R k.val).1 k.property).1)))

/-- The continuum contribution of a finite annulus to the ideal log pressure. -/
def idealAnnularLogPressure (β r R : ℝ) : ℝ :=
  (∫ x in momentumAnnulus r R, idealLogWeight (continuumIdealGap β 0 x)) / (2 * Real.pi) ^ 3

theorem tendsto_idealAnnularLogPressure_widening {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun r : ℝ ↦ idealAnnularLogPressure β r r⁻¹) (𝓝[>] 0)
      (𝓝 (idealContinuumLogPressure β)) := by
  let F (x : Fin 3 → ℝ) := idealLogWeight (continuumIdealGap β 0 x)
  let G (s : ℝ) := (momentumAnnulus s s⁻¹).indicator F
  have hI : Integrable F volume := (massiveIdealContinuumLogPressure_series hβ le_rfl).1
  have hA (s : ℝ) : MeasurableSet (momentumAnnulus s s⁻¹) := (isClosed_momentumAnnulus s s⁻¹).measurableSet
  have hdom (s : ℝ) (x : Fin 3 → ℝ) : ‖G s x‖ ≤ ‖F x‖ := by
    by_cases hx : x ∈ momentumAnnulus s s⁻¹
    · rw [show G s x = F x from indicator_of_mem hx _]
    · rw [show G s x = 0 from indicator_of_notMem hx _, norm_zero]
      exact norm_nonneg _
  have hnot : ∀ᵐ x : Fin 3 → ℝ ∂volume, x ≠ 0 :=
    compl_mem_ae_iff.2 (measure_singleton (0 : Fin 3 → ℝ))
  have hlim : ∀ᵐ x : Fin 3 → ℝ ∂volume, Tendsto (fun s ↦ G s x) (𝓝[>] 0) (𝓝 (F x)) := by
    filter_upwards [hnot] with x hx
    have hnx : 0 < momentumEuclideanNorm x :=
      (norm_pos_iff.2 hx).trans_le (coordinate_supNorm_le_momentumEuclideanNorm x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), (gt_mem_nhds hnx).filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds (inv_pos.2 hnx)).filter_mono nhdsWithin_le_nhds] with s hs hs₁ hs₂
    have hx' : x ∈ momentumAnnulus s s⁻¹ := ⟨hs₁.le, (le_inv_comm₀ hnx hs).2 hs₂.le⟩
    exact (indicator_of_mem hx' _).symm
  have h := (tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖)
    (Eventually.of_forall fun s ↦ (hI.indicator (hA s)).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ Eventually.of_forall (hdom s)) hI.norm hlim).div_const ((2 * Real.pi) ^ 3)
  change Tendsto (fun s ↦ (∫ x, G s x) / (2 * Real.pi) ^ 3) (𝓝[>] 0)
    (𝓝 (massiveIdealContinuumLogPressure β 0)) at h
  rw [massiveIdealContinuumLogPressure_zero hβ] at h
  refine h.congr' (Eventually.of_forall fun s ↦ ?_)
  change (∫ x, G s x) / (2 * Real.pi) ^ 3 = idealAnnularLogPressure β s s⁻¹
  rw [show (∫ x, G s x) = ∫ x in momentumAnnulus s s⁻¹, F x from integral_indicator (hA s)]
  rfl

/-- The sum of the mean occupation numbers on the thermal Dirichlet modes. -/
def dirichletAnnulusMeanCount (L : SideLength) (β r R : ℝ) : ℝ :=
  ∑ k : dirichletAnnulusModes L r R, boseOccupation (dirichletModeGap L β k.val)

/-- The ideal thermal cell contribution with a fixed number of particles. -/
def dirichletCellLowerWeight (b : Box) (β r R : ℝ) : ℝ :=
  Real.exp (-(dirichletGroundGap b.side β * (b.particles : ℝ))) *
    cappedIdealPartition (fun k : dirichletAnnulusModes b.side r R ↦ dirichletModeGap b.side β k.val) b.particles

private theorem continuous_radialGap (β : ℝ) :
    Continuous (fun t : ℝ ↦ β * (rescaledKineticCoefficient * t ^ 2)) :=
  continuous_const.mul (continuous_const.mul (continuous_id.pow 2))

private theorem radialGap_pos {β r R t : ℝ} (hβ : 0 < β) (hr : 0 < r) (ht : t ∈ Icc r R) :
    0 < β * (rescaledKineticCoefficient * t ^ 2) :=
  mul_pos hβ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos (hr.trans_le ht.1)))

theorem tendsto_dirichletAnnulusMeanCount_per_volume (d : ℝ) {β r R : ℝ}
    (hβ : 0 < β) (hr : 0 < r) :
    Tendsto (fun b : Box ↦ dirichletAnnulusMeanCount b.side β r R / b.volume)
      (thermodynamic d) (𝓝 (idealAnnulusDensity β 0 r R)) := by
  let G (t : ℝ) := β * (rescaledKineticCoefficient * t ^ 2)
  have hC : ContinuousOn (fun t ↦ boseOccupation (G t)) (Icc r R) := by
    intro t ht
    exact (((Real.continuous_exp.comp (continuous_radialGap β)).sub continuous_const).continuousWithinAt).inv₀
      (sub_pos.2 (Real.one_lt_exp_iff.2 (radialGap_pos hβ hr ht))).ne'
  have hsum (b : Box) : dirichletAnnulusMeanCount b.side β r R =
      ∑ k ∈ dirichletAnnulusModes b.side r R, boseOccupation (dirichletModeGap b.side β k) := by
    unfold dirichletAnnulusMeanCount
    exact Finset.sum_coe_sort _ (fun k ↦ boseOccupation (dirichletModeGap b.side β k))
  simp_rw [hsum]
  simpa only [G, dirichletModeGap,
    idealAnnulusDensity, continuumIdealGap, add_zero] using
    tendsto_dirichletAnnulusModeSum_per_volume d r R (fun t ↦ boseOccupation (G t)) hC

theorem tendsto_dirichletAnnulusLogPartition_per_volume (d : ℝ) {β r R : ℝ}
    (hβ : 0 < β) (hr : 0 < r) :
    Tendsto (fun b : Box ↦
      finiteIdealLogPartition (fun k : dirichletAnnulusModes b.side r R ↦ dirichletModeGap b.side β k.val) /
        b.volume) (thermodynamic d) (𝓝 (idealAnnularLogPressure β r R)) := by
  let G (t : ℝ) := β * (rescaledKineticCoefficient * t ^ 2)
  have hC : ContinuousOn (fun t ↦ idealLogWeight (G t)) (Icc r R) := by
    intro t ht
    have hc : Continuous (fun t ↦ 1 - Real.exp (-G t)) :=
      continuous_const.sub (Real.continuous_exp.comp (continuous_radialGap β).neg)
    exact ((hc.continuousWithinAt).log
      (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos (radialGap_pos hβ hr ht)))).ne').neg
  have hsum (b : Box) :
      finiteIdealLogPartition (fun k : dirichletAnnulusModes b.side r R ↦ dirichletModeGap b.side β k.val) =
        ∑ k ∈ dirichletAnnulusModes b.side r R, idealLogWeight (dirichletModeGap b.side β k) := by
    unfold finiteIdealLogPartition
    exact Finset.sum_coe_sort _ (fun k ↦ idealLogWeight (dirichletModeGap b.side β k))
  simp_rw [hsum]
  simpa only [G, dirichletModeGap,
    idealAnnularLogPressure, continuumIdealGap, add_zero] using
    tendsto_dirichletAnnulusModeSum_per_volume d r R (fun t ↦ idealLogWeight (G t)) hC

private theorem idealAnnulusDensity_le_critical {β : ℝ} (hβ : 0 < β) (r R : ℝ) :
    idealAnnulusDensity β 0 r R ≤ zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hI, hEq⟩ := integral_continuumIdealBose hβ
  have hnonneg (x : Fin 3 → ℝ) : 0 ≤ boseOccupation (continuumIdealGap β 0 x) :=
    inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp
      (mul_nonneg hβ.le (add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) le_rfl))))
  have h := setIntegral_le_integral (s := momentumAnnulus r R) hI (Eventually.of_forall hnonneg)
  have hπ : 0 < (2 * Real.pi) ^ 3 := by positivity
  unfold idealAnnulusDensity
  apply (div_le_iff₀ hπ).2
  rw [mul_comm, ← hEq]
  exact h

/-- A cell with a strict capacity margin retains a fixed positive
fraction of the ideal thermal log weight after capping particle counts. -/
theorem log_dirichletCellLowerWeight_ge (b : Box) {β r R s : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hs : 0 < s) (hC : s ≤ 1 - dirichletAnnulusMeanCount b.side β r R / ((b.particles : ℝ) + 1)) :
    -(dirichletGroundGap b.side β * (b.particles : ℝ)) +
      finiteIdealLogPartition (fun k : dirichletAnnulusModes b.side r R ↦ dirichletModeGap b.side β k.val) +
      Real.log s ≤ Real.log (dirichletCellLowerWeight b β r R) := by
  let Z := finiteIdealLogPartition (fun k : dirichletAnnulusModes b.side r R ↦ dirichletModeGap b.side β k.val)
  let E := dirichletGroundGap b.side β * (b.particles : ℝ)
  have hcap := cappedIdealPartition_ge (fun k : dirichletAnnulusModes b.side r R ↦ dirichletModeGap b.side β k.val)
    (dirichletModeGap_pos_on_annulus b.side hβ hr) b.particles
  have hle : Real.exp (-E) * (Real.exp Z * s) ≤ dirichletCellLowerWeight b β r R :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hC (Real.exp_nonneg Z)).trans hcap) (Real.exp_nonneg _)
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hs)) hle
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (Real.exp_pos _) hs).ne',
    Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp, Real.log_exp, ← add_assoc] at h
  exact h

/-- A Dirichlet cell whose density exceeds one approaches the annular
log pressure per particle. The thermal mean count is at most the
critical density times the cell volume. -/
theorem eventually_log_dirichletCellLowerWeight_per_particle {d β r R : ℝ}
    (hd : 1 < d) (hβ : 0 < β) (hr : 0 < r)
    (hCritical : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ b in thermodynamic d,
      idealAnnularLogPressure β r R / d ≤
        Real.log (dirichletCellLowerWeight b β r R) / (b.particles : ℝ) + ε := by
  intro ε hε
  let M (b : Box) := dirichletAnnulusMeanCount b.side β r R
  let Z (b : Box) := finiteIdealLogPartition (fun k : dirichletAnnulusModes b.side r R ↦ dirichletModeGap b.side β k.val)
  let s := (1 - d⁻¹) / 2
  have hd₀ : 0 < d := zero_lt_one.trans hd
  have hInv : d⁻¹ < 1 := by rw [← one_div, div_lt_iff₀ hd₀, one_mul]; exact hd
  have hs : 0 < s := half_pos (sub_pos.2 hInv)
  have hv : Tendsto Box.volume (thermodynamic d) atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp (tendsto_side_thermodynamic d)
  have hVInv : Tendsto (fun b : Box ↦ b.volume⁻¹) (thermodynamic d) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hv
  have hNV : Tendsto (fun b : Box ↦ (b.particles : ℝ) / b.volume) (thermodynamic d) (𝓝 d) :=
    tendsto_density_thermodynamic d
  have hN1V : Tendsto (fun b : Box ↦ ((b.particles : ℝ) + 1) / b.volume) (thermodynamic d) (𝓝 d) := by
    simpa only [add_div, one_div, add_zero] using hNV.add hVInv
  have hM : Tendsto (fun b : Box ↦ M b / ((b.particles : ℝ) + 1)) (thermodynamic d)
      (𝓝 (idealAnnulusDensity β 0 r R / d)) := by
    refine ((tendsto_dirichletAnnulusMeanCount_per_volume d hβ hr).div hN1V hd₀.ne').congr'
      (Eventually.of_forall fun b ↦ ?_)
    exact div_div_div_cancel_right₀ b.volume_pos.ne' (M b) ((b.particles : ℝ) + 1)
  have hmax : idealAnnulusDensity β 0 r R / d < 1 - s := by
    have h := div_le_div_of_nonneg_right ((idealAnnulusDensity_le_critical hβ r R).trans hCritical) hd₀.le
    rw [one_div] at h
    dsimp only [s]
    linarith
  have hZ : Tendsto (fun b : Box ↦ Z b / (b.particles : ℝ)) (thermodynamic d)
      (𝓝 (idealAnnularLogPressure β r R / d)) := by
    refine ((tendsto_dirichletAnnulusLogPartition_per_volume d hβ hr).div hNV hd₀.ne').congr'
      (Eventually.of_forall fun b ↦ ?_)
    exact div_div_div_cancel_right₀ b.volume_pos.ne' (Z b) (b.particles : ℝ)
  have hG := tendsto_dirichletGroundGap d β
  have hrem : Tendsto (fun b : Box ↦ Real.log s / (b.particles : ℝ)) (thermodynamic d) (𝓝 0) := by
    have h : Tendsto (fun b : Box ↦ Real.log s / b.volume) (thermodynamic d) (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := Real.log s)).mul hVInv
    rw [← zero_div d]
    exact (h.div hNV hd₀.ne').congr' (Eventually.of_forall fun b ↦
      div_div_div_cancel_right₀ b.volume_pos.ne' (Real.log s) (b.particles : ℝ))
  have hlim := (hZ.sub hG).add hrem
  rw [sub_zero, add_zero] at hlim
  filter_upwards [(tendsto_order.1 hM).2 _ hmax, eventually_particles_pos hd₀,
    (tendsto_order.1 hlim).1 (idealAnnularLogPressure β r R / d - ε) (sub_lt_self _ hε)] with b hM' hN hlim'
  have hlog := log_dirichletCellLowerWeight_ge b hβ hr hs (show s ≤ 1 - M b / ((b.particles : ℝ) + 1) by
    change M b / ((b.particles : ℝ) + 1) < 1 - s at hM'
    linarith)
  have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg b.particles : 0 ≤ (b.particles : ℝ))
  rw [add_div, add_div, neg_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hN.ne')] at hdiv
  change -(dirichletGroundGap b.side β) + Z b / (b.particles : ℝ) + Real.log s / (b.particles : ℝ) ≤ _ at hdiv
  change idealAnnularLogPressure β r R / d - ε <
    Z b / (b.particles : ℝ) - dirichletGroundGap b.side β + Real.log s / (b.particles : ℝ) at hlim'
  linarith only [hlim', hdiv]

/-- At or below the ideal critical temperature one can choose a finite
cell, with density strictly above one, whose capped Dirichlet log weight
per particle approximates the ideal pressure. Its ground mode is separate
from the retained thermal annulus. -/
theorem exists_dirichletCellLowerWeight_near_idealPressure {β : ℝ} (hβ : 0 < β)
    (hCritical : zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Box, ∃ r : ℝ, 0 < r ∧ 1 < b.density ∧
      (fun _ ↦ (1 : ℤ)) ∉ dirichletAnnulusModes b.side r r⁻¹ ∧
      idealContinuumLogPressure β ≤
        Real.log (dirichletCellLowerWeight b β r r⁻¹) / (b.particles : ℝ) + ε := by
  let p := idealContinuumLogPressure β
  have hId : Tendsto (fun d : ℝ ↦ d) (𝓝[>] 1) (𝓝 1) := tendsto_id'.2 nhdsWithin_le_nhds
  have hp : Tendsto (fun d : ℝ ↦ p / d) (𝓝[>] 1) (𝓝 p) := by
    simpa only [div_eq_mul_inv, inv_one, mul_one] using
      (tendsto_const_nhds (x := p)).mul (hId.inv₀ (one_ne_zero' ℝ))
  have hdpos : ∀ᶠ d : ℝ in 𝓝[>] 1, 1 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, hpd⟩ := (hdpos.and
    ((tendsto_order.1 hp).1 (p - ε / 3) (sub_lt_self _ (by positivity)))).exists
  have hd₀ : 0 < d := zero_lt_one.trans hd
  have hP := (tendsto_idealAnnularLogPressure_widening hβ).div_const d
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrp⟩ := (hrpos.and
    ((tendsto_order.1 hP).1 (p / d - ε / 3) (sub_lt_self _ (by positivity)))).exists
  let _ : (thermodynamic d).NeBot := thermodynamic_neBot hd₀.le
  have hground := (tendsto_order.1 (tendsto_dirichletGroundGap d β)).2
    (β * (rescaledKineticCoefficient * r ^ 2)) (mul_pos hβ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hr)))
  obtain ⟨b, hbD, hbG, hbP⟩ := (((tendsto_order.1 (tendsto_density_thermodynamic d)).1 1 hd).and
    (hground.and (eventually_log_dirichletCellLowerWeight_per_particle
      (r := r) (R := r⁻¹) hd hβ hr hCritical (ε / 3) (by positivity)))).exists
  refine ⟨b, r, hr, hbD, ?_, ?_⟩
  · intro hk
    have hrk := ((mem_dirichletAnnulusModes b.side r r⁻¹ _).1 hk).1
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrk 2)
      rescaledKineticCoefficient_pos.le) hβ.le
    change β * (rescaledKineticCoefficient * r ^ 2) ≤ dirichletModeGap b.side β (fun _ ↦ 1) at hle
    rw [dirichletModeGap_one] at hle
    exact hbG.not_ge hle
  · change p - ε / 3 < p / d at hpd
    change p / d - ε / 3 < idealAnnularLogPressure β r r⁻¹ / d at hrp
    change p ≤ _
    linarith only [hpd, hrp, hbP]

end
end BoseEinstein
