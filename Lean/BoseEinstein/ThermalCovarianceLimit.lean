import BoseEinstein.ThermalCovarianceGrid

/-!
# Finite-temperature Weyl covariance

The volume-normalized covariance on the expanding momentum annulus
converges even as the low cutoff and the reference mass tend to zero.
The cell comparison produces an integrable massless Bose majorant.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-- The physical momentum mesh of a periodic cube. -/
def thermalMomentumMesh (L : SideLength) : ℝ := 2 * Real.pi / L.val

theorem thermalMomentumMesh_pos (L : SideLength) : 0 < thermalMomentumMesh L :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) L.property

/-- Modes above the low cutoff and at or below the upper cutoff. -/
def thermalAnnulusModes (L : SideLength) (r R : ℝ) : Finset Mode := by
  classical
  exact (momentumCube L R).filter fun k ↦ r < momentumNorm L k ∧ momentumNorm L k ≤ R

@[simp] theorem mem_thermalAnnulusModes (L : SideLength) (r R : ℝ) (k : Mode) :
    k ∈ thermalAnnulusModes L r R ↔ r < momentumNorm L k ∧ momentumNorm L k ≤ R := by
  classical
  rw [thermalAnnulusModes, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨mem_momentumCube_of_momentumNorm_le L k h.2, h⟩⟩

/-- The finite-box thermal contribution to the Weyl covariance. -/
def thermalWeylCovariance (L : SideLength) (β m r R : ℝ) (q : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (∑ k ∈ thermalAnnulusModes L r R,
    boseOccupation (idealModeGap L β m k) * q (momentumGridPoint (thermalMomentumMesh L) k)) /
    L.val ^ 3

/-- The massless continuum contribution to the Weyl covariance. -/
def continuumThermalWeylCovariance (β : ℝ) (q : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (∫ x, boseOccupation (continuumIdealGap β 0 x) * q x) / (2 * Real.pi) ^ 3

private theorem thermalBose_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ boseOccupation u :=
  inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp hu))

private theorem thermalBose_antitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    boseOccupation v ≤ boseOccupation u :=
  inv_anti₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
    (sub_le_sub_right (Real.exp_le_exp.mpr huv) 1)

private theorem continuousAt_thermalBose {u : ℝ} (hu : 0 < u) : ContinuousAt boseOccupation u :=
  ((Real.continuous_exp.sub continuous_const).continuousAt :
    ContinuousAt (fun v : ℝ ↦ Real.exp v - 1) u).inv₀
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'

private theorem continuumIdealGap_zero_pos {β : ℝ} (hβ : 0 < β) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < continuumIdealGap β 0 x := by
  have hnorm := (norm_pos_iff.mpr hx).trans_le (coordinate_supNorm_le_momentumEuclideanNorm x)
  simpa only [continuumIdealGap, add_zero] using
    mul_pos hβ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hnorm))

private theorem continuumIdealGap_cell_lower (L : SideLength) {β₀ β m : ℝ}
    (h₀ : 0 ≤ β₀) (hβ : β₀ ≤ β) (hm : 0 ≤ m) (x : Fin 3 → ℝ)
    (hk : momentumGridIndex (thermalMomentumMesh L) x ≠ 0) :
    continuumIdealGap (β₀ / 12) 0 x ≤ idealModeGap L β m (momentumGridIndex (thermalMomentumMesh L) x) := by
  let k := momentumGridIndex (thermalMomentumMesh L) x
  have hs : momentumEuclideanNorm x ^ 2 ≤ 12 * momentumNorm L k ^ 2 :=
    momentumEuclideanNorm_sq_le_grid_sample (thermalMomentumMesh_pos L) x hk
  calc
    _ ≤ (β₀ / 12) * (rescaledKineticCoefficient * (12 * momentumNorm L k ^ 2)) := by
      rw [continuumIdealGap, add_zero]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs rescaledKineticCoefficient_pos.le)
        (div_nonneg h₀ (by norm_num))
    _ = β₀ * (rescaledKineticCoefficient * momentumNorm L k ^ 2) := by ring
    _ ≤ _ := idealModeGap_lower L h₀ hβ hm (Real.sqrt_nonneg _) le_rfl

/-- The singular Bose covariance converges for continuous, bounded nonnegative
tests, with a shrinking positive low cutoff, increasing upper cutoff, a mass
tending to zero, and inverse temperature tending to a positive value. -/
private theorem tendsto_thermalWeylCovariance_countablyGenerated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L : ι → SideLength} {β m r R : ι → ℝ} {βlim : ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hβlim : 0 < βlim) (hβ : Tendsto β l (𝓝 βlim))
    (hm : ∀ i, 0 ≤ m i) (hm₀ : Tendsto m l (𝓝 0)) (hr : ∀ i, 0 < r i)
    (hr₀ : Tendsto r l (𝓝 0)) (hR : Tendsto R l atTop)
    {q : (Fin 3 → ℝ) → ℝ} (hq : Continuous q) {C : ℝ} (hC : 0 ≤ C)
    (hq₀ : ∀ x, 0 ≤ q x) (hqC : ∀ x, q x ≤ C) :
    Tendsto (fun i ↦ thermalWeylCovariance (L i) (β i) (m i) (r i) (R i) q) l
      (𝓝 (continuumThermalWeylCovariance βlim q)) := by
  let h (i : ι) := thermalMomentumMesh (L i)
  let A (i : ι) := thermalAnnulusModes (L i) (r i) (R i)
  let a (i : ι) (k : Mode) :=
    boseOccupation (idealModeGap (L i) (β i) (m i) k) * q (momentumGridPoint (h i) k)
  let F (i : ι) := momentumGridStep (h i) (A i) (a i)
  let G (x : Fin 3 → ℝ) := C * boseOccupation (continuumIdealGap (βlim / 2 / 12) 0 x)
  have hh (i : ι) : 0 < h i := thermalMomentumMesh_pos (L i)
  have ht : Tendsto h l (𝓝 0) := by
    simpa only [h, thermalMomentumMesh, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hL) :
        Tendsto (fun i ↦ (2 * Real.pi) * (L i).val⁻¹) l (𝓝 ((2 * Real.pi) * 0)))
  have hG : Integrable G volume :=
    (integral_continuumIdealBose (div_pos (half_pos hβlim) (by norm_num))).1.const_mul C
  have hxAE : ∀ᵐ x : Fin 3 → ℝ ∂volume, x ≠ 0 := by
    change ({0}ᶜ : Set (Fin 3 → ℝ)) ∈ ae volume
    exact compl_mem_ae_iff.mpr (measure_singleton (0 : Fin 3 → ℝ))
  have hmeas (i : ι) : AEStronglyMeasurable (F i) volume :=
    (integrable_momentumGridStep (hh i) (A i) (a i)).aestronglyMeasurable
  have hdom : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖F i x‖ ≤ G x := by
    filter_upwards [(tendsto_order.1 hβ).1 (βlim / 2) (by linarith)] with i hi
    filter_upwards [hxAE] with x hx
    let k := momentumGridIndex (h i) x
    have hpos := continuumIdealGap_zero_pos (div_pos (half_pos hβlim) (by norm_num : (0 : ℝ) < 12)) hx
    by_cases hk : k ∈ A i
    · have hk₀ : k ≠ 0 := by
        intro heq
        have hlt := ((mem_thermalAnnulusModes _ _ _ _).1 hk).1
        rw [heq, momentumNorm_zero] at hlt
        exact (hr i).not_gt hlt
      have hgap := continuumIdealGap_cell_lower (L i) (half_pos hβlim).le hi.le (hm i) x hk₀
      change ‖if k ∈ A i then a i k else 0‖ ≤ G x
      rw [ite_eq_left hk, Real.norm_of_nonneg
        (mul_nonneg (thermalBose_nonneg (hpos.le.trans hgap)) (hq₀ _))]
      calc
        _ ≤ boseOccupation (continuumIdealGap (βlim / 2 / 12) 0 x) *
            q (momentumGridPoint (h i) k) :=
          mul_le_mul_of_nonneg_right (thermalBose_antitone hpos hgap) (hq₀ _)
        _ ≤ G x := by
          change _ ≤ C * boseOccupation (continuumIdealGap (βlim / 2 / 12) 0 x)
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (hqC _) (thermalBose_nonneg hpos.le)
    · change ‖if k ∈ A i then a i k else 0‖ ≤ G x
      rw [ite_eq_right hk, norm_zero]
      exact mul_nonneg hC (thermalBose_nonneg hpos.le)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun i ↦ F i x) l
      (𝓝 (boseOccupation (continuumIdealGap βlim 0 x) * q x)) := by
    filter_upwards [hxAE] with x hx
    let k (i : ι) := momentumGridIndex (h i) x
    let y (i : ι) := momentumGridPoint (h i) (k i)
    have hy : Tendsto y l (𝓝 x) := tendsto_momentumGridPoint_index hh ht x
    have hn : Tendsto (fun i ↦ momentumEuclideanNorm (y i)) l (𝓝 (momentumEuclideanNorm x)) :=
      continuous_momentumEuclideanNorm.continuousAt.tendsto.comp hy
    have hnorm := (norm_pos_iff.mpr hx).trans_le (coordinate_supNorm_le_momentumEuclideanNorm x)
    have hA : ∀ᶠ i in l, k i ∈ A i := by
      filter_upwards [(tendsto_order.1 hr₀).2 _ (half_pos hnorm),
        (tendsto_order.1 hn).1 (momentumEuclideanNorm x / 2) (by linarith),
        (tendsto_order.1 hn).2 (momentumEuclideanNorm x + 1) (by linarith),
        (tendsto_atTop.1 hR) (momentumEuclideanNorm x + 1)] with i hir hil hiu hiR
      exact (mem_thermalAnnulusModes _ _ _ _).2 ⟨hir.trans hil, hiu.le.trans hiR⟩
    have hgap : Tendsto (fun i ↦ idealModeGap (L i) (β i) (m i) (k i)) l
        (𝓝 (continuumIdealGap βlim 0 x)) :=
      hβ.mul ((tendsto_const_nhds.mul (hn.pow 2)).add hm₀)
    have ha := ((continuousAt_thermalBose (continuumIdealGap_zero_pos hβlim hx)).tendsto.comp hgap).mul
      (hq.continuousAt.tendsto.comp hy)
    refine ha.congr' ?_
    filter_upwards [hA] with i hi
    change a i (k i) = if k i ∈ A i then a i (k i) else 0
    rw [ite_eq_left hi]
  have hInt := tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall hmeas) hdom hG hlim
  refine (hInt.div_const ((2 * Real.pi) ^ 3)).congr' (Eventually.of_forall fun i ↦ ?_)
  change (∫ x, F i x) / (2 * Real.pi) ^ 3 = thermalWeylCovariance (L i) (β i) (m i) (r i) (R i) q
  rw [integral_momentumGridStep (hh i)]
  unfold thermalWeylCovariance
  change (h i ^ 3 * ∑ k ∈ A i, a i k) / (2 * Real.pi) ^ 3 = (∑ k ∈ A i, a i k) / (L i).val ^ 3
  dsimp only [h, thermalMomentumMesh]
  field_simp [(L i).property.ne', Real.pi_ne_zero]

theorem tendsto_thermalWeylCovariance {ι : Type*} {l : Filter ι}
    {L : ι → SideLength} {β m r R : ι → ℝ} {βlim : ℝ}
    (hL : Tendsto (fun i ↦ (L i).val) l atTop) (hβlim : 0 < βlim) (hβ : Tendsto β l (𝓝 βlim))
    (hm : ∀ i, 0 ≤ m i) (hm₀ : Tendsto m l (𝓝 0)) (hr : ∀ i, 0 < r i)
    (hr₀ : Tendsto r l (𝓝 0)) (hR : Tendsto R l atTop)
    {q : (Fin 3 → ℝ) → ℝ} (hq : Continuous q) {C : ℝ} (hC : 0 ≤ C)
    (hq₀ : ∀ x, 0 ≤ q x) (hqC : ∀ x, q x ≤ C) :
    Tendsto (fun i ↦ thermalWeylCovariance (L i) (β i) (m i) (r i) (R i) q) l
      (𝓝 (continuumThermalWeylCovariance βlim q)) := by
  let k := comap (fun i ↦ (L i).val) atTop ⊓
    (comap β (𝓝 βlim) ⊓ (comap m (𝓝 0) ⊓ (comap r (𝓝 0) ⊓ comap R atTop)))
  have : k.IsCountablyGenerated := by dsimp only [k]; infer_instance
  have hK : l ≤ k := le_inf (tendsto_iff_comap.mp hL) (le_inf (tendsto_iff_comap.mp hβ)
    (le_inf (tendsto_iff_comap.mp hm₀) (le_inf (tendsto_iff_comap.mp hr₀) (tendsto_iff_comap.mp hR))))
  refine (tendsto_thermalWeylCovariance_countablyGenerated (l := k) (tendsto_iff_comap.mpr inf_le_left)
    hβlim (tendsto_iff_comap.mpr (inf_le_right.trans inf_le_left)) hm
    (tendsto_iff_comap.mpr (inf_le_right.trans (inf_le_right.trans inf_le_left))) hr
    (tendsto_iff_comap.mpr (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
    (tendsto_iff_comap.mpr (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
    hq hC hq₀ hqC).mono_left hK

end
end BoseEinstein
