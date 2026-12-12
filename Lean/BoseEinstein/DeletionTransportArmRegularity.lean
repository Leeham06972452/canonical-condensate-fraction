import BoseEinstein.DeletionTransportArmModulusProbability
import BoseEinstein.DeletionTransportArmMeshModulus

/-! # Regularity of the physical lifted arm on a good mesh -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.PathCutoff OAI.HardSphere.Wiener
open scoped Topology ENNReal

noncomputable section

/-- The actual lifted path adds at most its deterministic linear drift to
the centered fluctuation modulus. -/
theorem dist_leg_le_of_notMem_deletionArmBadMesh {n : ℕ} (hn : 0 < n)
    (t : ℝ) (a x : Point) (β : OAI.HardSphere.Bridge.Noise) {δ D : ℝ}
    (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hChord : ∀ j, |x j - a j| ≤ D)
    (hGood : β ∉ deletionArmBadMesh t n δ) {s q : Time}
    (hTime : |(s : ℝ) - (q : ℝ)| ≤ 1 / (n : ℝ)) :
    dist (leg t a x β s) (leg t a x β q) ≤ 4 * δ + D * |(s : ℝ) - (q : ℝ)| := by
  let W (s : Time) : Point := fun j ↦ Real.sqrt (2 * t) * β j s
  have hBin (i : Fin n) (v : Time) : dist (W (meshTime i v)) (W (meshTime i 0)) ≤ δ := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hδ).2
    intro j
    change |Real.sqrt (2 * t) * β j (meshTime i v) - Real.sqrt (2 * t) * β j (meshTime i 0)| ≤ δ
    rw [← mul_sub]
    refine (pinnedBridgeBin_eval t i β v j).trans ?_
    exact le_of_not_ge (fun h ↦ hGood (mem_iUnion.mpr ⟨i, h⟩))
  have hNoise := dist_le_four_mul_of_meshBin hn W hBin hTime
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (by positivity) (mul_nonneg hD (abs_nonneg _)))).2
  intro j
  have hN : |W s j - W q j| ≤ 4 * δ := by
    rw [dist_eq_norm] at hNoise
    exact ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4 * δ)).1 hNoise) j
  have hM : mean a x s j - mean a x q j = ((s : ℝ) - (q : ℝ)) * (x j - a j) := by
    unfold mean
    ring
  change |mean a x s j + W s j - (mean a x q j + W q j)| ≤ _
  rw [show mean a x s j + W s j - (mean a x q j + W q j) =
    (W s j - W q j) + (mean a x s j - mean a x q j) by ring, hM]
  refine (abs_add_le _ _).trans (add_le_add hN ?_)
  rw [abs_mul, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hChord j) (abs_nonneg _)

/-- The rounded mesh covers differences up to the prescribed physical
duration by two steps. The chord contributes at most its linear drift
budget over that duration. -/
theorem dist_leg_le_of_notMem_deletionArmBadMesh_scaled
    {t u α δ D d : ℝ} (ht : 0 < t) (hu : 0 < u) (htm : u ^ α ≤ t)
    (a x : Point) (β : OAI.HardSphere.Bridge.Noise)
    (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hChord : ∀ j, |x j - a j| ≤ D)
    (hDrift : D * u ^ α ≤ t * d)
    (hGood : β ∉ deletionArmBadMesh t (deletionArmBinCount t u α) δ) {s q : Time}
    (hTime : t * |(s : ℝ) - (q : ℝ)| ≤ u ^ α) :
    dist (leg t a x β s) (leg t a x β q) ≤ 8 * δ + d := by
  let n := deletionArmBinCount t u α
  have hα : 0 < u ^ α := Real.rpow_pos_of_pos hu _
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos ht hα)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRound : (n : ℝ) ≤ t / u ^ α + 1 := (Nat.ceil_lt_add_one (div_nonneg ht.le hα.le)).le
  have hh := mul_le_mul_of_nonneg_right hRound hα.le
  rw [add_mul, one_mul, div_mul_cancel₀ _ hα.ne'] at hh
  have hWidth : u ^ α ≤ 2 * t / (n : ℝ) := (le_div_iff₀ hnR).mpr (by linarith only [hh, htm])
  have hStep : |(s : ℝ) - (q : ℝ)| / 2 ≤ 1 / (n : ℝ) := by
    have h := hTime.trans hWidth
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * t by positivity)).mp
    convert h using 1 <;> ring
  let m : Time := ⟨((s : ℝ) + (q : ℝ)) / 2, ⟨by linarith [s.property.1, q.property.1],
    by linarith [s.property.2, q.property.2]⟩⟩
  have hS : |(s : ℝ) - (m : ℝ)| = |(s : ℝ) - (q : ℝ)| / 2 := by
    change |(s : ℝ) - ((s : ℝ) + (q : ℝ)) / 2| = _
    rw [show (s : ℝ) - ((s : ℝ) + (q : ℝ)) / 2 = ((s : ℝ) - (q : ℝ)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hQ : |(m : ℝ) - (q : ℝ)| = |(s : ℝ) - (q : ℝ)| / 2 := by
    change |((s : ℝ) + (q : ℝ)) / 2 - (q : ℝ)| = _
    rw [show ((s : ℝ) + (q : ℝ)) / 2 - (q : ℝ) = ((s : ℝ) - (q : ℝ)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hS' := dist_leg_le_of_notMem_deletionArmBadMesh hn t a x β hδ hD hChord hGood (hS.trans_le hStep)
  have hQ' := dist_leg_le_of_notMem_deletionArmBadMesh hn t a x β hδ hD hChord hGood (hQ.trans_le hStep)
  rw [hS] at hS'
  rw [hQ] at hQ'
  have hDrift' : D * |(s : ℝ) - (q : ℝ)| ≤ d := by
    apply (mul_le_mul_iff_of_pos_left ht).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hTime hD).trans hDrift
  linarith only [dist_triangle (leg t a x β s) (leg t a x β m) (leg t a x β q), hS', hQ', hDrift']

end
end BoseEinstein
