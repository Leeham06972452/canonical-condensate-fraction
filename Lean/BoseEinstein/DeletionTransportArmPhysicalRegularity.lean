import BoseEinstein.DeletionTransportArmQuality
import BoseEinstein.OpenArmPhysicalFreezeTests

/-! # The Euclidean modulus tested by physical arm freezing -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking OAI.HardSphere.PathCutoff
open OAI.HardSphere.Wiener (Time incrementMap incrementMap_apply)

noncomputable section

private theorem euclidean_norm_le_sum_abs (z : Position) :
    ‖z‖ ≤ ∑ j : Fin 3, |z j| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1)),
    mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 2)),
    mul_nonneg (abs_nonneg (z 1)) (abs_nonneg (z 2))]

private def centeredArmPosition (t : ℝ) (β : Noise) (s : Time) : Position :=
  WithLp.toLp 2 fun j ↦ Real.sqrt (2 * t) * β j s

/-- The bin fluctuation sums the coordinate suprema and therefore
dominates the actual Euclidean fluctuation with the same threshold. -/
private theorem dist_centeredArmPosition_meshBin_le {n : ℕ} (t : ℝ)
    (β : Noise) (i : Fin n) (q : Time) :
    dist (centeredArmPosition t β (meshTime i q)) (centeredArmPosition t β (meshTime i 0)) ≤
      pinnedBridgeBinFluctuation t i β := by
  rw [dist_eq_norm]
  apply (euclidean_norm_le_sum_abs _).trans
  rw [pinnedBridgeBinFluctuation, incrementSize, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change |Real.sqrt (2 * t) * β j (meshTime i q) - Real.sqrt (2 * t) * β j (meshTime i 0)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← Real.norm_eq_abs, ← mesh_suffix_time, ← incrementMap_apply]
  exact ContinuousMap.norm_coe_le_norm _ _

private theorem scaled_bridge_mesh_width {t u α : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hClock : u ^ α ≤ t) :
    let n := deletionArmBinCount t u α
    0 < n ∧ ∀ {s q : Time}, t * |(s : ℝ) - (q : ℝ)| ≤ u ^ α →
      |(s : ℝ) - (q : ℝ)| / 2 ≤ 1 / (n : ℝ) := by
  intro n
  have hα : 0 < u ^ α := Real.rpow_pos_of_pos hu _
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos ht hα)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRound : (n : ℝ) ≤ t / u ^ α + 1 := (Nat.ceil_lt_add_one (div_nonneg ht.le hα.le)).le
  have hh := mul_le_mul_of_nonneg_right hRound hα.le
  rw [add_mul, one_mul, div_mul_cancel₀ _ hα.ne'] at hh
  have hWidth : u ^ α ≤ 2 * t / (n : ℝ) := (le_div_iff₀ hnR).mpr (by linarith only [hh, hClock])
  refine ⟨hn, ?_⟩
  intro s q hTime
  have h := hTime.trans hWidth
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * t by positivity)).mp
  convert h using 1 <;> ring

/-- The physical Euclidean modulus under the original bridge mesh
event. Its deterministic term uses the Euclidean lifted chord. -/
theorem dist_leg_euclidean_le_of_notMem_deletionArmBadMesh_scaled
    {t u α δ D d : ℝ} (ht : 0 < t) (hu : 0 < u) (hClock : u ^ α ≤ t)
    (a x : Point) (β : Noise) (hD : 0 ≤ D)
    (hChord : openArmLiftedNorm (x - a) ≤ D) (hDrift : D * u ^ α ≤ t * d)
    (hGood : β ∉ deletionArmBadMesh t (deletionArmBinCount t u α) δ) {s q : Time}
    (hTime : t * |(s : ℝ) - (q : ℝ)| ≤ u ^ α) :
    dist (WithLp.toLp 2 (leg t a x β s) : Position) (WithLp.toLp 2 (leg t a x β q)) ≤ 8 * δ + d := by
  let W := centeredArmPosition t β
  let n := deletionArmBinCount t u α
  obtain ⟨hn, hStep⟩ := scaled_bridge_mesh_width ht hu hClock
  have hStep := hStep hTime
  have hBin (i : Fin n) (p : Time) :
      dist (W (meshTime i p)) (W (meshTime i 0)) ≤ δ :=
    (dist_centeredArmPosition_meshBin_le t β i p).trans
      (le_of_not_ge (fun h ↦ hGood (mem_iUnion.mpr ⟨i, h⟩)))
  let m : Time := ⟨((s : ℝ) + (q : ℝ)) / 2, by
    exact ⟨by linarith [s.property.1, q.property.1], by linarith [s.property.2, q.property.2]⟩⟩
  have hSm : |(s : ℝ) - (m : ℝ)| = |(s : ℝ) - (q : ℝ)| / 2 := by
    change |(s : ℝ) - ((s : ℝ) + (q : ℝ)) / 2| = _
    rw [show (s : ℝ) - ((s : ℝ) + (q : ℝ)) / 2 = ((s : ℝ) - (q : ℝ)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hMq : |(m : ℝ) - (q : ℝ)| = |(s : ℝ) - (q : ℝ)| / 2 := by
    change |((s : ℝ) + (q : ℝ)) / 2 - (q : ℝ)| = _
    rw [show ((s : ℝ) + (q : ℝ)) / 2 - (q : ℝ) = ((s : ℝ) - (q : ℝ)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hNoise : dist (W s) (W q) ≤ 8 * δ := by
    have hS := dist_le_four_mul_of_meshBin hn W hBin (hSm.trans_le hStep)
    have hQ := dist_le_four_mul_of_meshBin hn W hBin (hMq.trans_le hStep)
    linarith only [dist_triangle (W s) (W m) (W q), hS, hQ]
  have hDeterministic : |(s : ℝ) - (q : ℝ)| * D ≤ d := by
    apply (mul_le_mul_iff_of_pos_left ht).mp
    rw [mul_comm _ D, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hTime hD).trans hDrift
  have hEq : (WithLp.toLp 2 (leg t a x β s) : Position) - WithLp.toLp 2 (leg t a x β q) =
      (W s - W q) + ((s : ℝ) - (q : ℝ)) • (WithLp.toLp 2 (x - a) : Position) := by
    ext j
    change mean a x s j + Real.sqrt (2 * t) * β j s - (mean a x q j + Real.sqrt (2 * t) * β j q) =
      (Real.sqrt (2 * t) * β j s - Real.sqrt (2 * t) * β j q) + ((s : ℝ) - (q : ℝ)) * (x j - a j)
    unfold mean
    ring
  rw [dist_eq_norm, hEq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [← dist_eq_norm]
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hChord (abs_nonneg _)).trans hDeterministic

private theorem elapsedClock_dist_scale {t s q : ℝ} (ht : 0 < t) (hs : s ∈ Icc (0 : ℝ) t)
    (hq : q ∈ Icc (0 : ℝ) t) :
    t * |(openArmElapsedClock t s : ℝ) - (openArmElapsedClock t q : ℝ)| = |s - q| := by
  rw [openArmElapsedClock_val ht hs, openArmElapsedClock_val ht hq, ← sub_div, abs_div, abs_of_pos ht]
  field_simp

/-- The checked mesh-good event passes the actual Euclidean regularity
test on every elementary interval of the lifted arm. -/
theorem deletionArmBasicGood_physicalRegular {t r u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hClock : u ^ (1 / 4 : ℝ) ≤ t) (hr : 0 ≤ r) (a x : Point) (β : Noise)
    (hChord : openArmLiftedNorm (x - a) ≤ 6 * r)
    (hCoarseDrift : 6 * r * u ^ (1 / 4 : ℝ) ≤ t * (u ^ (1 / 16 : ℝ) / 20))
    (hFineDrift : 6 * r * u ^ (7 / 4 : ℝ) ≤ t * (u ^ (4 / 5 : ℝ) / 2))
    (hGood : β ∈ deletionArmBasicGood t a x r u) {I : Set ℝ} (hI : I ⊆ Icc 0 t) :
    MarkedSegment.RegularPiece u
      (fun s ↦ (WithLp.toLp 2 (openArmPinnedEval t (openArmElapsedClock t) (a, x, β) s) : Position)) I := by
  have hFineClock : u ^ (7 / 4 : ℝ) ≤ t :=
    (Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num : (1 / 4 : ℝ) ≤ 7 / 4)).trans hClock
  constructor
  · intro s hs q hq hGap
    have hTime := (elapsedClock_dist_scale ht (hI hs) (hI hq)).trans_le hGap
    have h := dist_leg_euclidean_le_of_notMem_deletionArmBadMesh_scaled ht hu hClock a x β
      (by positivity) hChord hCoarseDrift hGood.1.2 hTime
    change dist (WithLp.toLp 2 (leg t a x β (openArmElapsedClock t s)) : Position)
      (WithLp.toLp 2 (leg t a x β (openArmElapsedClock t q))) ≤ _
    linarith only [h]
  · intro s hs q hq hGap
    have hTime := (elapsedClock_dist_scale ht (hI hs) (hI hq)).trans_le hGap
    have h := dist_leg_euclidean_le_of_notMem_deletionArmBadMesh_scaled ht hu hFineClock a x β
      (by positivity) hChord hFineDrift hGood.2 hTime
    change dist (WithLp.toLp 2 (leg t a x β (openArmElapsedClock t s)) : Position)
      (WithLp.toLp 2 (leg t a x β (openArmElapsedClock t q))) ≤ _
    linarith only [h]

end
end BoseEinstein
