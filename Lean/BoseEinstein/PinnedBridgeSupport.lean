import BoseEinstein.PinnedBridgeMeshApproximation
import BoseEinstein.ConfinementBridge
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform Brownian bridge support on compact target sets

The finite mesh increments have a strictly positive Gaussian density.
The centered sub-bridges are independent and have positive probability
of small deviations. This gives a positive uniform tube probability
for every compact family of pinned continuous paths.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
noncomputable section

private theorem stepChainDensity_pos {t : ℝ} (ht : 0 < t) (M : ℕ) (z : Fin M → ℝ) :
    0 < stepChainDensity t M z := by
  have hv₁ : 0 < (2 * t).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  unfold stepChainDensity
  exact ENNReal.div_pos (ENNReal.mul_pos
    (Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (gaussianPDF_pos 0 hv₁.ne' _).ne'))
    (gaussianPDF_pos 0 hv₁.ne' _).ne').ne' gaussianPDF_ne_top

set_option maxHeartbeats 1250000 in
/-- Every uniform neighborhood of a continuous path pinned at zero has
positive mass under the centered Brownian bridge law. -/
theorem bridgeLaw_measure_ball_pos (g : C(Time, ℝ)) (hg₀ : g 0 = 0) (hg₁ : g 1 = 0)
    {ε : ℝ} (hε : 0 < ε) : 0 < bridgeLaw (Metric.ball g ε) := by
  let r := ε / 4
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨d, hd, hMod⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous)) r hr
  obtain ⟨M, hM⟩ := exists_nat_gt d⁻¹
  let N := ((M + 1 : ℕ) : ℝ)
  let t := (2 * N)⁻¹
  let δ := r / N
  have hN : 0 < N := by dsimp only [N]; positivity
  have ht : 0 < t := inv_pos.mpr (mul_pos (by norm_num) hN)
  have hδ : 0 < δ := div_pos hr hN
  have hdN : N⁻¹ < d := (inv_lt_comm₀ hN hd).mpr (hM.trans_le (by simp [N]))
  let z (i : Fin M) := bridgeAllStepDisp t g i.castSucc
  let D : Set (Fin M → ℝ) := univ.pi (fun i ↦ Metric.ball (z i) δ)
  let B : Set (Fin (M + 1) → C(Time, ℝ)) := univ.pi (fun _ ↦ Metric.ball 0 r)
  let ν := (volume : Measure (Fin M → ℝ)).withDensity (stepChainDensity t M)
  let V : Measure (Fin (M + 1) → C(Time, ℝ)) := Measure.pi (fun _ ↦ bridgeLaw)
  have hOpen : IsOpen D := isOpen_set_pi (finite_univ) (fun _ _ ↦ Metric.isOpen_ball)
  have hD : 0 < ν D := by
    have hvol : 0 < (volume : Measure (Fin M → ℝ)) D := hOpen.measure_pos _ ⟨z,
      mem_univ_pi.mpr (fun i ↦ Metric.mem_ball_self hδ)⟩
    have hSupp : Function.support (stepChainDensity t M) = univ :=
      eq_univ_of_forall (fun z' ↦ (stepChainDensity_pos ht M z').ne')
    rw [withDensity_apply _ hOpen.measurableSet, setLIntegral_pos_iff (measurable_stepChainDensity t M), hSupp, univ_inter]
    exact hvol
  have hB₀ : MeasurableSet B := MeasurableSet.pi countable_univ (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  have hB : 0 < V B := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (bridgeLaw_measure_ball_zero_pos hr).ne'))
  have hSplit := bridgeSplit_preserving ht M
  have hTube : 0 < bridgeLaw (bridgeSplit t M ⁻¹' (D ×ˢ B)) := by
    rw [← Measure.map_apply hSplit.measurable (hOpen.measurableSet.prod hB₀), hSplit.map_eq, Measure.prod_prod]
    exact ENNReal.mul_pos hD.ne' hB.ne'
  refine hTube.trans_le (measure_mono_ae ?_)
  filter_upwards [bridge_endpoints] with f hf hDf
  have hS (i : Fin M) :
      |bridgeAllStepDisp t f i.castSucc - bridgeAllStepDisp t g i.castSucc| ≤ δ := by
    have hi := (mem_univ_pi.mp hDf.1) i
    exact (show dist (bridgeAllStepDisp t f i.castSucc) (z i) < δ from hi).le
  have hP (i : Fin (M + 1)) : ‖bridgeStepPiece f i‖ ≤ r := by
    have hi := (mem_univ_pi.mp hDf.2) i
    change dist (bridgeStepPiece f i) 0 < r at hi
    exact (by simpa only [dist_zero_right] using hi : ‖bridgeStepPiece f i‖ < r).le
  have hδN : N * δ ≤ r := by dsimp only [δ]; rw [mul_div_cancel₀ _ hN.ne']
  have hClose := dist_bridge_le_of_mesh_deviations M hr hδ.le hδN f g
    (hf.1.trans hg₀.symm) (hf.2.trans hg₁.symm) hS hP
    (fun s u hd' ↦ (show dist (g s) (g u) < r from hMod (hd'.trans_lt hdN)).le)
  exact hClose.trans_lt (by dsimp only [r]; linarith)

/-- A compact set of pinned target paths has a common positive tube
probability at every fixed positive uniform radius. -/
theorem exists_uniform_bridgeLaw_ball_lower (K : Set C(Time, ℝ)) (hK : IsCompact K)
    (hPin : ∀ g ∈ K, g 0 = 0 ∧ g 1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ g ∈ K, p ≤ bridgeLaw (Metric.ball g ε) := by
  by_cases hN : K.Nonempty
  · obtain ⟨S, hS, hF, hCov⟩ := hK.finite_cover_balls (show 0 < ε / 2 by positivity)
    have hSN : S.Nonempty := by
      obtain ⟨x, hx⟩ := hN
      obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hCov hx)
      exact ⟨y, hy⟩
    obtain ⟨g₀, hg₀, hMin⟩ := Set.exists_min_image S (fun g ↦ bridgeLaw (Metric.ball g (ε / 2))) hF hSN
    let p := bridgeLaw (Metric.ball g₀ (ε / 2))
    have h₀ := hPin g₀ (hS hg₀)
    refine ⟨p, bridgeLaw_measure_ball_pos g₀ h₀.1 h₀.2 (by positivity), fun g hg ↦ ?_⟩
    obtain ⟨y, hy, hgy⟩ := mem_iUnion₂.mp (hCov hg)
    refine (hMin y hy).trans (measure_mono ?_)
    intro z hz
    change dist z g < ε
    have hzy : dist z y < ε / 2 := hz
    have hyg : dist y g < ε / 2 := by rw [dist_comm]; exact hgy
    linarith [dist_triangle z y g]
  · refine ⟨1, zero_lt_one, fun g hg ↦ ?_⟩
    exact (hN ⟨g, hg⟩).elim

/-- A compact pinned target family gives a product tube bound for any
number of particle coordinates. -/
theorem exists_uniform_coordinateBridge_ball_lower (K : Set C(Time, ℝ)) (hK : IsCompact K)
    (hPin : ∀ g ∈ K, g 0 = 0 ∧ g 1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∀ (N : ℕ) (g : CoordinatePaths N), (∀ j, g j ∈ K) →
      p ^ (3 * N) ≤ coordinateBridge N (univ.pi (fun j ↦ Metric.ball (g j) ε)) := by
  obtain ⟨p, hp, hTube⟩ := exists_uniform_bridgeLaw_ball_lower K hK hPin hε
  let c := min p 1
  refine ⟨c, lt_min hp zero_lt_one, min_le_right _ _, fun N g hG ↦ ?_⟩
  rw [coordinateBridge, Measure.pi_pi]
  calc
    _ = ∏ _j : OAI.HardSphere.Direction N, c := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
    _ ≤ _ := Finset.prod_le_prod (fun j _ ↦ (min_le_left p 1).trans (hTube (g j) (hG j)))

end
end BoseEinstein
