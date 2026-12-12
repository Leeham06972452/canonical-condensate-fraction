import BoseEinstein.TorusLocalPosition
import BoseEinstein.SingletonPathLocalization

/-!
# Small positive clearance for two lifted Brownian paths
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

/-- The distance stays above the required clearance and enters a
smaller margin above it at some time. -/
def smallPositiveClearance {X : Type*} (d : X × Time → ℝ) (a δ : ℝ) : Set X :=
  {x | (∀ u : Time, a < d (x, u)) ∧ ∃ u : Time, d (x, u) ≤ a + δ}

private theorem isClosed_exists_time_le {X : Type*} [TopologicalSpace X]
    {d : X × Time → ℝ} (hd : Continuous d) (r : ℝ) :
    IsClosed {x | ∃ u : Time, d (x, u) ≤ r} := by
  let S : Set (X × Time) := {p | d p ≤ r}
  have hS : IsClosed S := isClosed_le hd continuous_const
  have h : {x | ∃ u : Time, d (x, u) ≤ r} = Prod.fst '' S := by
    ext x
    simp only [S, mem_ofPred_eq, mem_image, Prod.exists]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨x, u, hu, rfl⟩
    · rintro ⟨x', u, hu, rfl⟩
      exact ⟨u, hu⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace S hS

theorem measurableSet_smallPositiveClearance {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : X × Time → ℝ} (hd : Continuous d) (a δ : ℝ) :
    MeasurableSet (smallPositiveClearance d a δ) := by
  have h :
      smallPositiveClearance d a δ = {x | ∃ u : Time, d (x, u) ≤ a}ᶜ ∩ {x | ∃ u : Time, d (x, u) ≤ a + δ} := by
    ext x
    simp only [smallPositiveClearance, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, not_exists, not_le]
  rw [h]
  exact (isClosed_exists_time_le hd a).measurableSet.compl.inter (isClosed_exists_time_le hd (a + δ)).measurableSet

set_option maxHeartbeats 950000 in
/-- On a fixed finite measure space, a continuous positive clearance on
the compact time interval cannot fit inside arbitrarily small margins. -/
theorem tendsto_measure_smallPositiveClearance {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {d : X × Time → ℝ} (hd : Continuous d) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ μ (smallPositiveClearance d a (1 / (n + 1 : ℝ)))) atTop (𝓝 0) := by
  let S (n : ℕ) := smallPositiveClearance d a (1 / (n + 1 : ℝ))
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_smallPositiveClearance hd a _
  have hm : Antitone S := by
    intro i j hij x hx
    obtain ⟨u, hu⟩ := hx.2
    have h₁ : (0 : ℝ) < i + 1 := by positivity
    have h₂ : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hij) le_rfl
    exact ⟨hx.1, u, hu.trans (add_le_add le_rfl (one_div_le_one_div_of_le h₁ h₂))⟩
  have hEmpty : (⋂ n, S n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    let F (u : Time) := d (x, u)
    have hF : Continuous F := hd.comp (continuous_const.prodMk continuous_id)
    obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
    have hPos : 0 < F u - a := sub_pos.mpr ((mem_iInter.mp hx 0).1 u)
    have hLim : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hLim).2 (F u - a) hPos).exists
    obtain ⟨v, hv⟩ := (mem_iInter.mp hx n).2
    have hMin := hu (mem_univ v)
    change F u ≤ F v at hMin
    change F v ≤ a + 1 / (n + 1 : ℝ) at hv
    linarith
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hS n).nullMeasurableSet) hm ⟨0, measure_ne_top μ _⟩
  rw [hEmpty, measure_empty] at h
  exact h

/-- A free Euclidean trajectory with a prescribed initial position
before projection to the torus. -/
def liftedFreePosition {k : ℕ} (t : ℝ) (w : CoordinatePaths k) (X : Fin k → Position) (j : Fin k) (u : Time) :
    Position :=
  X j + WithLp.toLp 2 (fun d : Fin 3 ↦ Real.sqrt (2 * t) * w (j, d) u)

theorem continuous_liftedFreePosition {k : ℕ} (t : ℝ) (j : Fin k) :
    Continuous (fun p : (CoordinatePaths k × (Fin k → Position)) × Time ↦
      liftedFreePosition t p.1.1 p.1.2 j p.2) := by
  let P := (CoordinatePaths k × (Fin k → Position)) × Time
  have hX : Continuous (fun p : P ↦ p.1.2 j) := (continuous_apply j).comp continuous_fst.snd
  have hW (d : Fin 3) : Continuous (fun p : P ↦ p.1.1 (j, d) p.2) :=
    ((continuous_apply (j, d)).comp continuous_fst.fst).eval continuous_snd
  exact hX.add ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi (fun d ↦ (hW d).const_mul _)))

/-- The distance between the lifted pair as a function of the Wiener
coordinates, the two starting positions, and time. -/
def liftedPairDistance (t : ℝ) (p : (CoordinatePaths 2 × (Fin 2 → Position)) × Time) : ℝ :=
  ‖liftedFreePosition t p.1.1 p.1.2 0 p.2 - liftedFreePosition t p.1.1 p.1.2 1 p.2‖

/-- The law of the two free lifts based at a bounded set of starts. -/
def boundedLiftedPairLaw (R : ℝ) : Measure (CoordinatePaths 2 × (Fin 2 → Position)) :=
  (coordinateWiener 2).prod ((volume : Measure (Fin 2 → Position)).restrict (Metric.closedBall 0 R))

theorem tendsto_boundedLiftedPairLaw_smallPositiveClearance (t a R : ℝ) :
    Tendsto (fun n : ℕ ↦ boundedLiftedPairLaw R (smallPositiveClearance (liftedPairDistance t) a (1 / (n + 1 : ℝ))))
      atTop (𝓝 0) := by
  let ν := (volume : Measure (Fin 2 → Position)).restrict (Metric.closedBall 0 R)
  let _ : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure (Fin 2 → Position)).restrict (Metric.closedBall 0 R)) univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (isCompact_closedBall (0 : Fin 2 → Position) R).measure_lt_top⟩
  have hD : Continuous (liftedPairDistance t) :=
    ((continuous_liftedFreePosition t 0).sub (continuous_liftedFreePosition t 1)).norm
  exact tendsto_measure_smallPositiveClearance ((coordinateWiener 2).prod ν) hD a

end
end BoseEinstein
