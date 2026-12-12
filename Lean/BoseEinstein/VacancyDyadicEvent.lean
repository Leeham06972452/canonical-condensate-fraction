import BoseEinstein.HardSphereVacancyInsertion
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Detecting a hole on dyadic time meshes

A continuous path that stays outside the open observation ball at every
dyadic time stays outside it throughout the period. Taking the
observation radius strictly above twice the core radius gives a bound
on the physical vacancy event from finite-mesh masses.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology
noncomputable section

/-- One of the mesh times including both endpoints of the half-period. -/
def vacancyDyadicTime (n : ℕ) (k : Fin (2 ^ n + 1)) : Time :=
  ⟨(k.val : ℝ) / ((2 ^ n : ℕ) : ℝ), ⟨by positivity,
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt))⟩⟩

private theorem vacancyDyadicTime_subset_succ (n : ℕ) :
    range (vacancyDyadicTime n) ⊆ range (vacancyDyadicTime (n + 1)) := by
  rintro _ ⟨k, rfl⟩
  have hk := Nat.le_of_lt_succ k.isLt
  let j : Fin (2 ^ (n + 1) + 1) := ⟨2 * k.val, by rw [pow_succ]; omega⟩
  refine ⟨j, Subtype.ext ?_⟩
  change ((2 * k.val : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) = (k.val : ℝ) / ((2 ^ n : ℕ) : ℝ)
  simp only [pow_succ (2 : ℕ) n, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem dense_vacancyDyadicTime : Dense (⋃ n, range (vacancyDyadicTime n)) := by
  intro t
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hLim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨n, hn⟩ := (hLim.eventually (gt_mem_nhds hε)).exists
  let d := ((2 ^ n : ℕ) : ℝ)
  let k := ⌊t.val * d⌋₊
  have hd : 0 < d := by dsimp only [d]; positivity
  have htd : 0 ≤ t.val * d := mul_nonneg t.property.1 hd.le
  have hk₀ : (k : ℝ) ≤ t.val * d := Nat.floor_le htd
  have hk₁ : t.val * d < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : (k : ℝ) ≤ d := hk₀.trans (mul_le_of_le_one_left hd.le t.property.2)
  let j : Fin (2 ^ n + 1) := ⟨k, Nat.lt_succ_of_le (Nat.cast_le.mp hk)⟩
  refine ⟨vacancyDyadicTime n j, mem_iUnion.mpr ⟨n, mem_range_self j⟩, ?_⟩
  change dist t.val ((k : ℝ) / d) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mpr hk₀))]
  have hGap : t.val - (k : ℝ) / d < 1 / d := by
    rw [sub_lt_iff_lt_add, ← add_div, add_comm (1 : ℝ)]
    exact (lt_div_iff₀ hd).mpr hk₁
  have hRecip : 1 / d = (1 / 2 : ℝ) ^ n := by
    unfold d
    push_cast
    rw [div_pow, one_pow]
  exact hGap.trans (hRecip.symm ▸ hn)

/-- A site stays clear at the sampled times in both branches of the period. -/
def vacancyDyadicEvent (b : Box) (t r : ℝ) (z : Torus b.side) (n : ℕ) :
    Set (CanonicalLoopSample b) :=
  {p | ∀ (k : Fin (2 ^ n + 1)) (i : Fin b.particles),
    r ≤ torusDistance b.side ((singletonBathBranches b t p).1 (vacancyDyadicTime n k) i) z ∧
    r ≤ torusDistance b.side ((singletonBathBranches b t p).2 (vacancyDyadicTime n k) i) z}

theorem measurableSet_vacancyDyadicEvent (b : Box) (t r : ℝ) (z : Torus b.side) (n : ℕ) :
    MeasurableSet (vacancyDyadicEvent b t r z n) := by
  rw [show vacancyDyadicEvent b t r z n = ⋂ k : Fin (2 ^ n + 1), ⋂ i : Fin b.particles,
    {p | r ≤ torusDistance b.side ((singletonBathBranches b t p).1 (vacancyDyadicTime n k) i) z} ∩
    {p | r ≤ torusDistance b.side ((singletonBathBranches b t p).2 (vacancyDyadicTime n k) i) z}
    from by ext p; simp only [vacancyDyadicEvent, mem_ofPred_eq, mem_iInter, mem_inter_iff]]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iInter
  intro i
  have hC : Continuous (fun ω : ConfigurationPath b.particles b.side ↦ ω (vacancyDyadicTime n k)) :=
    continuous_eval_const _
  have hE : Measurable (fun ω : ConfigurationPath b.particles b.side ↦ ω (vacancyDyadicTime n k) i) :=
    (measurable_pi_apply i).comp hC.measurable
  have hB := measurable_singletonBathBranches b t
  have hR := (continuous_torusDistance_right b.side z).measurable
  exact (measurableSet_le measurable_const (hR.comp (hE.comp hB.fst))).inter
    (measurableSet_le measurable_const (hR.comp (hE.comp hB.snd)))

theorem antitone_vacancyDyadicEvent (b : Box) (t r : ℝ) (z : Torus b.side) :
    Antitone (vacancyDyadicEvent b t r z) := by
  apply antitone_nat_of_succ_le
  intro n p hp k i
  obtain ⟨j, hj⟩ := vacancyDyadicTime_subset_succ n (mem_range_self k)
  simpa only [hj] using hp j i

set_option maxHeartbeats 700000 in
/-- Clearance on all mesh levels gives vacancy for any smaller radius. -/
theorem iInter_vacancyDyadicEvent_subset_vacantSiteEvent (b : Box) (t : ℝ) {R r : ℝ}
    (hR : R < r) (z : Torus b.side) :
    (⋂ n, vacancyDyadicEvent b t r z n) ⊆ vacantSiteEvent b t R z := by
  intro p hp
  have h (n : ℕ) : p ∈ vacancyDyadicEvent b t r z n := mem_iInter.mp hp n
  have hAll (ω : ConfigurationPath b.particles b.side)
      (hTest : ∀ n (k : Fin (2 ^ n + 1)) i, r ≤ torusDistance b.side (ω (vacancyDyadicTime n k) i) z)
      (s : Time) (i : Fin b.particles) : R < torusDistance b.side (ω s i) z := by
    let S : Set Time := {u | r ≤ torusDistance b.side (ω u i) z}
    have hS : IsClosed S := isClosed_le continuous_const
      ((continuous_torusDistance_right b.side z).comp ((continuous_apply i).comp ω.continuous))
    have hSub : (⋃ n, range (vacancyDyadicTime n)) ⊆ S := by
      rintro u hu
      obtain ⟨n, k, rfl⟩ := mem_iUnion.mp hu
      exact hTest n k i
    have hC : s ∈ closure (⋃ n, range (vacancyDyadicTime n)) := dense_vacancyDyadicTime s
    exact hR.trans_le (closure_minimal hSub hS hC)
  constructor
  · rintro _ ⟨s, rfl⟩ i
    exact hAll _ (fun n k i ↦ (h n k i).1) s i
  · rintro _ ⟨s, rfl⟩ i
    exact hAll _ (fun n k i ↦ (h n k i).2) s i

/-- A uniform finite-mesh lower bound passes to the vacancy weight. -/
theorem le_vacantSiteEvent_measure_of_dyadic (b : Box) (t : ℝ) {R r : ℝ} (hR : R < r)
    (z : Torus b.side) (μ : Measure (CanonicalLoopSample b)) [IsFiniteMeasure μ]
    (W : ℝ≥0∞) (hLower : ∀ n, W ≤ μ (vacancyDyadicEvent b t r z n)) :
    W ≤ μ (vacantSiteEvent b t R z) := by
  refine le_trans ?_ (measure_mono (iInter_vacancyDyadicEvent_subset_vacantSiteEvent b t hR z))
  rw [(antitone_vacancyDyadicEvent b t r z).measure_iInter
    (fun n ↦ (measurableSet_vacancyDyadicEvent b t r z n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf hLower

end
end BoseEinstein
