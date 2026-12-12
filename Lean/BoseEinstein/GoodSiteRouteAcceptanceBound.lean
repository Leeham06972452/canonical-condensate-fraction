import BoseEinstein.GoodSiteRouteAcceptanceHierarchy
import BoseEinstein.GoodSiteRouteAcceptanceObstacle

/-!
# The uniform route acceptance estimate

The bound uses the joint badness estimate for separated coarse cubes and
the one-block estimates below the coarse scale. The result is uniform in
both subdivision depths and the prescribed endpoints.
-/

namespace BoseEinstein.GoodSiteRouting

open MeasureTheory Filter
open scoped ENNReal Topology

/-- A bound depending on the fine-scale binary-witness base and the fixed
branching factor. -/
noncomputable def rejectionBound (b : ℕ) (p : ℝ) : ℝ :=
  let q := (b : ℝ) ^ 6 * p ^ (1 / (61 ^ 3 : ℝ))
  2 * (b : ℝ) ^ 3 * (p / (1 - p)) + 2 * (b : ℝ) ^ 3 * (q / (1 - q)) + q

theorem tendsto_rejectionBound (b : ℕ) : Tendsto (rejectionBound b) (𝓝 0) (𝓝 0) := by
  let q (p : ℝ) := (b : ℝ) ^ 6 * p ^ (1 / (61 ^ 3 : ℝ))
  have hExp : 0 < (1 / (61 ^ 3 : ℝ)) := by positivity
  have hq : Tendsto q (𝓝 0) (𝓝 0) := by
    simpa [q, Real.zero_rpow hExp.ne'] using
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hExp.le)).tendsto.const_mul ((b : ℝ) ^ 6))
  have hId : Tendsto (fun p : ℝ ↦ p) (𝓝 0) (𝓝 0) := tendsto_id
  have hQuot : Tendsto (fun p : ℝ ↦ p / (1 - p)) (𝓝 0) (𝓝 0) := by
    have hOne : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
    have hDen : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝 0) (𝓝 1) := by
      simpa only [sub_zero] using hOne.sub hId
    simpa only [Pi.div_def, zero_div] using hId.div hDen one_ne_zero
  change Tendsto (fun p : ℝ ↦ 2 * (b : ℝ) ^ 3 * (p / (1 - p)) +
    2 * (b : ℝ) ^ 3 * (q p / (1 - q p)) + q p) (𝓝 0) (𝓝 0)
  simpa only [Function.comp_apply, mul_zero, add_zero] using
    ((hQuot.const_mul (2 * (b : ℝ) ^ 3)).add
      ((hQuot.comp hq).const_mul (2 * (b : ℝ) ^ 3))).add hq

/-- The bad blocks are generated from the fine-grid predicate `leaf`, and
the endpoint acceptance rule uses the enclosing box of each bad pattern. -/
theorem measure_routeObstacle_rejected_le {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (hb : 0 < b) (μ : Measure Ω) [IsFiniteMeasure μ] (H J : ℕ)
    (leaf : Ω → (l : ℕ) → Child (b ^ l) → Prop) (x y : ℕ → Child b) {p : ℝ≥0∞}
    (hp : p < 1) (hq : (b : ℝ≥0∞) ^ 6 * p ^ (1 / (61 ^ 3 : ℝ)) < 1)
    (hBelow : ∀ j < J, ∀ l, l + j = H + J → ∀ v : Child (b ^ l),
      μ {ω | recursiveBad (leaf ω) j l v} ≤ p ^ (2 ^ j : ℕ))
    (hCoarse : ∀ T : Finset (Child (b ^ H)),
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ PeriodicNear 30 u v) →
      μ {ω | ∀ u ∈ T, recursiveBad (leaf ω) J H u} ≤ p ^ (2 ^ J * T.card)) :
    μ.real {ω | ¬ Accepted (H + J) (recursivelyGood (H + J) (leaf ω))
      (routeObstacle (recursivelyGood (H + J) (leaf ω))) x y} ≤ rejectionBound b p.toReal := by
  classical
  let Good (ω : Ω) := recursivelyGood (H + J) (leaf ω)
  let O (ω : Ω) := routeObstacle (Good ω)
  let q : ℝ≥0∞ := (b : ℝ≥0∞) ^ 6 * p ^ (1 / (61 ^ 3 : ℝ))
  have hp' : p.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (hp.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hp
  have hq' : q.toReal < 1 := by
    have hq₀ : q < 1 := hq
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (hq₀.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hq₀
  have hBadSet (l d : ℕ) (h : l + d = H + J) (v : Child (b ^ l)) :
      {ω | ¬ Good ω l v} = {ω | recursiveBad (leaf ω) d l v} := by
    have hl : l ≤ H + J := by omega
    have hd : H + J - l = d := by omega
    ext ω
    simp [Good, recursivelyGood, hl, hd]
  have hBelow' (j : ℕ) (hj : j < J) (l : ℕ) (hl : l + j = H + J) (v : Child (b ^ l)) :
      μ.real {ω | ¬ Good ω l v} ≤ p.toReal ^ (2 ^ j : ℕ) := by
    rw [hBadSet l j hl v]
    have hFin : p ^ (2 ^ j : ℕ) ≠ ⊤ := ENNReal.pow_ne_top (hp.trans ENNReal.one_lt_top).ne
    simpa only [Measure.real_def, ENNReal.toReal_pow] using ENNReal.toReal_mono hFin (hBelow j hj l hl v)
  have hCoarse' (T : Finset (Child (b ^ H))) :
      μ {ω | ∀ u ∈ T, recursiveBad (leaf ω) J H u} ≤
        (p ^ (1 / (61 ^ 3 : ℝ))) ^ T.card := by
    refine measure_coarse_bad_le μ (fun ω ↦ recursiveBad (leaf ω) J H) hp.le ?_ T
    intro S hS
    refine (hCoarse S hS).trans ?_
    rw [pow_mul]
    gcongr
    simpa only [pow_one] using pow_le_pow_right_of_le_one' hp.le
      (show 1 ≤ 2 ^ J from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
  have hAbove' (k : ℕ) (_ : k ≤ H) (l : ℕ) (hl : l + k = H) (v : Child (b ^ l)) :
      μ.real {ω | ¬ Good ω l v} ≤ q.toReal ^ (2 ^ k : ℕ) := by
    rw [hBadSet l (k + J) (by omega) v]
    have hEq : {ω | recursiveBad (leaf ω) (k + J) l v} =
        {ω | recursiveBad (recursiveBad (leaf ω) J) k l v} :=
      Set.ext (fun ω ↦ recursiveBad_add (leaf ω) k J l v)
    rw [hEq]
    have hJoint : ∀ S : Finset (Child (b ^ (l + k))),
        μ {ω | ∀ u ∈ S, recursiveBad (leaf ω) J (l + k) u} ≤
          (p ^ (1 / (61 ^ 3 : ℝ))) ^ S.card := by
      subst H
      exact hCoarse'
    have hBound : μ {ω | recursiveBad (recursiveBad (leaf ω) J) k l v} ≤ q ^ (2 ^ k : ℕ) :=
      measure_recursiveBad_le hb μ (fun ω ↦ recursiveBad (leaf ω) J) k l v _ hJoint
    have hFin : q ^ (2 ^ k : ℕ) ≠ ⊤ := ENNReal.pow_ne_top (hq.trans ENNReal.one_lt_top).ne
    simpa only [Measure.real_def, ENNReal.toReal_pow] using ENNReal.toReal_mono hFin hBound
  have hRej := measure_rejected_le μ H J Good O x y (fun ω ↦ routeObstacle_empty (Good ω))
    ENNReal.toReal_nonneg hp' ENNReal.toReal_nonneg hq' hBelow' hAbove'
  simpa [rejectionBound, q, ← ENNReal.toReal_rpow] using hRej

/-- For the measured environment, the selected enclosing boxes make the
actual acceptance event measurable. -/
theorem measurableSet_routeObstacle_accepted {Ω : Type*} [MeasurableSpace Ω] {b : ℕ}
    (leaf : Ω → (l : ℕ) → Child (b ^ l) → Prop)
    (hLeaf : ∀ l (v : Child (b ^ l)), MeasurableSet {ω | leaf ω l v})
    (depth : ℕ) (x y : ℕ → Child b) :
    MeasurableSet {ω | Accepted depth (recursivelyGood depth (leaf ω))
      (routeObstacle (recursivelyGood depth (leaf ω))) x y} :=
  measurableSet_accepted_of_local_obstacle _ (measurableSet_recursivelyGood leaf hLeaf depth) _ depth x y

/-- An accepted environment yields a simple path of good fine sites. -/
theorem exists_fine_path_of_accepted {b depth : ℕ} (hb : 4 ≤ b)
    (leaf : (l : ℕ) → Child (b ^ l) → Prop) (x y : ℕ → Child b)
    (h : Accepted depth (recursivelyGood depth leaf) (routeObstacle (recursivelyGood depth leaf)) x y) :
    ∃ path : (periodicGrid (b ^ depth)).Path (ancestor x depth) (ancestor y depth),
      ∀ u ∈ path.val.support, ¬ leaf depth u := by
  obtain ⟨path, hPath⟩ := h.exists_path hb
    (fun l _ ↦ routeObstacle_safe_child (recursivelyGood_near leaf) l)
  exact ⟨path, fun u hu ↦ (recursivelyGood_at_depth depth leaf u).1 (hPath u hu)⟩

end BoseEinstein.GoodSiteRouting
