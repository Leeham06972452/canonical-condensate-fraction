import BoseEinstein.TorusCloseChain
import BoseEinstein.HardSphereVacancyInsertion
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Close chains at the time mesh

A factorial density bound and the spatial close-chain estimate give a
uniform geometric upper bound at one time. Summing over the polynomial
number of mesh times still gives a vanishing error.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The admissible start and link positions of a close chain. -/
def torusCloseChainRegion (L : SideLength) (z : Torus L) (a R r₀ : ℝ) (n : ℕ) :
    Set (Torus L × (Fin n → Torus L)) :=
  {p | torusDistance L z p.1 ≤ r₀ ∧
    p.2 ∈ closeChainSet (torusChainLink L a R) (torusChainExcess L a) R p.1}

/-- Volume in the torus coordinates of the first particle and the following links. -/
def torusCloseChainVolume (L : SideLength) (z : Torus L) (a R r₀ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ((volume : Measure (Torus L)).prod (Measure.pi (fun _ : Fin n ↦ (volume : Measure (Torus L)))))
    (torusCloseChainRegion L z a R r₀ n)

set_option maxHeartbeats 600000 in
/-- Moving every chain position through distance at most `δ` adds at
most `δ` to the start radius and `2 * n * δ` to the total link budget. -/
theorem mem_torusCloseChainRegion_of_displacement (L : SideLength) (z : Torus L) {a R r₀ δ : ℝ} {n : ℕ}
    {x y : Torus L × (Fin n → Torus L)} (hx : x ∈ torusCloseChainRegion L z a R r₀ n)
    (hStart : torusDistance L x.1 y.1 ≤ δ) (hMove : ∀ i, torusDistance L (x.2 i) (y.2 i) ≤ δ)
    (hAllowed : ∀ i, a ≤ torusDistance L (openChainStep y.1 y.2 i).1 (openChainStep y.1 y.2 i).2) :
    y ∈ torusCloseChainRegion L z a (R + 2 * n * δ) (r₀ + δ) n := by
  have hCons (j : Fin (n + 1)) : torusDistance L
      (Fin.cons (α := fun _ : Fin (n + 1) ↦ Torus L) x.1 x.2 j)
      (Fin.cons (α := fun _ : Fin (n + 1) ↦ Torus L) y.1 y.2 j) ≤ δ := by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa only [Fin.cons_zero] using hStart
    · simpa only [Fin.cons_succ] using hMove i
  have hStep (i : Fin n) : torusChainExcess L a (openChainStep y.1 y.2 i) ≤
      torusChainExcess L a (openChainStep x.1 x.2 i) + 2 * δ := by
    let u := openChainStep x.1 x.2 i
    let v := openChainStep y.1 y.2 i
    have h₁ : torusDistance L v.1 u.1 ≤ δ := by
      rw [torusDistance_comm]
      exact hCons i.castSucc
    have h₂ : torusDistance L u.2 v.2 ≤ δ := hMove i
    have h₃ := torusDistance_triangle L v.1 u.1 v.2
    have h₄ := torusDistance_triangle L u.1 u.2 v.2
    change torusDistance L v.1 v.2 - a ≤ torusDistance L u.1 u.2 - a + 2 * δ
    linarith
  have hCost : (∑ i, torusChainExcess L a (openChainStep y.1 y.2 i)) ≤ R + 2 * n * δ := by
    have hSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hStep i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
    linarith [hx.2.2]
  have hStart' := (torusDistance_triangle L z x.1 y.1).trans (add_le_add hx.1 hStart)
  refine ⟨hStart', fun i ↦ ⟨hAllowed i, ?_⟩, hCost⟩
  have hOne := Finset.single_le_sum
    (fun j (_ : j ∈ Finset.univ) ↦ sub_nonneg.mpr (hAllowed j)) (Finset.mem_univ i)
  change torusChainExcess L a (openChainStep y.1 y.2 i) ≤
    (∑ j, torusChainExcess L a (openChainStep y.1 y.2 j)) at hOne
  change torusDistance L _ _ ≤ _
  exact (sub_le_iff_le_add.mp (hOne.trans hCost)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
/-- If the chain event at each mesh time is bounded by the spatial
chain volume times the factorial density bound, its union has a
geometric estimate times the number of mesh times. -/
theorem exists_uniform_closeChainMesh_measureReal_le {a R r₀ K : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (hr : 0 ≤ r₀) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) (z : Torus L) (n : ℕ)
      {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
      (A : I → Set Ω),
      (∀ i, μ (A i) ≤ (ENNReal.ofReal K) ^ (n + 1) * torusCloseChainVolume L z a R r₀ n) →
      μ.real (⋃ i, A i) ≤ C * ((Fintype.card I : ℝ) * (1 / 2 : ℝ) ^ n) := by
  let η := (2 * K)⁻¹
  have hη : 0 < η := inv_pos.mpr (mul_pos (by norm_num) hK)
  obtain ⟨D, hD, hVol⟩ := exists_uniform_torusCloseChainVolume_bound ha hR hr hη
  let M := ENNReal.ofReal K * D
  let q := ENNReal.ofReal (1 / 2 : ℝ)
  have hM : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have hq : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hηK : ENNReal.ofReal K * ENNReal.ofReal η = q := by
    rw [← ENNReal.ofReal_mul hK.le]
    congr 1
    dsimp only [η]
    field_simp [hK.ne']
  refine ⟨M.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro L z n Ω I _ _ μ _ A hA
  have hPoint (i : I) : μ (A i) ≤ M * q ^ n := by
    calc
      _ ≤ (ENNReal.ofReal K) ^ (n + 1) * torusCloseChainVolume L z a R r₀ n := hA i
      _ ≤ (ENNReal.ofReal K) ^ (n + 1) * (D * (ENNReal.ofReal η) ^ n) :=
        mul_le_mul_of_nonneg_left (hVol L z n) zero_le
      _ = M * q ^ n := by
        rw [← hηK, mul_pow, pow_succ]
        dsimp only [M]
        ac_rfl
  calc
    _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _i : I, M.toReal * (1 / 2 : ℝ) ^ n := by
      apply Finset.sum_le_sum
      intro i _
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hM (ENNReal.pow_ne_top hq)) (hPoint i)
      simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_pow, q,
        ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))] using h
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem tendsto_closeChainMesh_error (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 5
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  have h' := (h.comp (tendsto_add_atTop_nat 1)).const_mul (2 * C)
  have hEq (n : ℕ) : 2 * C * (((n + 1 : ℕ) : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (n + 1)) =
      C * ((n + 1 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ n) := by
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  simpa only [Function.comp_def, hEq, mul_zero] using h'

/-- The time-mesh union goes to zero uniformly in the torus and the
laws with the stated factorial density domination. -/
theorem eventually_uniform_closeChainMesh_small {a R r₀ K ε : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (hr : 0 ≤ r₀) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (L : SideLength) (z : Torus L)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (A : Fin ((n + 1) ^ 5) → Set Ω),
      (∀ i, μ (A i) ≤ (ENNReal.ofReal K) ^ (n + 1) * torusCloseChainVolume L z a R r₀ n) →
      μ.real (⋃ i, A i) < ε := by
  obtain ⟨C, _, hC⟩ := exists_uniform_closeChainMesh_measureReal_le ha hR hr hK
  filter_upwards [(tendsto_order.1 (tendsto_closeChainMesh_error C)).2 ε hε] with n hn
  intro L z Ω _ μ _ A hA
  have h := hC L z n μ A hA
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h
  exact h.trans_lt hn

end
end BoseEinstein
