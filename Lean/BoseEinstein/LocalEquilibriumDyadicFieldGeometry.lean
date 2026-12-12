import BoseEinstein.LocalEquilibriumContinuousFieldExtension
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Dyadic mesh chaining for a continuous thermal-field realization -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Finset Topology

noncomputable section

def dyadicFieldMesh (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem dyadicFieldMesh_pos (n : ℕ) : 0 < dyadicFieldMesh n := by
  unfold dyadicFieldMesh
  positivity

theorem dyadicFieldMesh_succ (n : ℕ) :
    dyadicFieldMesh (n + 1) = dyadicFieldMesh n / 2 := by
  rw [dyadicFieldMesh, pow_succ, mul_one_div, dyadicFieldMesh]

def dyadicFieldPosition (n : ℕ) (k : Fin 3 → ℤ) : Position :=
  WithLp.toLp 2 fun j ↦ (k j : ℝ) * dyadicFieldMesh n

/-- The union of the cubic dyadic lattices. -/
def dyadicFieldLocations : Set Position :=
  range fun a : ℕ × (Fin 3 → ℤ) ↦ dyadicFieldPosition a.1 a.2

theorem countable_dyadicFieldLocations : dyadicFieldLocations.Countable :=
  countable_range _

def dyadicFieldIndex (n : ℕ) (x : Position) (j : Fin 3) : ℤ :=
  ⌊x j / dyadicFieldMesh n⌋

def dyadicFieldSample (n : ℕ) (k : Fin 3 → ℤ) : dyadicFieldLocations :=
  ⟨dyadicFieldPosition n k, ⟨(n, k), rfl⟩⟩

def dyadicFieldApproximation (n : ℕ) (x : Position) : dyadicFieldLocations :=
  dyadicFieldSample n (dyadicFieldIndex n x)

private theorem dyadicFieldPosition_nested (n : ℕ) (k : Fin 3 → ℤ) :
    dyadicFieldPosition (n + 1) (fun j ↦ 2 * k j) = dyadicFieldPosition n k := by
  apply PiLp.ext
  intro j
  change ((2 * k j : ℤ) : ℝ) * dyadicFieldMesh (n + 1) = (k j : ℝ) * dyadicFieldMesh n
  rw [dyadicFieldMesh_succ]
  push_cast
  ring

theorem dist_dyadicFieldApproximation_le (n : ℕ) (x : Position) :
    dist (dyadicFieldApproximation n x : Position) x ≤ 3 * dyadicFieldMesh n := by
  let m := dyadicFieldMesh n
  have hm : 0 < m := dyadicFieldMesh_pos n
  have hCoord (j : Fin 3) : dist ((dyadicFieldApproximation n x : Position) j) (x j) ≤ m := by
    let a := x j / m
    have hl : (⌊a⌋ : ℝ) * m ≤ x j := (le_div_iff₀ hm).mp (Int.floor_le a)
    have hu : x j < ((⌊a⌋ : ℝ) + 1) * m := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one a)
    change |(⌊a⌋ : ℝ) * m - x j| ≤ m
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  have hSq : dist (dyadicFieldApproximation n x : Position) x ^ 2 ≤ 3 * m ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 3, m ^ 2 := Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ dist_nonneg (hCoord j) 2
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith [dist_nonneg (x := (dyadicFieldApproximation n x : Position)) (y := x)]

theorem tendsto_dyadicFieldApproximation (x : Position) :
    Tendsto (fun n ↦ (dyadicFieldApproximation n x : Position)) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_dyadicFieldApproximation_le n x)
    (by simpa only [dyadicFieldMesh, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 3)

theorem dense_dyadicFieldLocations : Dense dyadicFieldLocations :=
  fun x ↦ mem_closure_of_tendsto (tendsto_dyadicFieldApproximation x)
    (.of_forall fun n ↦ (dyadicFieldApproximation n x).property)

private theorem dyadicFieldApproximation_eq_of_grid (n m : ℕ) (hm : m ≤ n) (k : Fin 3 → ℤ) :
    (dyadicFieldApproximation n (dyadicFieldPosition m k) : Position) = dyadicFieldPosition m k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hScale : dyadicFieldMesh m = ((2 : ℝ) ^ a) * dyadicFieldMesh (m + a) := by
    simp only [dyadicFieldMesh, pow_add, ← mul_assoc]
    rw [mul_right_comm, ← mul_pow]
    norm_num
  apply PiLp.ext
  intro j
  let z : ℤ := k j * (2 : ℤ) ^ a
  have hz : (z : ℝ) * dyadicFieldMesh (m + a) = (k j : ℝ) * dyadicFieldMesh m := by
    dsimp [z]
    rw [hScale]
    push_cast
    ring
  have hDiv : (k j : ℝ) * dyadicFieldMesh m / dyadicFieldMesh (m + a) = (z : ℝ) :=
    (div_eq_iff (dyadicFieldMesh_pos _).ne').mpr hz.symm
  change (⌊(k j : ℝ) * dyadicFieldMesh m / dyadicFieldMesh (m + a)⌋ : ℝ) *
    dyadicFieldMesh (m + a) = (k j : ℝ) * dyadicFieldMesh m
  rw [hDiv, Int.floor_intCast, hz]

private theorem dyadicFieldApproximation_eventually_eq (x : dyadicFieldLocations) :
    ∀ᶠ n in atTop, dyadicFieldApproximation n x = x := by
  obtain ⟨⟨m, k⟩, hx⟩ := x.property
  filter_upwards [eventually_ge_atTop m] with n hn
  apply Subtype.ext
  rw [← hx]
  exact dyadicFieldApproximation_eq_of_grid n m hn k

private theorem dyadicFieldMesh_le_one (n : ℕ) : dyadicFieldMesh n ≤ 1 := by
  unfold dyadicFieldMesh
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- A geometric increment bound on short edges of the dyadic lattice
implies uniform continuity of the field on the bounded dense samples. -/
theorem dyadicFieldUniformContinuousOn_of_meshBound {F : Type*} [MetricSpace F]
    (f : dyadicFieldLocations → F) (R : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hMesh : ∀ᶠ n in atTop, ∀ k l : Fin 3 → ℤ,
      ‖dyadicFieldPosition n k‖ ≤ R + 3 →
      dist (dyadicFieldPosition n k) (dyadicFieldPosition n l) ≤ 12 * dyadicFieldMesh n →
      dist (f (dyadicFieldSample n k)) (f (dyadicFieldSample n l)) ≤ r ^ n) :
    UniformContinuousOn f {x : dyadicFieldLocations | ‖(x : Position)‖ ≤ R} := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hMesh
  have hNorm (n : ℕ) (x : dyadicFieldLocations) (hx : ‖(x : Position)‖ ≤ R) :
      ‖(dyadicFieldApproximation n x : Position)‖ ≤ R + 3 := by
    have hTri := dist_triangle (dyadicFieldApproximation n x : Position) x 0
    rw [dist_zero_right, dist_zero_right] at hTri
    linarith [dist_dyadicFieldApproximation_le n x, dyadicFieldMesh_le_one n]
  have hNext (n : ℕ) (hn : N ≤ n) (x : dyadicFieldLocations) (hx : ‖(x : Position)‖ ≤ R) :
      dist (f (dyadicFieldApproximation n x)) (f (dyadicFieldApproximation (n + 1) x)) ≤ r ^ n := by
    have hNested :
        dyadicFieldSample (n + 1) (fun j ↦ 2 * dyadicFieldIndex n x j) = dyadicFieldApproximation n x :=
      Subtype.ext (dyadicFieldPosition_nested n (dyadicFieldIndex n x))
    have hShort : dist (dyadicFieldApproximation n x : Position) (dyadicFieldApproximation (n + 1) x : Position) ≤
        12 * dyadicFieldMesh (n + 1) := by
      have h := dist_triangle_right (dyadicFieldApproximation n x : Position)
        (dyadicFieldApproximation (n + 1) x : Position) (x : Position)
      linarith [dist_dyadicFieldApproximation_le n x, dist_dyadicFieldApproximation_le (n + 1) x,
        dyadicFieldMesh_succ n, dyadicFieldMesh_pos n]
    have h := hN (n + 1) (by omega) (fun j ↦ 2 * dyadicFieldIndex n x j) (dyadicFieldIndex (n + 1) x)
    change ‖(dyadicFieldSample (n + 1) (fun j ↦ 2 * dyadicFieldIndex n x j) : Position)‖ ≤ R + 3 →
      dist (dyadicFieldSample (n + 1) (fun j ↦ 2 * dyadicFieldIndex n x j) : Position)
        (dyadicFieldApproximation (n + 1) x : Position) ≤ 12 * dyadicFieldMesh (n + 1) →
      _ at h
    rw [hNested] at h
    exact (h (hNorm n x hx) hShort).trans
      (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr.le _) hr₁.le)
  have hTail (n : ℕ) (hn : N ≤ n) (x : dyadicFieldLocations) (hx : ‖(x : Position)‖ ≤ R) :
      dist (f (dyadicFieldApproximation n x)) (f x) ≤ r ^ n * (1 - r)⁻¹ := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (dyadicFieldApproximation_eventually_eq x)
    let m := max n M - n
    have hm : n + m = max n M := by dsimp [m]; omega
    have hEnd : dyadicFieldApproximation (n + m) x = x := hM _ (by rw [hm]; exact le_max_right _ _)
    have hChain := dist_le_range_sum_of_dist_le
      (f := fun i ↦ f (dyadicFieldApproximation (n + i) x)) (d := fun i ↦ r ^ (n + i)) m
      (fun {k} _ ↦ by rw [← Nat.add_assoc]; exact hNext (n + k) (by omega) x hx)
    simp only [Nat.add_zero, hEnd] at hChain
    refine hChain.trans ?_
    simp_rw [pow_add, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Summable.sum_le_tsum (s := Finset.range m) (fun _ _ ↦ pow_nonneg hr.le _)
        (summable_geometric_of_lt_one hr.le hr₁)).trans_eq (tsum_geometric_of_lt_one hr.le hr₁))
      (pow_nonneg hr.le _)
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_
  let C := 2 * (1 - r)⁻¹ + 1
  have hLim : Tendsto (fun n : ℕ ↦ r ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).mul_const C
  obtain ⟨n, hn, hnε⟩ := ((eventually_ge_atTop N).and (hLim.eventually_lt_const hε)).exists
  refine ⟨dyadicFieldMesh n, dyadicFieldMesh_pos n, fun x hx y hy hxy ↦ ?_⟩
  have hApprox : dist (dyadicFieldApproximation n x : Position) (dyadicFieldApproximation n y : Position)
      ≤ 12 * dyadicFieldMesh n := by
    have hA := dist_triangle (dyadicFieldApproximation n x : Position) x
      (dyadicFieldApproximation n y : Position)
    have hB := dist_triangle (x : Position) y (dyadicFieldApproximation n y : Position)
    rw [dist_comm (y : Position) (dyadicFieldApproximation n y : Position)] at hB
    change dist (x : Position) y < dyadicFieldMesh n at hxy
    linarith [dist_dyadicFieldApproximation_le n x, dist_dyadicFieldApproximation_le n y, dyadicFieldMesh_pos n]
  have hMiddle := hN n hn (dyadicFieldIndex n x) (dyadicFieldIndex n y) (hNorm n x hx) hApprox
  have hA := dist_triangle (f x) (f (dyadicFieldApproximation n x)) (f y)
  have hB := dist_triangle (f (dyadicFieldApproximation n x)) (f (dyadicFieldApproximation n y)) (f y)
  rw [dist_comm (f x) (f (dyadicFieldApproximation n x))] at hA
  have hε' : r ^ n * (2 * (1 - r)⁻¹ + 1) < ε := hnε
  change dist (f (dyadicFieldApproximation n x)) (f (dyadicFieldApproximation n y)) ≤ r ^ n at hMiddle
  linarith [hTail n hn x hx, hTail n hn y hy]

private def dyadicFieldIndexBox (R : ℕ) : Finset (Fin 3 → ℤ) :=
  Finset.Icc (fun _ ↦ -(R : ℤ)) (fun _ ↦ (R : ℤ))

/-- A finite list of short directed lattice edges, encoded by a starting
index and a bounded integer offset. -/
def dyadicFieldEdgeIndices (R n : ℕ) : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  dyadicFieldIndexBox (R * 2 ^ n) ×ˢ dyadicFieldIndexBox 12

def dyadicFieldEdgeStart (n : ℕ) (edge : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : dyadicFieldLocations :=
  dyadicFieldSample n edge.1

def dyadicFieldEdgeEnd (n : ℕ) (edge : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : dyadicFieldLocations :=
  dyadicFieldSample n (edge.1 + edge.2)

private theorem mem_dyadicFieldIndexBox {R : ℕ} {k : Fin 3 → ℤ} :
    k ∈ dyadicFieldIndexBox R ↔ ∀ j, |k j| ≤ (R : ℤ) := by
  rw [dyadicFieldIndexBox, Finset.mem_Icc]
  exact ⟨fun h j ↦ abs_le.mpr ⟨h.1 j, h.2 j⟩, fun h ↦
    ⟨fun j ↦ (abs_le.mp (h j)).1, fun j ↦ (abs_le.mp (h j)).2⟩⟩

private theorem two_pow_mul_dyadicFieldMesh (n : ℕ) :
    (2 : ℝ) ^ n * dyadicFieldMesh n = 1 := by
  rw [dyadicFieldMesh, ← mul_pow]
  norm_num

/-- Every short pair used by dyadic chaining occurs in the finite edge
list for the starting radius. -/
theorem mem_dyadicFieldEdgeIndices_of_close {R n : ℕ} (k l : Fin 3 → ℤ)
    (hR : ‖dyadicFieldPosition n k‖ ≤ (R : ℝ))
    (hClose : dist (dyadicFieldPosition n k) (dyadicFieldPosition n l) ≤ 12 * dyadicFieldMesh n) :
    (k, l - k) ∈ dyadicFieldEdgeIndices R n := by
  rw [dyadicFieldEdgeIndices, Finset.mem_product]
  constructor
  · rw [mem_dyadicFieldIndexBox]
    intro j
    have h := (PiLp.norm_apply_le (dyadicFieldPosition n k) j).trans hR
    change ‖(k j : ℝ) * dyadicFieldMesh n‖ ≤ (R : ℝ) at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dyadicFieldMesh_pos n)] at h
    have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    rw [mul_left_comm, two_pow_mul_dyadicFieldMesh, mul_one, mul_comm ((2 : ℝ) ^ n)] at h'
    exact_mod_cast h'
  · rw [mem_dyadicFieldIndexBox]
    intro j
    have h := (PiLp.dist_apply_le (dyadicFieldPosition n k) (dyadicFieldPosition n l) j).trans hClose
    change dist ((k j : ℝ) * dyadicFieldMesh n) ((l j : ℝ) * dyadicFieldMesh n) ≤ _ at h
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (dyadicFieldMesh_pos n)] at h
    have h' : |(k j : ℝ) - (l j : ℝ)| ≤ 12 :=
      le_of_mul_le_mul_right h (dyadicFieldMesh_pos n)
    change |l j - k j| ≤ (12 : ℤ)
    rw [abs_sub_comm]
    exact_mod_cast h'

/-- Every listed edge has length at most a constant times the dyadic mesh. -/
theorem dist_dyadicFieldEdge_le {R n : ℕ} {edge : (Fin 3 → ℤ) × (Fin 3 → ℤ)}
    (hEdge : edge ∈ dyadicFieldEdgeIndices R n) :
    dist (dyadicFieldEdgeStart n edge : Position) (dyadicFieldEdgeEnd n edge : Position) ≤
      36 * dyadicFieldMesh n := by
  have hOffset := mem_dyadicFieldIndexBox.mp (Finset.mem_product.mp hEdge).2
  have hC (j : Fin 3) : dist ((dyadicFieldEdgeStart n edge : Position) j)
      ((dyadicFieldEdgeEnd n edge : Position) j) ≤ 12 * dyadicFieldMesh n := by
    change dist ((edge.1 j : ℝ) * dyadicFieldMesh n)
      ((((edge.1 + edge.2) j : ℤ) : ℝ) * dyadicFieldMesh n) ≤ _
    rw [Real.dist_eq, ← sub_mul, Pi.add_apply, Int.cast_add, sub_add_cancel_left, abs_mul,
      abs_neg, abs_of_pos (dyadicFieldMesh_pos n)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hOffset j) (dyadicFieldMesh_pos n).le
  have hSq : dist (dyadicFieldEdgeStart n edge : Position) (dyadicFieldEdgeEnd n edge : Position) ^ 2 ≤
      3 * (12 * dyadicFieldMesh n) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 3, (12 * dyadicFieldMesh n) ^ 2 := Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ dist_nonneg (hC j) 2
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith [dist_nonneg (x := (dyadicFieldEdgeStart n edge : Position))
    (y := (dyadicFieldEdgeEnd n edge : Position)), dyadicFieldMesh_pos n]

private theorem card_dyadicFieldIndexBox (R : ℕ) :
    (dyadicFieldIndexBox R).card = (2 * R + 1) ^ 3 := by
  have h : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  rw [dyadicFieldIndexBox, Pi.card_Icc]
  simp [h]

/-- Only a fixed number of offsets per grid point is needed, so the edge
count scales like the number of mesh points in three dimensions. -/
theorem card_dyadicFieldEdgeIndices_le (R n : ℕ) :
    (dyadicFieldEdgeIndices R n).card ≤ ((2 * R + 1) ^ 3 * 25 ^ 3) * 8 ^ n := by
  rw [dyadicFieldEdgeIndices, Finset.card_product, card_dyadicFieldIndexBox, card_dyadicFieldIndexBox]
  have h : 2 * (R * 2 ^ n) + 1 ≤ (2 * R + 1) * 2 ^ n := by
    rw [add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.one_le_pow n 2 (by decide)) _
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3)).trans_eq ?_
  rw [mul_pow, mul_right_comm, pow_right_comm]
  norm_num

end
end BoseEinstein
