import BoseEinstein.CuttingBulkSource
import BoseEinstein.CuttingSlabMixture

/-!
# Convex thermodynamic canonical free energy
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 2400000 in
/-- Any finite density mixture supplies an upper bound for all sufficiently
large canonical boxes at its mean density. -/
theorem eventually_canonicalSpecificFreeEnergy_le_bulkMixture
    {k : ℕ} (v : Interaction) (T : Temperature) {r D d ε : ℝ}
    (hr : confinementRange v < r) (hPacking : 54 * r ^ 3 * D ≤ 1)
    (hd : d ∈ Ioo 0 D) (hε : 0 < ε)
    (density θ : Fin k → ℝ) (hDensity : ∀ j, density j ∈ Ioo 0 D)
    (hθ : ∀ j, 0 ≤ θ j) (hθ₁ : ∑ j, θ j = 1) (hAvg : ∑ j, θ j * density j = d) :
    ∀ᶠ b in thermodynamic d, canonicalSpecificFreeEnergy b v T ≤
      (∑ j, θ j * canonicalBulkFreeEnergy v T (density j)) + ε := by
  classical
  let R : SideLength := ⟨r, (confinementRange_pos v).trans hr⟩
  have hPack : 2 * D * (R.val + r) ^ 3 < 1 := by
    change 2 * D * (r + r) ^ 3 < 1
    rw [show 2 * D * (r + r) ^ 3 = (8 / 27) * (54 * r ^ 3 * D) by ring]
    linarith
  let A := ∑ j, θ j * canonicalBulkFreeEnergy v T (density j)
  let U := 2 * D * max 0 (cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T)
  have hU : 0 ≤ U := mul_nonneg (mul_nonneg (by norm_num) (hd.1.trans hd.2).le) (le_max_left _ _)
  let K := |A| + U + 1
  have hK : 0 < K := by dsimp only [K]; linarith [abs_nonneg A]
  let ξ := min (1 / 2) (ε / (4 * K))
  have hξ : 0 < ξ := lt_min (by norm_num) (by positivity)
  have hξ₁ : ξ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hξCost : ξ * K ≤ ε / 4 := by
    calc
      _ ≤ (ε / (4 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = _ := by field_simp [hK.ne']
  let η := min (ε / 4) (ξ * d / 8)
  have hη : 0 < η := lt_min (by positivity) (by have := hd.1; positivity)
  have hSource (j : Fin k) := exists_cuttingDirichlet_source_of_bulk_liminf v T hr hPacking
    (hDensity j) R.property.le hη
  choose box q hq hq₁ hqZ hqN hqCost using hSource
  let I (j : Fin k) := {n : Fin ((box j).particles + 1) // 0 < q j n}
  let _ (j : Fin k) : Fintype (I j) := by dsimp only [I]; infer_instance
  let L (j : Fin k) := (box j).side
  let width (j : Fin k) := Real.sqrt (L j).val
  let particles (j : Fin k) (i : I j) : ℕ := i.val.val
  let p (j : Fin k) (i : I j) := q j i.val
  have hSum (j : Fin k) (f : Fin ((box j).particles + 1) → ℝ) :
      (∑ i : I j, p j i * f i.val) = ∑ n, q j n * f n := by
    let support := Finset.univ.filter (fun n ↦ 0 < q j n)
    have hS (n) : n ∈ support ↔ 0 < q j n := by simp [support]
    exact (Finset.sum_subtype support hS (fun n ↦ q j n * f n)).symm.trans
      (Finset.sum_subset (Finset.filter_subset _ _) (fun n _ hn ↦ by
        rw [le_antisymm (not_lt.1 (fun h ↦ hn ((hS n).2 h))) (hq j n), zero_mul]))
  have hp (j : Fin k) (i : I j) : 0 ≤ p j i := i.property.le
  have hp₁ (j : Fin k) : ∑ i, p j i = 1 := by
    have h' : (∑ i, p j i) = ∑ n, q j n := by simpa only [mul_one] using hSum j (fun _ ↦ 1)
    exact h'.trans (hq₁ j)
  have hZ (j : Fin k) (i : I j) :
      0 < cuttingDirichletPartitionFunction ⟨particles j i, L j⟩ v (width j) T :=
    hqZ j i.val i.property
  have hMix (f : ∀ j, Fin ((box j).particles + 1) → ℝ) :
      (∑ j, θ j / ((L j).val + r) ^ 3 * ∑ i : I j, p j i * f j i.val) =
      ∑ j, θ j * ((∑ n, q j n * f j n) / ((L j).val + r) ^ 3) := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [hSum]
    ring
  have hNumber : |(∑ j, θ j / ((L j).val + r) ^ 3 * ∑ i, p j i * (particles j i : ℝ)) - d| ≤ ξ * d / 8 := by
    change |(∑ j, θ j / ((L j).val + r) ^ 3 * ∑ i : I j, p j i * (i.val.val : ℝ)) - d| ≤ ξ * d / 8
    rw [hMix (fun _ n ↦ (n.val : ℝ))]
    conv_lhs => rw [← hAvg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, θ j * η := by
        refine Finset.sum_le_sum (fun j _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hθ j)]
        exact mul_le_mul_of_nonneg_left (hqN j) (hθ j)
      _ = η := by rw [← Finset.sum_mul, hθ₁, one_mul]
      _ ≤ _ := min_le_right _ _
  let cost (j : Fin k) (n : Fin ((box j).particles + 1)) :=
    cuttingDirichletFreeEnergy ⟨n.val, L j⟩ v (width j) T
  have hCost : (∑ j, θ j / ((L j).val + r) ^ 3 * ∑ i : I j, p j i * cost j i.val) ≤ A + η := by
    rw [hMix]
    calc
      _ ≤ ∑ j, θ j * (canonicalBulkFreeEnergy v T (density j) + η) :=
        Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hqCost j) (hθ j))
      _ = _ := by
        dsimp only [A]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ₁, one_mul]
  have h := eventually_canonicalFreeEnergy_le_slabMixture v T L width θ R hr hd.1 hd.2.le hξ hξ₁ hη hPack
    (fun j ↦ Real.sqrt_pos.2 (L j).property) hθ hθ₁ particles p hp hp₁ hZ hNumber
  filter_upwards [h] with b hb
  change canonicalSpecificFreeEnergy b v T ≤ A + ε
  have hUpper := hb.2
  change canonicalSpecificFreeEnergy b v T ≤
    (1 - ξ) * (∑ j, θ j / ((L j).val + r) ^ 3 * ∑ i : I j, p j i * cost j i.val) +
      η + 2 * D * ξ * max 0 (cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T) at hUpper
  have hSmall : ξ * (-A + U) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (show -A + U ≤ K by dsimp only [K]; linarith [neg_le_abs A]) hξ.le).trans hξCost
  have hηE : η ≤ ε / 4 := min_le_left _ _
  refine hUpper.trans ?_
  calc
    _ ≤ (1 - ξ) * (A + η) + η + ξ * U := by
      have hE := mul_le_mul_of_nonneg_left hCost (sub_nonneg.2 hξ₁.le)
      dsimp only [U]
      linarith only [hE, show 2 * D * ξ * max 0 (cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T) =
        ξ * (2 * D * max 0 (cuttingDirichletFreeEnergy ⟨1, R⟩ v (R.val / 2) T)) by ring]
    _ = A + ξ * (-A + U) + 2 * η - ξ * η := by ring
    _ ≤ A + ε / 4 + 2 * (ε / 4) :=
      (sub_le_self _ (mul_nonneg hξ.le hη.le)).trans
        (add_le_add (add_le_add le_rfl hSmall) (mul_le_mul_of_nonneg_left hηE (by norm_num)))
    _ ≤ _ := by linarith

/-- The specific free energy has a common limit along all canonical
thermodynamic boxes at an interior dilute density. -/
theorem tendsto_canonicalSpecificFreeEnergy (v : Interaction) (T : Temperature)
    {r D d : ℝ} (hr : confinementRange v < r) (hPacking : 54 * r ^ 3 * D ≤ 1)
    (hd : d ∈ Ioo 0 D) :
    Tendsto (fun b ↦ canonicalSpecificFreeEnergy b v T) (thermodynamic d)
      (𝓝 (canonicalBulkFreeEnergy v T d)) := by
  obtain ⟨C, _, hBound⟩ := exists_eventually_canonicalSpecificFreeEnergy_bounds v T hr hPacking hd
  have hBound' : IsBoundedUnder (· ≥ ·) (thermodynamic d) (fun b ↦ canonicalSpecificFreeEnergy b v T) :=
    isBoundedUnder_of_eventually_ge (a := -C) (hBound.mono (fun _ hb ↦ (abs_le.1 hb.2).1))
  apply tendsto_order.2
  refine ⟨fun a ha ↦ eventually_lt_of_lt_liminf ha hBound', ?_⟩
  intro a ha
  let ε := (a - canonicalBulkFreeEnergy v T d) / 2
  have hε : 0 < ε := div_pos (sub_pos.2 ha) (by norm_num)
  have h := eventually_canonicalSpecificFreeEnergy_le_bulkMixture (k := 1) v T hr hPacking hd hε
    (fun _ ↦ d) (fun _ ↦ 1) (fun _ ↦ hd) (fun _ ↦ zero_le_one)
    (by simp) (by simp)
  filter_upwards [h] with b hb
  have h' : canonicalSpecificFreeEnergy b v T ≤ canonicalBulkFreeEnergy v T d + ε := by simpa using hb
  dsimp only [ε] at h'
  linarith

/-- The common bulk free energy is convex throughout the dilute interval. -/
theorem convexOn_canonicalBulkFreeEnergy (v : Interaction) (T : Temperature)
    {r D : ℝ} (hr : confinementRange v < r) (hPacking : 54 * r ^ 3 * D ≤ 1) :
    ConvexOn ℝ (Ioo 0 D) (canonicalBulkFreeEnergy v T) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  let d := a * x + b * y
  have hd : d ∈ Ioo 0 D := (convex_Ioo (0 : ℝ) D) hx hy ha hb hab
  let _ := thermodynamic_neBot hd.1.le
  change canonicalBulkFreeEnergy v T d ≤ a * canonicalBulkFreeEnergy v T x + b * canonicalBulkFreeEnergy v T y
  apply le_of_forall_pos_le_add
  intro ε hε
  let density : Fin 2 → ℝ := ![x, y]
  let θ : Fin 2 → ℝ := ![a, b]
  have hDensity (j : Fin 2) : density j ∈ Ioo 0 D := by fin_cases j <;> assumption
  have hθ (j : Fin 2) : 0 ≤ θ j := by fin_cases j <;> assumption
  have hθ₁ : ∑ j, θ j = 1 := by simpa [θ, Fin.sum_univ_two] using hab
  have hAvg : ∑ j, θ j * density j = d := by simp [θ, density, d, Fin.sum_univ_two]
  have h := eventually_canonicalSpecificFreeEnergy_le_bulkMixture v T hr hPacking hd hε density θ hDensity hθ hθ₁ hAvg
  have hlim := tendsto_canonicalSpecificFreeEnergy v T hr hPacking hd
  have hMean := le_of_tendsto hlim h
  simpa [θ, density, Fin.sum_univ_two] using hMean

end
end BoseEinstein
