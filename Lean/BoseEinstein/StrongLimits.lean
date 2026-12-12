import Mathlib

/-!
# Strong limits on a dense set

An eventual operator norm bound extends pointwise convergence on a
dense subspace or set to the entire normed space.
-/

namespace BoseEinstein

open Filter
open scoped Topology

theorem tendsto_apply_of_dense_of_norm_le {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {l : Filter ι} (A : ι → E →L[ℂ] F) (B : E →L[ℂ] F)
    {C : ℝ} (hC : ∀ᶠ i in l, ‖A i‖ ≤ C)
    {S : Set E} (hd : Dense S)
    (hs : ∀ x ∈ S, Tendsto (fun i ↦ A i x) l (𝓝 (B x))) (x : E) :
    Tendsto (fun i ↦ A i x) l (𝓝 (B x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := max C ‖B‖ + 1
  have hM₀ : 0 < M := by have h := le_max_right C ‖B‖; dsimp only [M]; positivity
  have hMC : C ≤ M := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hMB : ‖B‖ ≤ M := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  let δ := ε / (3 * M)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) δ hδ
  have hlim := Metric.tendsto_nhds.mp (hs y hy) (ε / 3) (by positivity)
  filter_upwards [hC, hlim] with i hi hiy
  have hdistA : dist (A i x) (A i y) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      _ ≤ ‖A i‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (hi.trans hMC) (norm_nonneg _)
      _ < M * δ := mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hxy) hM₀
      _ = _ := by dsimp only [δ]; field_simp
  have hdistB : dist (B y) (B x) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      _ ≤ ‖B‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right hMB (norm_nonneg _)
      _ < M * δ := mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm, norm_sub_rev] using hxy) hM₀
      _ = _ := by dsimp only [δ]; field_simp
  calc
    _ ≤ dist (A i x) (A i y) + (dist (A i y) (B y) + dist (B y) (B x)) :=
      (dist_triangle _ (A i y) _).trans (add_le_add_right (dist_triangle _ (B y) _) _)
    _ < ε := by linarith

end BoseEinstein
