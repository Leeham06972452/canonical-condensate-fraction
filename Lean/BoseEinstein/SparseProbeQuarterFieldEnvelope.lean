import BoseEinstein.SparseProbeBoundedQuarterBudget
import BoseEinstein.CanonicalShortProbeSparseSites

/-! Geometric coverage of the exact closed quarter-cell field. -/

namespace BoseEinstein

open Set GoodSiteRouting OAI.PeriodicCutoff
open scoped Classical ENNReal

open private ofReal_indicator_le_sparseTorusEnvelope from BoseEinstein.CanonicalShortProbeSparseSites
open private torusMeshWidth_pos from BoseEinstein.TorusUniformMesh

noncomputable section

/-- A point in a closed quarter-cell is within a quarter mesh width of
its center in the Euclidean torus metric. -/
theorem torusDistance_le_of_mem_coldProbeQuarterCell (L : SideLength)
    {m : ℕ} (hm : 0 < m) (i : Child m) {x : Torus L}
    (hx : x ∈ box L.val (torusMeshWidth L m / 4 / 2) (torusMeshCenter L i)) :
    torusDistance L (torusMeshCenter L i) x ≤ torusMeshWidth L m / 4 := by
  let r := torusMeshWidth L m
  have hr : 0 < r := torusMeshWidth_pos L hm
  have hCoord (j : Fin 3) : dist (torusMeshCenter L i j) (x j) ≤ r / 8 := by
    rw [dist_comm]
    have h := Metric.mem_closedBall.mp (mem_univ_pi.mp hx j)
    change _ ≤ r / 4 / 2 at h
    linarith
  rw [torusDistance]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, (r / 8) ^ 2 := Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ dist_nonneg (hCoord j) 2
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      nlinarith only [sq_nonneg r]

/-- The actual repulsive quarter-cell field has the sparse exponential
majorant with one explicit enlargement of its strength. -/
theorem ofReal_coldProbeQuarterField_le_sparseTorusEnvelope (L : SideLength)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) (ε : ℝ) (hε : 0 ≤ ε)
    (x : Torus L) :
    let radius := torusMeshWidth L m
    let inner := coldProbeHalfRegion L S (torusMeshCenter L) (radius / 4)
    let z (i : S) := torusMeshCenter L i.val
    ENNReal.ofReal ((ε / radius ^ 2) * inner.indicator (fun _ ↦ (1 : ℝ)) x) ≤
      ENNReal.ofReal ((Real.exp (1 / 4) * ε) / radius ^ 2) * sparseTorusEnvelope L radius z x := by
  intro radius inner z
  have hradius : 0 < radius := torusMeshWidth_pos L hm
  have hCover (y : Torus L) (hy : y ∈ inner) : ∃ i : S, torusDistance L (z i) y ≤ (1 / 4 : ℝ) * radius := by
    obtain ⟨i, hi, hyi⟩ := by simpa only [inner, coldProbeHalfRegion, mem_iUnion, exists_prop] using hy
    exact ⟨⟨i, hi⟩, by simpa only [z, radius, div_eq_mul_inv, one_mul, mul_comm] using
      torusDistance_le_of_mem_coldProbeQuarterCell L hm i hyi⟩
  have h := ofReal_indicator_le_sparseTorusEnvelope L z hradius inner (q := ε / radius ^ 2) hCover x
  convert h using 1
  · congr 1
    by_cases hx : x ∈ inner <;> simp [hx]
  · rw [← ENNReal.ofReal_mul (div_nonneg hε (sq_nonneg radius))]
    congr 2
    ring

end
end BoseEinstein
