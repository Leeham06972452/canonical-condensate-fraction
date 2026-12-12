import BoseEinstein.WarmTransportCanonicalSiteProbability
import BoseEinstein.WarmTransportRoundedCandidateMean

/-! The canonical phase anchor cap tends to hold on every rounded warm mesh. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

/-- The actual midpoint anchor-count exception is uniformly small on
every rounded warm site. The estimate only uses the density and volume. -/
theorem eventually_roundedWarmPhaseAnchorCap
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {base : ℕ} (hbase : 1 < base) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ b in thermodynamic (ρ i),
      let B := scaledBox (hρ i) b
      let W := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      ∀ (L : ℝ) (mesh : RoundedCondensateMesh (base : ℝ) L nominal B.side.val)
        (site : Fin 3 → Fin mesh.siteCount),
        let r := torusMeshWidth B.side mesh.siteCount
        (canonicalLoopMeasure B W τ).real {p | WarmTransportHalfAnchorFail B τ r ⌊r ^ 10⌋₊
          (torusMeshCenter B.side site) p} ≤ ε := by
  let C := 8 * Real.pi * (200 : ℝ) ^ 3
  have hC : 0 < C := by dsimp only [C]; positivity
  have hZ := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  have hBase : 0 < base := zero_lt_one.trans hbase
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C / ε)] with nominal hNom hNom'
  filter_upwards [hZ] with i hZ
  have hDens := (tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hZ, hDens.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with box hZ hD
  intro B W τ L mesh site r
  have hr : nominal ≤ r := by
    change nominal ≤ torusMeshWidth B.side mesh.siteCount
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.1
  have hr₁ := hNom.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hFloor : r ^ 10 ≤ (⌊r ^ 10⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hBound := canonicalLoopMeasure_real_warmTransportHalfAnchorFail_le B W τ hZ hr₀.le
    ⌊r ^ 10⌋₊ (torusMeshCenter B.side site)
  refine hBound.trans ?_
  calc
    _ ≤ 2 * (4 * Real.pi * (200 * r) ^ 3) / ((⌊r ^ 10⌋₊ : ℝ) + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hD.le (by positivity)
    _ ≤ 2 * (4 * Real.pi * (200 * r) ^ 3) / r ^ 10 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hr₀ _) hFloor
    _ = C / r ^ 7 := by dsimp only [C]; field_simp [hr₀.ne']; ring
    _ ≤ C / r := by
      refine div_le_div_of_nonneg_left hC.le hr₀ ?_
      have hPow : 1 ≤ r ^ 6 := one_le_pow₀ hr₁
      rw [show (7 : ℕ) = 6 + 1 by decide, pow_succ]
      exact le_mul_of_one_le_left hr₀.le hPow
    _ ≤ ε := by
      apply (div_le_iff₀ hr₀).mpr
      exact ((div_le_iff₀ hε).mp (hNom'.trans hr)).trans_eq (mul_comm _ _)

end
end BoseEinstein
