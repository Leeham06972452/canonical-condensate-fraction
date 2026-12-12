import BoseEinstein.IdealAnnulusEntropy
import BoseEinstein.IdealPartitionBound
import BoseEinstein.Rescaling
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The massive ideal reference weights

The geometric mode laws give the grand-canonical normalization and
the exact probability of a measured finite-particle occupation.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The Boltzmann factor of a mode in the massive reference. -/
def massiveIdealModeWeight (L : SideLength) (β m : ℝ) (k : Mode) : ℝ :=
  Real.exp (-idealModeGap L β m k)

/-- The negative log of the probability of the empty mode configuration. -/
def massiveIdealLogPartition (L : SideLength) (β m : ℝ) : ℝ :=
  -(∑' k, Real.log (1 - massiveIdealModeWeight L β m k))

theorem summable_massiveIdealModeWeight (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ) :
    Summable (massiveIdealModeWeight L β m) := by
  let a := β * rescaledKineticCoefficient
  have ha : 0 < a := mul_pos hβ rescaledKineticCoefficient_pos
  let T : Temperature := ⟨a⁻¹, inv_pos.2 ha⟩
  refine ((summable_oneParticleBoltzmannWeight L T).mul_left (Real.exp (-β * m))).congr
    (fun k ↦ ?_)
  rw [oneParticleBoltzmannWeight, massiveIdealModeWeight, ← Real.exp_add]
  congr 1
  dsimp only [T, a, idealModeGap]
  simp only [div_eq_mul_inv, inv_inv]
  ring

theorem summable_massiveIdealLogPartition (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ) :
    Summable (fun k ↦ Real.log (1 - massiveIdealModeWeight L β m k)) := by
  simpa only [sub_eq_add_neg] using
    Real.summable_log_one_add_of_summable (summable_massiveIdealModeWeight L hβ m).neg

private theorem massiveIdealModeGap_pos (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (k : Mode) : 0 < idealModeGap L β m k :=
  mul_pos hβ (add_pos_of_nonneg_of_pos
    (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)

private theorem massiveIdealModeWeight_lt_one (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (k : Mode) : massiveIdealModeWeight L β m k < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_of_pos (massiveIdealModeGap_pos L hβ hm k))

private theorem tprod_ofReal_eq_ofReal_of_hasProd {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {p : ℝ} (hp : HasProd f p) :
    (∏' i, ENNReal.ofReal (f i)) = ENNReal.ofReal p := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp
  have hprod : HasProd (fun i ↦ ENNReal.ofReal (f i)) (ENNReal.ofReal p) :=
    h.congr' (Filter.Eventually.of_forall (fun s ↦ ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hf i)))
  exact hprod.tprod_eq

/-- The probability of a canonical occupation in the full massive ideal
reference equals its Gibbs weight with the grand-canonical normalization. -/
theorem massiveIdealReference_singleton_occupation (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) {N : ℕ} (n : Occupation N) :
    massiveIdealReference L hβ.le hm.le {n.modeCounts} =
      ENNReal.ofReal (Real.exp (-(massiveIdealLogPartition L β m) -
        ∑ k ∈ n.counts.support, (n.counts k : ℝ) * idealModeGap L β m k)) := by
  classical
  let W := massiveIdealModeWeight L β m
  let p (k : Mode) := idealGeometricSuccess (idealModeGap L β m k)
    (idealModeGap_nonneg L hβ.le hm.le k)
  let f (k : Mode) := W k ^ n.counts k * (1 - W k)
  let E (k : Mode) := (n.counts k : ℝ) * idealModeGap L β m k
  have hW₀ (k : Mode) : 0 < W k := Real.exp_pos _
  have hW₁ (k : Mode) : W k < 1 := massiveIdealModeWeight_lt_one L hβ hm k
  have hp (k : Mode) : p k ≠ 0 := idealGeometricSuccess_ne_zero (massiveIdealModeGap_pos L hβ hm k)
  have hf (k : Mode) : 0 < f k := mul_pos (pow_pos (hW₀ k) _) (sub_pos.2 (hW₁ k))
  have hlog (k : Mode) : Real.log (f k) = Real.log (1 - W k) - E k := by
    change Real.log (W k ^ n.counts k * (1 - W k)) = _
    rw [Real.log_mul (pow_ne_zero _ (hW₀ k).ne') (sub_pos.2 (hW₁ k)).ne', Real.log_pow]
    dsimp only [E, W, massiveIdealModeWeight]
    rw [Real.log_exp]
    ring
  have hs₁ : Summable (fun k ↦ Real.log (1 - W k)) := summable_massiveIdealLogPartition L hβ m
  have hEs (k : Mode) (hk : k ∉ n.counts.support) : E k = 0 := by
    simp only [E, Finsupp.notMem_support_iff.1 hk, Nat.cast_zero, zero_mul]
  have hs₂ : Summable E := summable_of_ne_finset_zero hEs
  have hE : (∑' k : Mode, E k) = ∑ k ∈ n.counts.support, E k := tsum_eq_sum hEs
  have hs : HasSum (fun k ↦ Real.log (f k))
      (-(massiveIdealLogPartition L β m) - ∑ k ∈ n.counts.support, E k) := by
    rw [massiveIdealLogPartition, neg_neg, ← hE]
    simp_rw [hlog]
    exact hs₁.hasSum.sub hs₂.hasSum
  calc
    _ = ∏' k, ENNReal.ofReal (f k) := by
      rw [massiveIdealReference, Measure.infinitePi_singleton]
      apply tprod_congr
      intro k
      rw [geometricMeasure_singleton (hp k)]
      simp only [Occupation.modeCounts, p, idealGeometricSuccess, sub_sub_cancel, f, W, massiveIdealModeWeight]
    _ = _ := tprod_ofReal_eq_ofReal_of_hasProd (fun k ↦ (hf k).le) (Real.hasProd_of_hasSum_log hf hs)

/-- The scaled reference point weight in the physical kinetic normalization. -/
theorem rescaledMassiveIdealReference_real_singleton (b : Box) (T : Temperature) {ρ m : ℝ}
    (hρ : 0 < ρ) (hm : 0 < m) (n : Occupation b.particles) :
    let B := scaledBox hρ b
    let β := scaledInverseTemperature ρ T
    (massiveIdealReference B.side (scaledInverseTemperature_pos hρ T).le hm.le).real {n.modeCounts} =
      Real.exp (-(occupationKineticEnergy b.side n / T.val +
        (β * m * (b.particles : ℝ) + massiveIdealLogPartition B.side β m))) := by
  let B := scaledBox hρ b
  let β := scaledInverseTemperature ρ T
  have hβ : 0 < β := scaledInverseTemperature_pos hρ T
  have hℓ := densityLength_pos hρ
  change (massiveIdealReference B.side hβ.le hm.le).real {n.modeCounts} = _
  rw [measureReal_def, massiveIdealReference_singleton_occupation B.side hβ hm,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hgap (k : Mode) : idealModeGap B.side β m k =
      momentumNorm b.side k ^ 2 / T.val + β * m := by
    rw [idealModeGap, show B.side = (scaledBox hρ b).side from rfl, momentumNorm_scaledBox hρ,
      mul_add]
    have hc : β * (rescaledKineticCoefficient *
        (densityLength ρ * momentumNorm b.side k) ^ 2) = momentumNorm b.side k ^ 2 / T.val := by
      dsimp only [β]
      unfold scaledInverseTemperature rescaledKineticCoefficient
      field_simp [Real.pi_ne_zero, hℓ.ne', T.property.ne']
    rw [hc]
  have hcounts : (∑ k ∈ n.counts.support, (n.counts k : ℝ)) = (b.particles : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg (fun t : ℕ ↦ (t : ℝ)) n.total
  have hprod (k : Mode) : (n.counts k : ℝ) * idealModeGap B.side β m k =
      T.val⁻¹ * ((n.counts k : ℝ) * momentumNorm b.side k ^ 2) + (β * m) * (n.counts k : ℝ) := by
    rw [hgap]
    ring
  congr 1
  simp_rw [hprod, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcounts, ← occupationKineticEnergy_eq_sum]
  ring

end
end BoseEinstein
