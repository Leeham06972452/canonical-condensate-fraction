import BoseEinstein.ExchangeFillingManyChartIdealWeightedEnergy
import BoseEinstein.ExchangeFillingAuxiliaryEnergyWave

/-! Exact kinetic moment of a true output arm from its measured spectral probes. -/
namespace BoseEinstein

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Classical BigOperators InnerProductSpace

open private FockSpectralTrial.fullSpectralOverlap_hasSum from BoseEinstein.FockHusimiSpectralCost

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The true Fock sector probe at an occupation basis vector is its ordinary
particle-number-resolved plane wave probability. -/
theorem FockSpectralTrial.exchangeFillingExpectation_probeOccupation {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (k : GrandOccupation) :
    (s.exchangeFillingExpectation (exchangeFillingFockSectorProbe k.1 ((occupationBasis ⟨k.1, L⟩) k.2).val)).re =
      s.modeProbability k := by
  rcases k with ⟨n, k⟩
  let e : PeriodicBosonicFock L := periodicOccupationBasis L ⟨n, k⟩
  let u : BosonicL2 ⟨n, L⟩ := occupationBasis ⟨n, L⟩ k
  let B := exchangeFillingFockSectorProbe n u.val
  let G (j : s.FullSpectralIndex) := s.fullSpectralWeight j * Complex.normSq ⟪e, s.fullSpectralVector j⟫_ℂ
  have hG : HasSum G (s.modeProbability ⟨n, k⟩) := FockSpectralTrial.fullSpectralOverlap_hasSum s ⟨n, k⟩
  have hInner (x : PeriodicBosonicFock L) : ⟪x, B x⟫_ℂ = (Complex.normSq ⟪e, x⟫_ℂ : ℂ) := by
    have he : e = lp.single 2 n u := periodicOccupationBasis_apply L ⟨n, k⟩
    change ⟪x, exchangeFillingFockSectorProbe n u.val x⟫_ℂ = _
    rw [inner_exchangeFillingFockSectorProbe, he, lp.inner_single_left, Submodule.coe_inner, Complex.normSq_eq_norm_sq]
  have hSum : s.exchangeFillingExpectation B = ∑' j, (s.fullSpectralWeight j : ℂ) *
      ⟪s.fullSpectralVector j, B (s.fullSpectralVector j)⟫_ℂ := mixedLocalExpectation_apply _ _ s.fullSpectralWeight_nonneg
        s.fullSpectralWeight_hasSum.summable (fun j ↦ (s.orthonormal_fullSpectralVector.norm_eq_one j).le) B
  have hRead : s.exchangeFillingExpectation B = ∑' j, (G j : ℂ) := hSum.trans (tsum_congr (fun j ↦ by
    rw [hInner, ← Complex.ofReal_mul]))
  have hComplex : HasSum (fun j ↦ (G j : ℂ)) (s.modeProbability ⟨n, k⟩ : ℂ) := hG.mapL Complex.ofRealCLM
  exact congrArg Complex.re (hRead.trans hComplex.tsum_eq)

set_option maxHeartbeats 1700000 in
/-- The measured kinetic energy of a true Fock marginal is the weighted
kinetic sum of its original native pure state probes. -/
theorem FockSpectralTrial.modeMeanKinetic_eq_weighted_probe {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) {I : Type*} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (P : I → GrandOccupation → ℝ) (hP : ∀ i k, 0 ≤ P i k)
    (hRow : ∀ i, Summable (fun k ↦ occupationKineticEnergy L k.2 * P i k))
    (hWeighted : Summable (fun i ↦ p i * ∑' k, occupationKineticEnergy L k.2 * P i k))
    (hProbe : ∀ k : GrandOccupation,
      (s.exchangeFillingExpectation (exchangeFillingFockSectorProbe k.1 ((occupationBasis ⟨k.1, L⟩) k.2).val)).re =
        ∑' i, p i * P i k) :
    (∑' k : GrandOccupation, s.modeProbability k * occupationKineticEnergy L k.2) =
      ∑' i, p i * ∑' k, occupationKineticEnergy L k.2 * P i k := by
  let f (z : I × GrandOccupation) := p z.1 * (occupationKineticEnergy L z.2.2 * P z.1 z.2)
  have hf₀ (z : I × GrandOccupation) : 0 ≤ f z :=
    mul_nonneg (hp z.1) (mul_nonneg (occupationKineticEnergy_nonneg L z.2.2) (hP z.1 z.2))
  have hCol (i : I) : (∑' k, f (i, k)) = p i * ∑' k, occupationKineticEnergy L k.2 * P i k := by
    simpa only [f, Prod.fst, Prod.snd] using (tsum_mul_left (a := p i) (f := fun k : GrandOccupation ↦
      occupationKineticEnergy L k.2 * P i k))
  have hf : Summable f := (summable_prod_of_nonneg (f := f) hf₀).2
    ⟨fun i ↦ (hRow i).mul_left (p i), hWeighted.congr (fun i ↦ (hCol i).symm)⟩
  have hMode (k : GrandOccupation) : (∑' i, f (i, k)) = s.modeProbability k * occupationKineticEnergy L k.2 := by
    simp_rw [f, mul_left_comm (p _) (occupationKineticEnergy L k.2)]
    rw [tsum_mul_left, ← hProbe, s.exchangeFillingExpectation_probeOccupation, mul_comm]
  calc
    _ = ∑' k, ∑' i, f (i, k) := tsum_congr (fun k ↦ (hMode k).symm)
    _ = ∑' i, ∑' k, f (i, k) := hf.tsum_comm
    _ = _ := tsum_congr hCol

end
end BoseEinstein
