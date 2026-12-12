import BoseEinstein.ExchangeFillingEntropyWave
import Mathlib.Analysis.Convex.Jensen

/-!
# Entropy of the finite auxiliary average

When the equal mixture of the auxiliary marginals has a Fock spectral
representation, measurement in that spectral basis proves entropy concavity.
The bounded sector projections recover the averaged particle number.
-/

namespace BoseEinstein

open Set InnerProductSpace
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

open private FockSpectralTrial.fullSpectralShannon_hasSum from BoseEinstein.FockHusimiSpectralCost

variable {L : SideLength} {v : Interaction}

/-- The expectation functional of the full periodic Fock spectral state. -/
def FockSpectralTrial.exchangeFillingExpectation (s : FockSpectralTrial L v) :
    LocalExpectation (PeriodicBosonicFock L) :=
  mixedLocalExpectation s.fullSpectralWeight s.fullSpectralVector

private theorem mul_card_exchangeFillingExpectation_re {I : Type*} (tori : Finset I)
    (averaged : FockSpectralTrial L v) (auxiliary : I → FockSpectralTrial L v)
    (hState : (tori.card : ℂ) • averaged.exchangeFillingExpectation =
      ∑ i ∈ tori, (auxiliary i).exchangeFillingExpectation)
    (A : PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L) :
    (tori.card : ℝ) * (averaged.exchangeFillingExpectation A).re =
      ∑ i ∈ tori, ((auxiliary i).exchangeFillingExpectation A).re := by
  have h := congrArg (fun e : LocalExpectation (PeriodicBosonicFock L) ↦ (e A).re) hState
  simpa only [smul_apply, smul_eq_mul, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, sum_apply, Complex.re_sum] using h

private theorem exchangeFillingBasisWeight_bounds {Ω : Type*}
    (s : FockSpectralTrial L v) (A : HilbertBasis Ω ℂ (PeriodicBosonicFock L)) (k : Ω) :
    0 ≤ spectralBasisWeights A s.fullSpectralVector s.fullSpectralWeight k ∧
      spectralBasisWeights A s.fullSpectralVector s.fullSpectralWeight k ≤ 1 := by
  have hBound (a : s.FullSpectralIndex) : ‖A.repr (s.fullSpectralVector a) k‖ ≤ 1 := by
    simpa only [HilbertBasis.repr_apply_apply, A.orthonormal.norm_eq_one k,
      s.orthonormal_fullSpectralVector.norm_eq_one a, one_mul] using
      norm_inner_le_norm (A k) (s.fullSpectralVector a)
  have hLe (a : s.FullSpectralIndex) :
      s.fullSpectralWeight a * ‖A.repr (s.fullSpectralVector a) k‖ ^ 2 ≤ s.fullSpectralWeight a :=
    mul_le_of_le_one_right (s.fullSpectralWeight_nonneg a)
      (pow_le_one₀ (norm_nonneg _) (hBound a))
  have hNonneg (a : s.FullSpectralIndex) :
      0 ≤ s.fullSpectralWeight a * ‖A.repr (s.fullSpectralVector a) k‖ ^ 2 :=
    mul_nonneg (s.fullSpectralWeight_nonneg a) (sq_nonneg _)
  have hSum := s.fullSpectralWeight_hasSum.summable.of_nonneg_of_le hNonneg hLe
  exact ⟨tsum_nonneg hNonneg, hasSum_le hLe hSum.hasSum s.fullSpectralWeight_hasSum⟩

private theorem mixedLocalExpectation_rankOne_re {J Ω H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : HilbertBasis Ω ℂ H) (ψ : J → H) (p : J → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hP : Summable p) (hψ : ∀ a, ‖ψ a‖ = 1) (k : Ω) :
    (mixedLocalExpectation p ψ (rankOne ℂ (A k) (A k))).re = spectralBasisWeights A ψ p k := by
  let q (a : J) := p a * ‖A.repr (ψ a) k‖ ^ 2
  have hNorm (a : J) : ‖A.repr (ψ a) k‖ ≤ 1 := by
    simpa only [HilbertBasis.repr_apply_apply, A.orthonormal.norm_eq_one k, hψ a, one_mul] using
      norm_inner_le_norm (A k) (ψ a)
  have hQ := hP.of_nonneg_of_le (g := q) (fun a ↦ mul_nonneg (hp a) (sq_nonneg _))
    (fun a ↦ mul_le_of_le_one_right (hp a) (pow_le_one₀ (norm_nonneg _) (hNorm a)))
  rw [mixedLocalExpectation_apply _ _ hp hP (fun a ↦ (hψ a).le)]
  have hInner (a : J) : ⟪ψ a, rankOne ℂ (A k) (A k) (ψ a)⟫_ℂ = (‖A.repr (ψ a) k‖ ^ 2 : ℝ) := by
    rw [rankOne_apply, inner_smul_right, HilbertBasis.repr_apply_apply,
      ← inner_conj_symm (ψ a) (A k), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hRead : (∑' a, (p a : ℂ) * ⟪ψ a, rankOne ℂ (A k) (A k) (ψ a)⟫_ℂ) = ∑' a, (q a : ℂ) :=
    tsum_congr (fun a ↦ by rw [hInner, ← Complex.ofReal_mul])
  have hCast := Complex.ofRealCLM.map_tsum hQ
  change ((∑' a, q a : ℝ) : ℂ) = ∑' a, (q a : ℂ) at hCast
  rw [hRead, ← hCast, Complex.ofReal_re]
  rfl

private theorem exchangeFillingExpectation_rankOne {Ω : Type*}
    (s : FockSpectralTrial L v) (A : HilbertBasis Ω ℂ (PeriodicBosonicFock L)) (k : Ω) :
    (s.exchangeFillingExpectation (rankOne ℂ (A k) (A k))).re =
      spectralBasisWeights A s.fullSpectralVector s.fullSpectralWeight k :=
  mixedLocalExpectation_rankOne_re A s.fullSpectralVector s.fullSpectralWeight s.fullSpectralWeight_nonneg
    s.fullSpectralWeight_hasSum.summable s.orthonormal_fullSpectralVector.norm_eq_one k

private theorem exchangeFillingBasisWeight_entropy_hasSum {Ω : Type*}
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    (A : HilbertBasis Ω ℂ (PeriodicBosonicFock L)) (inc : s.FullSpectralIndex ↪ Ω)
    (hInc : ∀ a, A (inc a) = s.fullSpectralVector a) :
    HasSum (fun k ↦ Real.negMulLog (spectralBasisWeights A s.fullSpectralVector s.fullSpectralWeight k))
      s.entropy := by
  classical
  let q := spectralBasisWeights A s.fullSpectralVector s.fullSpectralWeight
  have h (k : Ω) : q k = ∑' a, if inc a = k then s.fullSpectralWeight a else 0 := by
    apply tsum_congr
    intro a
    rw [← hInc, HilbertBasis.repr_apply_apply, orthonormal_iff_ite.mp A.orthonormal k (inc a)]
    by_cases h : inc a = k
    · simp [h]
    · simp [h, Ne.symm h]
  have hOn (a : s.FullSpectralIndex) : q (inc a) = s.fullSpectralWeight a := by
    rw [h, tsum_eq_single a, ite_eq_left rfl]
    intro b hb
    exact ite_eq_right (fun he ↦ hb (inc.injective he))
  have hOff (k : Ω) (hk : k ∉ Set.range inc) : q k = 0 := by
    simp only [h k, show ∀ a, inc a ≠ k from fun a he ↦ hk ⟨a, he⟩, ite_false, tsum_zero]
  refine (inc.injective.hasSum_iff (f := fun k ↦ Real.negMulLog (q k)) (fun k hk ↦ ?_)).mp ?_
  · simp [hOff k hk]
  · exact (FockSpectralTrial.fullSpectralShannon_hasSum s T hE).congr_fun (fun a ↦ by
      change Real.negMulLog (q (inc a)) = Real.negMulLog (s.fullSpectralWeight a)
      rw [hOn])

set_option maxHeartbeats 600000 in
/-- The spectral entropy of an equal mixture bounds the mean entropy of the
auxiliary marginals. The mixture identity is stated on every bounded observable. -/
theorem exchangeFilling_entropy_average_le {I : Type*} (tori : Finset I) (hTori : tori.Nonempty)
    (averaged : FockSpectralTrial L v) (auxiliary : I → FockSpectralTrial L v) (T : Temperature)
    (hAverageEnergy : Summable averaged.weightedSectorEnergy)
    (hAuxiliaryEnergy : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy)
    (hState : (tori.card : ℂ) • averaged.exchangeFillingExpectation =
      ∑ i ∈ tori, (auxiliary i).exchangeFillingExpectation) :
    (∑ i ∈ tori, (auxiliary i).entropy) ≤ (tori.card : ℝ) * averaged.entropy := by
  obtain ⟨Ω, A, inc, hInc⟩ := averaged.exists_fullSpectralBasis
  let q (i : I) := spectralBasisWeights A (auxiliary i).fullSpectralVector (auxiliary i).fullSpectralWeight
  let qAvg := spectralBasisWeights A averaged.fullSpectralVector averaged.fullSpectralWeight
  let h : ℝ := tori.card
  have hPos : 0 < h := Nat.cast_pos.mpr hTori.card_pos
  have hAvg (k : Ω) : h * qAvg k = ∑ i ∈ tori, q i k := by
    simpa only [h, q, qAvg, exchangeFillingExpectation_rankOne] using
      mul_card_exchangeFillingExpectation_re tori averaged auxiliary hState (rankOne ℂ (A k) (A k))
  have hTarget := exchangeFillingBasisWeight_entropy_hasSum averaged T hAverageEnergy A inc hInc
  have hJensen (k : Ω) : (∑ i ∈ tori, Real.negMulLog (q i k)) ≤ h * Real.negMulLog (qAvg k) := by
    have hOne : (∑ i ∈ tori, h⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hPos.ne'
    have hJ := Real.concaveOn_negMulLog.le_map_sum (t := tori) (w := fun _ ↦ h⁻¹) (p := fun i ↦ q i k)
      (fun _ _ ↦ inv_nonneg.mpr hPos.le) hOne
      (fun i _ ↦ (exchangeFillingBasisWeight_bounds (auxiliary i) A k).1)
    simp only [smul_eq_mul, ← Finset.mul_sum, ← hAvg k, inv_mul_cancel_left₀ hPos.ne'] at hJ
    rwa [← div_eq_inv_mul, div_le_iff₀ hPos, mul_comm] at hJ
  have hNonneg (i : I) (k : Ω) : 0 ≤ Real.negMulLog (q i k) :=
    Real.negMulLog_nonneg (exchangeFillingBasisWeight_bounds (auxiliary i) A k).1
      (exchangeFillingBasisWeight_bounds (auxiliary i) A k).2
  have hS (i : I) (hi : i ∈ tori) : Summable (fun k ↦ Real.negMulLog (q i k)) :=
    (hTarget.summable.mul_left h).of_nonneg_of_le (hNonneg i) (fun k ↦
      (Finset.single_le_sum (fun a _ ↦ hNonneg a k) hi).trans (hJensen k))
  have hEntropy (i : I) (hi : i ∈ tori) : (auxiliary i).entropy ≤ ∑' k, Real.negMulLog (q i k) := by
    let s := auxiliary i
    have hInput := FockSpectralTrial.fullSpectralShannon_hasSum s T (hAuxiliaryEnergy i hi)
    have hMeasured := spectralShannonEntropy_le_basisWeights A s.fullSpectralVector
      s.orthonormal_fullSpectralVector s.fullSpectralWeight s.fullSpectralWeight_nonneg
      s.fullSpectralWeight_hasSum hInput.summable (hS i hi)
    unfold spectralShannonEntropy at hMeasured
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ Real.negMulLog_nonneg (s.fullSpectralWeight_nonneg a)
      (le_hasSum s.fullSpectralWeight_hasSum a (fun j _ ↦ s.fullSpectralWeight_nonneg j))) hInput.summable,
      hInput.tsum_eq, ← ENNReal.ofReal_tsum_of_nonneg (hNonneg i) (hS i hi)] at hMeasured
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (hNonneg i))).mp hMeasured
  calc
    _ ≤ ∑ i ∈ tori, ∑' k, Real.negMulLog (q i k) := Finset.sum_le_sum hEntropy
    _ = ∑' k, ∑ i ∈ tori, Real.negMulLog (q i k) := (Summable.tsum_finsetSum hS).symm
    _ ≤ _ := hasSum_le hJensen (summable_sum hS).hasSum (hTarget.mul_left h)

private def exchangeFillingNumberProjection (L : SideLength) (k : ℕ) :
    PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L :=
  (lp.singleContinuousLinearMap ℂ (fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 k).comp
    (lp.evalCLM ℂ (fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 k)

private theorem exchangeFillingNumberProjection_single (k n : ℕ) (u : BosonicL2 ⟨n, L⟩) :
    exchangeFillingNumberProjection L k (lp.single 2 n u) =
      if n = k then lp.single 2 n u else 0 := by
  change lp.single (E := fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 k
    ((lp.single 2 n u : PeriodicBosonicFock L) k) = _
  by_cases h : n = k
  · subst k
    simp
  · rw [lp.single_apply_ne _ _ _ (Ne.symm h), ite_eq_right h]
    exact (lp.singleContinuousLinearMap ℂ (fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 k).map_zero

private theorem mixedLocalExpectation_re_of_weightedReadout {J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : J → H) (p : J → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hP : Summable p) (hψ : ∀ a, ‖ψ a‖ ≤ 1) (A : H →L[ℂ] H)
    (q : J → ℝ) (hQ : Summable q) (hInner : ∀ a, (p a : ℂ) * ⟪ψ a, A (ψ a)⟫_ℂ = (q a : ℂ)) :
    (mixedLocalExpectation p ψ A).re = ∑' a, q a := by
  rw [mixedLocalExpectation_apply _ _ hp hP hψ, tsum_congr hInner]
  have hCast := Complex.ofRealCLM.map_tsum hQ
  change ((∑' a, q a : ℝ) : ℂ) = ∑' a, (q a : ℂ) at hCast
  rw [← hCast, Complex.ofReal_re]

set_option maxHeartbeats 500000 in
private theorem exchangeFillingExpectation_numberWeight (s : FockSpectralTrial L v) (k : ℕ) :
    (s.exchangeFillingExpectation (exchangeFillingNumberProjection L k)).re = s.numberWeight k := by
  classical
  let q (a : s.FullSpectralIndex) := if a.1.1 = k then s.fullSpectralWeight a else 0
  have hQ := s.fullSpectralWeight_hasSum.summable.of_nonneg_of_le (g := q)
    (fun a ↦ by dsimp only [q]; split <;> simp [s.fullSpectralWeight_nonneg])
    (fun a ↦ by dsimp only [q]; split <;> simp [s.fullSpectralWeight_nonneg])
  have hProjection (a : s.FullSpectralIndex) :
      exchangeFillingNumberProjection L k (s.fullSpectralVector a) =
        if a.1.1 = k then s.fullSpectralVector a else 0 := by
    simpa only [FockSpectralTrial.fullSpectralVector] using exchangeFillingNumberProjection_single k a.1.1
      (formEmbedding ⟨a.1.1, L⟩ v ((s.sector a.1.1 a.1.2).state a.2))
  have hInner (a : s.FullSpectralIndex) : (s.fullSpectralWeight a : ℂ) *
      ⟪s.fullSpectralVector a, exchangeFillingNumberProjection L k (s.fullSpectralVector a)⟫_ℂ =
        (q a : ℂ) := by
    rw [hProjection]
    by_cases ha : a.1.1 = k
    · simp only [q, ha, ite_true, orthonormal_iff_ite.mp s.orthonormal_fullSpectralVector, mul_one]
    · simp only [q, ha, ite_false, inner_zero_right, mul_zero, Complex.ofReal_zero]
  unfold FockSpectralTrial.exchangeFillingExpectation
  rw [mixedLocalExpectation_re_of_weightedReadout _ _ s.fullSpectralWeight_nonneg
    s.fullSpectralWeight_hasSum.summable (fun a ↦ (s.orthonormal_fullSpectralVector.norm_eq_one a).le)
    _ q hQ hInner]
  rw [hQ.tsum_sigma' (fun n ↦ hQ.sigma_factor n)]
  have hRow (n : {n : ℕ // 0 < s.numberWeight n}) :
      (∑' a, q ⟨n, a⟩) = if n.1 = k then s.numberWeight n else 0 := by
    by_cases hn : n.1 = k
    · simpa only [q, hn, ite_true, FockSpectralTrial.fullSpectralWeight] using
        (((s.sector n.1 n.2).weight_sum.mul_left (s.numberWeight n)).tsum_eq.trans (mul_one _))
    · simp [q, hn]
  simp_rw [hRow]
  by_cases hk : 0 < s.numberWeight k
  · rw [tsum_eq_single (⟨k, hk⟩ : {n : ℕ // 0 < s.numberWeight n})]
    · simp
    · intro n hn
      exact ite_eq_right (fun h ↦ hn (Subtype.ext h))
  · have hZero : s.numberWeight k = 0 := le_antisymm (not_lt.mp hk) (s.numberWeight_nonneg k)
    simp only [hZero, show ∀ n : {n : ℕ // 0 < s.numberWeight n}, n.1 ≠ k from
      fun n hn ↦ hk (hn ▸ n.2), ite_false, tsum_zero]

/-- The exact equal mixture preserves the average particle count. -/
theorem exchangeFilling_meanParticles_average_eq {I : Type*} (tori : Finset I)
    (averaged : FockSpectralTrial L v) (auxiliary : I → FockSpectralTrial L v)
    (hState : (tori.card : ℂ) • averaged.exchangeFillingExpectation =
      ∑ i ∈ tori, (auxiliary i).exchangeFillingExpectation) :
    (tori.card : ℝ) * averaged.meanParticles = ∑ i ∈ tori, (auxiliary i).meanParticles := by
  have hWeight (n : ℕ) :
      (tori.card : ℝ) * averaged.numberWeight n = ∑ i ∈ tori, (auxiliary i).numberWeight n := by
    simpa only [exchangeFillingExpectation_numberWeight] using
      mul_card_exchangeFillingExpectation_re tori averaged auxiliary hState (exchangeFillingNumberProjection L n)
  unfold FockSpectralTrial.meanParticles
  rw [← tsum_mul_left, ← Summable.tsum_finsetSum (fun i _ ↦ (auxiliary i).number_summable)]
  apply tsum_congr
  intro n
  rw [← mul_assoc, hWeight n, Finset.sum_mul]

/-- Under a spectral realization of the auxiliary average, energy linearity
and the entropy bound give the two averaging premises of the exchange balance. -/
theorem exchangeFilling_freeEnergy_and_meanParticles_average {I : Type*}
    (tori : Finset I) (hTori : tori.Nonempty) (averaged : FockSpectralTrial L v)
    (auxiliary : I → FockSpectralTrial L v) {β : ℝ} (hβ : 0 < β)
    (hAverageEnergy : Summable averaged.weightedSectorEnergy)
    (hAuxiliaryEnergy : ∀ i ∈ tori, Summable (auxiliary i).weightedSectorEnergy)
    (hState : (tori.card : ℂ) • averaged.exchangeFillingExpectation =
      ∑ i ∈ tori, (auxiliary i).exchangeFillingExpectation)
    (hEnergy : (tori.card : ℝ) * (∑' n, averaged.weightedSectorEnergy n) =
      ∑ i ∈ tori, ∑' n, (auxiliary i).weightedSectorEnergy n) :
    (tori.card : ℝ) * averaged.rescaledFreeEnergy hβ ≤ ∑ i ∈ tori, (auxiliary i).rescaledFreeEnergy hβ ∧
      (tori.card : ℝ) * averaged.meanParticles = ∑ i ∈ tori, (auxiliary i).meanParticles := by
  let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  have hS := exchangeFilling_entropy_average_le tori hTori averaged auxiliary T hAverageEnergy hAuxiliaryEnergy hState
  refine ⟨?_, exchangeFilling_meanParticles_average_eq tori averaged auxiliary hState⟩
  change (tori.card : ℝ) * (rescaledKineticCoefficient *
    ((∑' n, averaged.weightedSectorEnergy n) - T.val * averaged.entropy)) ≤
    ∑ i ∈ tori, rescaledKineticCoefficient * ((∑' n, (auxiliary i).weightedSectorEnergy n) - T.val * (auxiliary i).entropy)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hS' := mul_le_mul_of_nonneg_left hS T.property.le
  have hE' := congrArg (rescaledKineticCoefficient * ·) hEnergy
  have hS'' := mul_le_mul_of_nonneg_left hS' rescaledKineticCoefficient_pos.le
  linarith only [hS'', hE']

end
end BoseEinstein
