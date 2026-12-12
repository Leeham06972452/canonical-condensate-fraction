import BoseEinstein.FockEntropySubadditivity

/-!
# Entropy balance for screened particle exchange

Screening and rotation preserve the orthonormality of the joint spectral
vectors. The row and column sums of their product-basis weights describe
the three reduced states. The basis indices can include particle-number
labels, so the comparison applies after dephasing the marginal number
sectors.
-/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

private theorem exchange_hasSum_prod_of_rows {I J : Type*} {f : I × J → ℝ}
    (hf : ∀ a, 0 ≤ f a) {q : I → ℝ} {c : ℝ}
    (hRow : ∀ i, HasSum (fun j ↦ f (i, j)) (q i)) (hQ : HasSum q c) :
    HasSum f c := by
  have hs : Summable f := (summable_prod_of_nonneg hf).2
    ⟨fun i ↦ (hRow i).summable, hQ.summable.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  exact ((hs.hasSum.prod_fiberwise hRow).unique hQ) ▸ hs.hasSum

private theorem exchange_hasSum_prod_weight {I J : Type*} {f : I → ℝ} {g : J → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) {u v : ℝ}
    (hF : HasSum f u) (hG : HasSum g v) :
    HasSum (fun a : I × J ↦ f a.1 * g a.2) (u * v) :=
  exchange_hasSum_prod_of_rows (fun a ↦ mul_nonneg (hf a.1) (hg a.2))
    (fun i ↦ hG.mul_left (f i)) (hF.mul_right v)

theorem localExchangeInputWeight_hasSum {I J : Type*} {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hP : HasSum p 1) (hQ : HasSum q 1) :
    HasSum (fun a : I × J ↦ p a.1 * q a.2) 1 := by
  simpa only [one_mul] using exchange_hasSum_prod_weight hp hq hP hQ

private theorem exchange_negMulLog_nonneg {I : Type*} {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1) (i : I) :
    0 ≤ Real.negMulLog (p i) :=
  Real.negMulLog_nonneg (hp i) (le_hasSum hP i (fun j _ ↦ hp j))

/-- The product input has the sum of the two input entropies. -/
theorem localExchangeInputEntropy_hasSum {I J : Type*} {p : I → ℝ} {q : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hP : HasSum p 1) (hQ : HasSum q 1)
    (hSp : Summable (fun i ↦ Real.negMulLog (p i)))
    (hSq : Summable (fun j ↦ Real.negMulLog (q j))) :
    HasSum (fun a : I × J ↦ Real.negMulLog (p a.1 * q a.2))
      ((∑' i, Real.negMulLog (p i)) + ∑' j, Real.negMulLog (q j)) := by
  have h₁ := exchange_hasSum_prod_weight (exchange_negMulLog_nonneg hp hP) hq hSp.hasSum hQ
  have h₂ := exchange_hasSum_prod_weight hp (exchange_negMulLog_nonneg hq hQ) hP hSq.hasSum
  simp only [mul_one, one_mul] at h₁ h₂
  refine (h₁.add h₂).congr_fun (fun a ↦ ?_)
  by_cases hp₀ : p a.1 = 0
  · simp [hp₀]
  by_cases hq₀ : q a.2 = 0
  · simp [hq₀]
  rw [Real.negMulLog, Real.log_mul hp₀ hq₀]
  simp only [Real.negMulLog]
  ring

/-- Subadditivity for the physical, retained auxiliary, and discarded
spectra. Row and column sums refer to the three one-species reductions in
their respective bases, which may be chosen separately in each number
sector. -/
theorem localExchangeEntropy_le_output_marginals {K I J D H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis (I × (J × D)) ℂ H)
    (ψ : K → H) (hψ : Orthonormal ℂ ψ)
    (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hP : HasSum p 1)
    (hS : Summable (fun k ↦ Real.negMulLog (p k)))
    (q : I → ℝ) (r : J → ℝ) (s : D → ℝ)
    (hQ : HasSum q 1) (hR : HasSum r 1) (hD : HasSum s 1)
    (hSq : Summable (fun i ↦ Real.negMulLog (q i)))
    (hSr : Summable (fun j ↦ Real.negMulLog (r j)))
    (hSd : Summable (fun d ↦ Real.negMulLog (s d))) :
    let w := spectralBasisWeights basis ψ p
    (∀ i, HasSum (fun a : J × D ↦ w (i, a)) (q i)) →
    (∀ j, HasSum (fun a : I × D ↦ w (a.1, j, a.2)) (r j)) →
    (∀ d, HasSum (fun a : I × J ↦ w (a.1, a.2, d)) (s d)) →
    (∑' k, Real.negMulLog (p k)) ≤
      (∑' i, Real.negMulLog (q i)) + (∑' j, Real.negMulLog (r j)) +
        (∑' d, Real.negMulLog (s d)) := by
  dsimp only
  intro hPhys hAux hDiscard
  let w := spectralBasisWeights basis ψ p
  have hw (a : I × (J × D)) : 0 ≤ w a := by
    exact tsum_nonneg (fun k ↦ mul_nonneg (hp k) (sq_nonneg _))
  have hW : HasSum w 1 := exchange_hasSum_prod_of_rows hw hPhys hQ
  let aux (a : J × D) := ∑' i, w (i, a)
  have hCols (a : J × D) : HasSum (fun i ↦ w (i, a)) (aux a) :=
    (hW.summable.comp_injective (fun _ _ h ↦ congrArg Prod.fst h)).hasSum
  have hAux' : HasSum aux 1 :=
    ((Equiv.prodComm (J × D) I).hasSum_iff.mpr hW).prod_fiberwise hCols
  have hRows (j : J) : HasSum (fun d ↦ aux (j, d)) (r j) :=
    ((Equiv.prodComm D I).hasSum_iff.mpr (hAux j)).prod_fiberwise (fun d ↦ hCols (j, d))
  have hCols' (d : D) : HasSum (fun j ↦ aux (j, d)) (s d) :=
    ((Equiv.prodComm J I).hasSum_iff.mpr (hDiscard d)).prod_fiberwise (fun j ↦ hCols (j, d))
  have hPhys₀ (i : I) : 0 ≤ q i := (hPhys i).tsum_eq ▸ tsum_nonneg (fun a ↦ hw (i, a))
  have hAux₀ (j : J) : 0 ≤ r j := (hAux j).tsum_eq ▸ tsum_nonneg (fun a ↦ hw (a.1, j, a.2))
  have hDiscard₀ (d : D) : 0 ≤ s d :=
    (hDiscard d).tsum_eq ▸ tsum_nonneg (fun a ↦ hw (a.1, a.2, d))
  have hAuxS := spectralShannonEntropy_prod_le_marginals aux r s
    (fun a ↦ tsum_nonneg (fun i ↦ hw (i, a))) hR hD hRows hCols' hSr hSd
  have h := (spectralShannonEntropy_le_basisMarginals basis ψ hψ p hp hP hS q aux
    hQ hAux' hPhys hCols hSq hAuxS.1).trans (add_le_add le_rfl hAuxS.2)
  have hn := exchange_negMulLog_nonneg hp hP
  have hnq := exchange_negMulLog_nonneg hPhys₀ hQ
  have hnr := exchange_negMulLog_nonneg hAux₀ hR
  have hns := exchange_negMulLog_nonneg hDiscard₀ hD
  unfold spectralShannonEntropy at h
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hS, ← ENNReal.ofReal_tsum_of_nonneg hnq hSq,
    ← ENNReal.ofReal_tsum_of_nonneg hnr hSr, ← ENNReal.ofReal_tsum_of_nonneg hns hSd,
    ← ENNReal.ofReal_add (tsum_nonneg hnr) (tsum_nonneg hns),
    ← ENNReal.ofReal_add (tsum_nonneg hnq) (add_nonneg (tsum_nonneg hnr) (tsum_nonneg hns))] at h
  rw [add_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (tsum_nonneg hnq) (add_nonneg (tsum_nonneg hnr) (tsum_nonneg hns)))).mp h

/-- The screened and rotated product state has the input entropy, bounded
by the sum of the three number-adapted output entropies. -/
theorem localExchangeEntropy_balance {K L I J D H G H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (screen : H →ₗᵢ[ℂ] G) (rotate : G →ₗᵢ[ℂ] H')
    (basis : HilbertBasis (I × (J × D)) ℂ H')
    (ψ : K × L → H) (hψ : Orthonormal ℂ ψ)
    (p : K → ℝ) (u : L → ℝ) (hp : ∀ k, 0 ≤ p k) (hu : ∀ l, 0 ≤ u l)
    (hP : HasSum p 1) (hU : HasSum u 1)
    (hSp : Summable (fun k ↦ Real.negMulLog (p k)))
    (hSu : Summable (fun l ↦ Real.negMulLog (u l)))
    (q : I → ℝ) (r : J → ℝ) (s : D → ℝ)
    (hQ : HasSum q 1) (hR : HasSum r 1) (hD : HasSum s 1)
    (hSq : Summable (fun i ↦ Real.negMulLog (q i)))
    (hSr : Summable (fun j ↦ Real.negMulLog (r j)))
    (hSd : Summable (fun d ↦ Real.negMulLog (s d))) :
    let w := spectralBasisWeights basis (rotate ∘ screen ∘ ψ) (fun a ↦ p a.1 * u a.2)
    (∀ i, HasSum (fun a : J × D ↦ w (i, a)) (q i)) →
    (∀ j, HasSum (fun a : I × D ↦ w (a.1, j, a.2)) (r j)) →
    (∀ d, HasSum (fun a : I × J ↦ w (a.1, a.2, d)) (s d)) →
    (∑' k, Real.negMulLog (p k)) + (∑' l, Real.negMulLog (u l)) ≤
      (∑' i, Real.negMulLog (q i)) + (∑' j, Real.negMulLog (r j)) +
        (∑' d, Real.negMulLog (s d)) := by
  intro w hPhys hAux hDiscard
  have hProd := localExchangeInputEntropy_hasSum hp hu hP hU hSp hSu
  rw [← hProd.tsum_eq]
  exact localExchangeEntropy_le_output_marginals basis (rotate ∘ screen ∘ ψ)
    (rotate.orthonormal_comp_iff.mpr (screen.orthonormal_comp_iff.mpr hψ))
    (fun a ↦ p a.1 * u a.2) (fun a ↦ mul_nonneg (hp a.1) (hu a.2))
    (localExchangeInputWeight_hasSum hp hu hP hU) hProd.summable q r s hQ hR hD hSq hSr hSd
    hPhys hAux hDiscard

end
end BoseEinstein
