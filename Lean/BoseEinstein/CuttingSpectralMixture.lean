import BoseEinstein.CuttingClosedMeasurement
import BoseEinstein.IdealAnnulusSpectralEntropy

/-!
# Cutting a spectral mixture of periodic form states
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

/-- The cut probabilities obtained from a mixture of periodic form states. -/
def cuttingSpectralWeights {I : Type*} (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (u : I → Jet b) (p : I → ℝ) (a : CuttingOutcome b v w) : ℝ :=
  ∑' i, p i * cuttingBornWeight b v hw (u i).1 a

theorem cuttingSpectralWeights_nonneg {I : Type*} (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (u : I → Jet b) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (a : CuttingOutcome b v w) :
    0 ≤ cuttingSpectralWeights b v hw u p a :=
  tsum_nonneg (fun i ↦ mul_nonneg (hp i) (cuttingBornWeight_nonneg b v hw (u i).1 a))

private theorem cuttingSpectral_rows {I : Type*} (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (u : I → Jet b) (hU : ∀ i, u i ∈ formDomain b v) (hN : ∀ i, ‖(u i).1‖ = 1) (i : I) :
    HasSum (cuttingBornWeight b v hw (u i).1) 1 := by
  simpa only [hN i, one_pow] using cuttingBornWeight_hasSum b v hw (hU i)

private theorem cuttingSpectral_column_hasSum {I : Type*} (b : Box) (v : Interaction) {w : ℝ}
    (hw : 0 < w) (u : I → Jet b) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    (hR : ∀ i, HasSum (cuttingBornWeight b v hw (u i).1) 1) (a : CuttingOutcome b v w) :
    HasSum (fun i ↦ p i * cuttingBornWeight b v hw (u i).1 a) (cuttingSpectralWeights b v hw u p a) :=
  (hP.summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (hp i) (cuttingBornWeight_nonneg b v hw (u i).1 a))
    (fun i ↦ mul_le_of_le_one_right (hp i)
      (le_hasSum (hR i) a (fun a' _ ↦ cuttingBornWeight_nonneg b v hw (u i).1 a')))).hasSum

/-- Normalizing the input weights gives a normalized cut distribution. -/
theorem cuttingSpectralWeights_hasSum {I : Type*} (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (u : I → Jet b) (hU : ∀ i, u i ∈ formDomain b v) (hN : ∀ i, ‖(u i).1‖ = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1) :
    HasSum (cuttingSpectralWeights b v hw u p) 1 := by
  let A := CuttingOutcome b v w
  let F (x : I × A) := p x.1 * cuttingBornWeight b v hw (u x.1).1 x.2
  have hR := cuttingSpectral_rows b v hw u hU hN
  have hRow (i : I) : HasSum (fun a : A ↦ F (i, a)) (p i) := by
    simpa only [mul_one] using (hR i).mul_left (p i)
  have hF : Summable F := (summable_prod_of_nonneg
    (fun x ↦ mul_nonneg (hp x.1) (cuttingBornWeight_nonneg b v hw (u x.1).1 x.2))).2
      ⟨fun i ↦ (hRow i).summable, by
        change Summable (fun i ↦ ∑' a : A, F (i, a))
        rw [show (fun i ↦ ∑' a : A, F (i, a)) = p from funext (fun i ↦ (hRow i).tsum_eq)]
        exact hP.summable⟩
  have hTot : HasSum F 1 :=
    ((hF.hasSum.prod_fiberwise hRow).unique hP) ▸ hF.hasSum
  have hRev : HasSum (fun x : A × I ↦ F x.swap) 1 :=
    (Equiv.prodComm A I).hasSum_iff.mpr hTot
  exact hRev.prod_fiberwise (cuttingSpectral_column_hasSum b v hw u p hp hP hR)

/-- The entropy of the measured distribution bounds that of the input mixture. -/
theorem cuttingSpectralWeights_entropy_ge {I : Type*} (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (u : I → Jet b) (hU : ∀ i, u i ∈ formDomain b v) (hOrtho : Orthonormal ℂ (fun i ↦ (u i).1))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1)
    (hSE : Summable (fun i ↦ Real.negMulLog (p i)))
    (hCE : Summable (fun a ↦ Real.negMulLog (cuttingSpectralWeights b v hw u p a))) :
    (∑' i, Real.negMulLog (p i)) ≤ ∑' a, Real.negMulLog (cuttingSpectralWeights b v hw u p a) := by
  let A (i : I) := cuttingBornWeight b v hw (u i).1
  let q := cuttingSpectralWeights b v hw u p
  have hN (i : I) : ‖(u i).1‖ = 1 := hOrtho.norm_eq_one i
  have hR := cuttingSpectral_rows b v hw u hU hN
  have hQ := cuttingSpectralWeights_hasSum b v hw u hU hN p hp hP
  have hq := cuttingSpectralWeights_nonneg b v hw u p hp
  have hA (i : I) := cuttingBornWeight_nonneg b v hw (u i).1
  have hCol (a : CuttingOutcome b v w) : Summable (fun i ↦ A i a) ∧ (∑' i, A i a) ≤ 1 := by
    have h (s : Finset I) : (∑ i ∈ s, A i a) ≤ 1 := by
      simp_rw [A, cuttingBornWeight, norm_inner_symm (𝕜 := ℂ) (cuttingOutcomeTest b v hw a)]
      exact (hOrtho.sum_inner_products_le (cuttingOutcomeTest b v hw a)).trans
        (by simpa only [one_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (norm_cuttingOutcomeTest_le b v hw a) 2)
    have hS := summable_of_sum_le (fun i ↦ hA i a) h
    exact ⟨hS, hS.tsum_le_of_sum_le h⟩
  exact shannonEntropy_le_of_measurement_matrix p q A hp
    (fun i ↦ le_hasSum hP i (fun j _ ↦ hp j)) hq
    (fun a ↦ le_hasSum hQ a (fun c _ ↦ hq c)) hA hR hCol
    (cuttingSpectral_column_hasSum b v hw u p hp hP hR) hSE hCE

/-- The measured energy of the whole mixture increases by at most the seam
cost per particle. -/
theorem exists_cuttingSpectral_energy_le :
    ∃ C > (0 : ℝ), ∀ {I : Type*} (b : Box) (v : Interaction) (w : ℝ) (hw : 0 < w)
      (u : I → Jet b), (∀ i, u i ∈ formDomain b v) → (∀ i, ‖(u i).1‖ = 1) →
      ∀ (p : I → ℝ), (∀ i, 0 ≤ p i) → HasSum p 1 →
      Summable (fun i ↦ p i * quadraticEnergy b v (u i)) →
      Summable (fun a ↦ cuttingSpectralWeights b v hw u p a * cuttingOutcomeEnergy b v w a) ∧
        (∑' a, cuttingSpectralWeights b v hw u p a * cuttingOutcomeEnergy b v w a) ≤
          (∑' i, p i * quadraticEnergy b v (u i)) + C * b.particles / w ^ 2 := by
  obtain ⟨C, hC, hE⟩ := exists_cuttingBornEnergy_hasSum_le
  refine ⟨C, hC, fun {I} b v w hw u hU hN p hp hP hS ↦ ?_⟩
  let A (i : I) := cuttingBornWeight b v hw (u i).1
  let q := cuttingSpectralWeights b v hw u p
  let c := C * b.particles / w ^ 2
  let E (i : I) := quadraticEnergy b v (u i) + c
  have hR := cuttingSpectral_rows b v hw u hU hN
  have hTotal : HasSum (fun i ↦ p i * E i)
      ((∑' i, p i * quadraticEnergy b v (u i)) + c) := by
    have h := hS.hasSum.add (hP.mul_right c)
    simpa only [one_mul, E, mul_add] using h
  have hBound (i : I) : ∃ m, HasSum (fun a ↦ cuttingOutcomeEnergy b v w a * A i a) m ∧ m ≤ E i := by
    simpa only [hN i, one_pow, mul_one] using hE b v w hw (hU i)
  obtain ⟨hSummable, hIneq⟩ := expectation_le_of_measurement_matrix p q A
    (cuttingOutcomeEnergy b v w) E hp (cuttingSpectralWeights_nonneg b v hw u p hp)
    (fun i ↦ cuttingBornWeight_nonneg b v hw (u i).1) (cuttingOutcomeEnergy_nonneg b v w)
    (cuttingSpectral_column_hasSum b v hw u p hp hP hR) hBound hTotal.summable
  exact ⟨hSummable, hIneq.trans_eq hTotal.tsum_eq⟩

/-- A bound on the discarded number in each input state bounds the mean
discarded number in its spectral mixture. -/
theorem cuttingSpectral_discardedCount_le {I : Type*} (b : Box) (v : Interaction) {w : ℝ}
    (hw : 0 < w) (u : I → Jet b) (hU : ∀ i, u i ∈ formDomain b v) (hN : ∀ i, ‖(u i).1‖ = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : HasSum p 1) (M : I → ℝ)
    (hM : ∀ i, HasSum (fun a ↦ (cuttingDiscardedCount a.1 : ℝ) * cuttingBornWeight b v hw (u i).1 a) (M i))
    (hS : Summable (fun i ↦ p i * M i)) :
    Summable (fun a ↦ cuttingSpectralWeights b v hw u p a * (cuttingDiscardedCount a.1 : ℝ)) ∧
      (∑' a, cuttingSpectralWeights b v hw u p a * (cuttingDiscardedCount a.1 : ℝ)) ≤ ∑' i, p i * M i :=
  expectation_le_of_measurement_matrix p (cuttingSpectralWeights b v hw u p)
    (fun i ↦ cuttingBornWeight b v hw (u i).1) (fun a ↦ (cuttingDiscardedCount a.1 : ℝ)) M
    hp (cuttingSpectralWeights_nonneg b v hw u p hp) (fun i ↦ cuttingBornWeight_nonneg b v hw (u i).1)
    (fun _ ↦ Nat.cast_nonneg _)
    (cuttingSpectral_column_hasSum b v hw u p hp hP (cuttingSpectral_rows b v hw u hU hN))
    (fun i ↦ ⟨M i, hM i, le_rfl⟩) hS

end
end BoseEinstein
