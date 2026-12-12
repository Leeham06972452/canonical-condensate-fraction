import BoseEinstein.FockHusimiSpectralInput

/-!
# The full Husimi spectral cost is the ideal free-energy defect
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section

open private negMulLog_mul from BoseEinstein.FockNumberEntropy
open private hilbertBasis_hasSum_normSq from BoseEinstein.CountableQuantumPOVM

variable {L : SideLength} {v : Interaction}

private theorem hasSum_prod_of_nonneg_rows {I J : Type*} {p : I × J → ℝ}
    {r : I → ℝ} {R : ℝ} (hp : ∀ ij, 0 ≤ p ij)
    (hRow : ∀ i, HasSum (fun j ↦ p (i, j)) (r i)) (hR : HasSum r R) : HasSum p R := by
  have hS := (summable_prod_of_nonneg hp).2
    ⟨fun i ↦ (hRow i).summable, hR.summable.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  exact (hS.tsum_prod.trans ((tsum_congr (fun i ↦ (hRow i).tsum_eq)).trans hR.tsum_eq)) ▸ hS.hasSum

private theorem FockSpectralTrial.fullSpectralShannon_hasSum
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy) :
    HasSum (fun i ↦ Real.negMulLog (s.fullSpectralWeight i)) s.entropy := by
  have hpS := (particleNumber_entropy_le_log_mean s.numberWeight_nonneg s.numberWeight_sum
    s.number_summable.hasSum).1
  have hSS := (s.canonicalMixture_freeEnergy_le T hE).2.1
  let F (n : ℕ) := Real.negMulLog (s.numberWeight n) + s.weightedSectorEntropy n
  have hF : HasSum F s.entropy := hpS.hasSum.add hSS.hasSum
  have hSupp : Function.support F ⊆ range (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ n.1) := by
    intro n hn
    have h : 0 < s.numberWeight n := by
      by_contra! h
      have hz := le_antisymm h (s.numberWeight_nonneg n)
      exact hn (by simp [F, hz, FockSpectralTrial.weightedSectorEntropy])
    exact ⟨⟨n, h⟩, rfl⟩
  have hF' : HasSum (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ F n) s.entropy :=
    (((Subtype.val_injective (p := fun n ↦ 0 < s.numberWeight n)).tsum_eq
      (f := F) hSupp).trans hF.tsum_eq) ▸
        (hF.summable.subtype (fun n ↦ 0 < s.numberWeight n)).hasSum
  refine hasSum_sigma_of_nonneg_rows
    (fun i ↦ Real.negMulLog_nonneg (s.fullSpectralWeight_nonneg i)
      (le_hasSum s.fullSpectralWeight_hasSum i (fun j _ ↦ s.fullSpectralWeight_nonneg j))) ?_ hF'
  intro n
  let t := s.sector n.1 n.2
  have htS := (t.canonicalFreeEnergy_le T).2.1
  have h := (t.weight_sum.mul_right (Real.negMulLog (s.numberWeight n))).add
    (htS.hasSum.mul_left (s.numberWeight n))
  have hEq (i : t.Index) : Real.negMulLog (s.fullSpectralWeight ⟨n, i⟩) =
      t.weight i * Real.negMulLog (s.numberWeight n) + s.numberWeight n * Real.negMulLog (t.weight i) :=
    negMulLog_mul
  simpa only [hEq, one_mul, F, FockSpectralTrial.weightedSectorEntropy, dite_eq_left n.2,
    SectorSpectralTrial.entropy, t] using h

set_option maxHeartbeats 900000 in
private theorem FockSpectralTrial.fullSpectralOverlap_hasSum
    (s : FockSpectralTrial L v) (k : GrandOccupation) :
    HasSum (fun i ↦ s.fullSpectralWeight i *
      Complex.normSq ⟪periodicOccupationBasis L k, s.fullSpectralVector i⟫_ℂ) (s.modeProbability k) := by
  classical
  let u (i : s.FullSpectralIndex) := Complex.normSq ⟪periodicOccupationBasis L k, s.fullSpectralVector i⟫_ℂ
  have hU (i : s.FullSpectralIndex) : u i ≤ 1 := by
    have hNorm : HasSum (fun j : GrandOccupation ↦
        Complex.normSq ⟪periodicOccupationBasis L j, s.fullSpectralVector i⟫_ℂ) 1 := by
      simpa only [s.orthonormal_fullSpectralVector.norm_eq_one i, one_pow] using
        hilbertBasis_hasSum_normSq (periodicOccupationBasis L) (s.fullSpectralVector i)
    exact le_hasSum hNorm k (fun j _ ↦ Complex.normSq_nonneg _)
  let a (i : s.FullSpectralIndex) := s.fullSpectralWeight i * u i
  have hA : Summable a := s.fullSpectralWeight_hasSum.summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.fullSpectralWeight_nonneg i) (Complex.normSq_nonneg _))
    (fun i ↦ mul_le_of_le_one_right (s.fullSpectralWeight_nonneg i) (hU i))
  have hZero (n : {n : ℕ // 0 < s.numberWeight n}) (hn : k.1 ≠ n.1)
      (i : (s.sector n.1 n.2).Index) : a ⟨n, i⟩ = 0 := by
    dsimp only [a, u]
    rw [periodicOccupationBasis_apply, FockSpectralTrial.fullSpectralVector, lp.inner_single_left,
      lp.single_apply_ne _ _ _ hn, inner_zero_right, Complex.normSq_zero, mul_zero]
  change HasSum a (s.modeProbability k)
  suffices hEq : (∑' i, a i) = s.modeProbability k from hEq ▸ hA.hasSum
  rw [hA.tsum_sigma' (fun n ↦ hA.sigma_factor n)]
  by_cases h : 0 < s.numberWeight k.1
  · let n := (⟨k.1, h⟩ : {n : ℕ // 0 < s.numberWeight n})
    rw [tsum_eq_single n]
    · simp only [FockSpectralTrial.modeProbability, FockSpectralTrial.conditionalModeProbability,
        dite_eq_left h, SectorSpectralTrial.modeProbability, spectralBasisWeights]
      rw [← tsum_mul_left]
      refine tsum_congr (fun i ↦ ?_)
      dsimp only [a, u, n, FockSpectralTrial.fullSpectralWeight, FockSpectralTrial.fullSpectralVector]
      rw [periodicOccupationBasis_apply, lp.inner_single_left, lp.single_apply_self,
        Complex.normSq_eq_norm_sq, HilbertBasis.repr_apply_apply, Function.comp_apply, mul_assoc]
    · intro m hm
      have hn : k.1 ≠ m.1 := fun he ↦ hm ((Subtype.ext he).symm)
      simp only [hZero m hn, tsum_zero]
  · have hz := le_antisymm (not_lt.1 h) (s.numberWeight_nonneg k.1)
    rw [FockSpectralTrial.modeProbability, hz, zero_mul]
    have hN (n : {n : ℕ // 0 < s.numberWeight n}) : k.1 ≠ n.1 :=
      fun he ↦ h (he ▸ n.2)
    simp only [hZero _ (hN _), tsum_zero]

set_option maxHeartbeats 2200000 in
/-- In the exact physical spectral and ideal occupation bases, the
relative spectral cost has absolutely summable terms and totals the
physical ideal free-energy defect. -/
theorem FockSpectralTrial.hasSum_fullHusimiSpectralCost
    (s : FockSpectralTrial L v) (T : Temperature) (hE : Summable s.weightedSectorEnergy)
    (g : Mode → ℝ) (hg : ∀ k, 0 < g k) (hG : Summable (fun k ↦ Real.exp (-g k)))
    {A B : ℝ} (hGap : ∀ k, g k ≤ A * momentumNorm L k ^ 2 + B) :
    HasSum (fun ik : s.FullSpectralIndex × GrandOccupation ↦ s.fullSpectralWeight ik.1 *
      Complex.normSq ⟪periodicOccupationBasis L ik.2, s.fullSpectralVector ik.1⟫_ℂ *
      (Real.log (s.fullSpectralWeight ik.1) -
        Real.log ((idealDispersionReference g hg).real {(ik.2.2.counts : Mode → ℕ)})))
      (s.idealEntropyDefect g) := by
  let r := s.fullSpectralWeight
  let u (i : s.FullSpectralIndex) (k : GrandOccupation) :=
    Complex.normSq ⟪periodicOccupationBasis L k, s.fullSpectralVector i⟫_ℂ
  let q (k : GrandOccupation) := (idealDispersionReference g hg).real {(k.2.counts : Mode → ℕ)}
  let Z := idealDispersionLogPartition g
  let E (k : GrandOccupation) := occupationGapEnergy g k.2.counts
  let I := s.FullSpectralIndex
  have hShannon := s.fullSpectralShannon_hasSum T hE
  have hInc (i) : 0 ≤ Real.negMulLog (r i) := Real.negMulLog_nonneg (s.fullSpectralWeight_nonneg i)
    (le_hasSum s.fullSpectralWeight_hasSum i (fun j _ ↦ s.fullSpectralWeight_nonneg j))
  have hIncRow (i : s.FullSpectralIndex) : HasSum (u i) 1 := by
    have h := hilbertBasis_hasSum_normSq (periodicOccupationBasis L) (s.fullSpectralVector i)
    simpa only [u, s.orthonormal_fullSpectralVector.norm_eq_one i, one_pow] using h
  let inc (ik : I × GrandOccupation) := Real.negMulLog (r ik.1) * u ik.1 ik.2
  have hIncPos (ik : I × GrandOccupation) : 0 ≤ inc ik :=
    mul_nonneg (hInc ik.1) (Complex.normSq_nonneg _)
  have hIncSum : HasSum inc s.entropy :=
    hasSum_prod_of_nonneg_rows hIncPos
      (fun i ↦ by simpa only [inc, mul_one] using (hIncRow i).mul_left (Real.negMulLog (r i))) hShannon
  have hLog (k : GrandOccupation) : Real.log (q k) = -Z - E k := by
    rw [show q k = _ from idealDispersionReference_real_singleton g hg hG k.2.counts, Real.log_exp]
  have hZ : 0 ≤ Z := tsum_nonneg (fun k ↦ idealLogWeight_nonneg (hg k).le)
  have hE₀ (k) : 0 ≤ E k := occupationGapEnergy_nonneg (fun j ↦ (hg j).le) _
  have hRef := (s.modeProbability_hasSum.mul_right Z).add
    (s.modeGapEnergy_summable hE (fun k ↦ (hg k).le) hGap).hasSum
  rw [one_mul] at hRef
  have hRef' : HasSum (fun k ↦ s.modeProbability k * (Z + E k))
      (Z + ∑' k : GrandOccupation, s.modeProbability k * E k) :=
    hRef.congr_fun (fun _ ↦ mul_add _ _ _)
  let ref (ki : GrandOccupation × I) := r ki.2 * u ki.2 ki.1 * (Z + E ki.1)
  have hRefPos (ki : GrandOccupation × I) : 0 ≤ ref ki :=
    mul_nonneg (mul_nonneg (s.fullSpectralWeight_nonneg ki.2) (Complex.normSq_nonneg _))
      (add_nonneg hZ (hE₀ ki.1))
  have hRefSwapped : HasSum ref
      (Z + ∑' k : GrandOccupation, s.modeProbability k * E k) :=
    hasSum_prod_of_nonneg_rows hRefPos (fun k ↦ (s.fullSpectralOverlap_hasSum k).mul_right (Z + E k)) hRef'
  have hRefSum : HasSum (fun ik : I × GrandOccupation ↦ ref ik.swap)
      (Z + ∑' k : GrandOccupation, s.modeProbability k * E k) :=
    (Equiv.prodComm I GrandOccupation).hasSum_iff.2 hRefSwapped
  have hTotal := hRefSum.sub hIncSum
  have hEq : Z + (∑' k : GrandOccupation, s.modeProbability k * E k) - s.entropy =
      s.idealEntropyDefect g := by unfold FockSpectralTrial.idealEntropyDefect; dsimp only [Z, E]; ring
  rw [hEq] at hTotal
  refine hTotal.congr_fun (fun ik ↦ ?_)
  change r ik.1 * u ik.1 ik.2 * (Real.log (r ik.1) - Real.log (q ik.2)) =
    r ik.1 * u ik.1 ik.2 * (Z + E ik.2) - Real.negMulLog (r ik.1) * u ik.1 ik.2
  rw [hLog, Real.negMulLog]
  ring

end
end BoseEinstein
