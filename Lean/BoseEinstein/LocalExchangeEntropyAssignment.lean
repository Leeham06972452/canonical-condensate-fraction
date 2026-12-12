import BoseEinstein.CuttingAssignmentEntropy
import BoseEinstein.CuttingMarginals

/-!
# Entropy of a recorded screening assignment
-/

namespace BoseEinstein

noncomputable section

/-- When a labelled implementation records a screening assignment, its
entropy is bounded by the mean discarded number and the assignment
reference normalization. -/
theorem localExchangeRecordedAssignmentEntropy_le {A : Type*} {N : ℕ}
    (key : A → Fin N → Bool) (penalty : ℝ) {p : A → ℝ} {m : ℝ}
    (hp : ∀ a, 0 ≤ p a) (hP : HasSum p 1)
    (hMean : HasSum (fun a ↦ p a * (cuttingDiscardedCount (key a) : ℝ)) m) :
    let q := discreteMarginal key p
    (∑ labels, Real.negMulLog (q labels)) ≤
      penalty * m + N * Real.log (1 + Real.exp (-penalty)) := by
  let q := discreteMarginal key p
  have hQ : (∑ labels, q labels) = 1 := by
    simpa only [tsum_fintype] using (discreteMarginal_hasSum key hP).tsum_eq
  have hm : (∑ labels, q labels * (cuttingDiscardedCount labels : ℝ)) = m := by
    simpa only [tsum_fintype] using
      (hasSum_discreteMarginal_mul key hP.summable
        (fun labels ↦ (cuttingDiscardedCount labels : ℝ)) hMean).tsum_eq
  have h := cuttingAssignmentEntropy_le penalty q (discreteMarginal_nonneg key hp) hQ
  rwa [hm] at h

end
end BoseEinstein
