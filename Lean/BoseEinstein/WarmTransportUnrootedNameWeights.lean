import BoseEinstein.WarmTransportUnrootedRecordKey
import BoseEinstein.WarmTransportCrossedEndpointLabelLaw

/-! Exact counting weights when the original deleted name is drawn
after its unrooted recorded key and physical endpoint. -/

namespace BoseEinstein

open OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The count of original names realizing a fixed physical endpoint is
the same for every endpoint. -/
def warmTransportNameAtEndpointEquiv (root : I) (a b : J) :
    {n : I ≃ J // n root = a} ≃ {n : I ≃ J // n root = b} :=
  Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl I) (Equiv.swap a b)) fun n ↦ by
    change n root = a ↔ Equiv.swap a b (n root) = b
    simpa only [Equiv.swap_apply_left] using
      ((Equiv.swap a b).injective.eq_iff (a := n root) (b := a)).symm

/-- Summing the same endpoint fibre count over the original free names
restores exactly the full original naming count. -/
theorem card_mul_card_warmTransportNameAtEndpoint (root : I) (a : J) (e : I ≃ J) :
    Fintype.card I * Fintype.card {n : I ≃ J // n root = a} = Fintype.card (I ≃ J) := by
  let E := Equiv.sigmaFiberEquiv (fun n : I ≃ J ↦ n root)
  have h := Fintype.card_congr E
  rw [Fintype.card_sigma] at h
  have hCard (j : J) : Fintype.card {n : I ≃ J // n root = j} =
      Fintype.card {n : I ≃ J // n root = a} :=
    Fintype.card_congr (warmTransportNameAtEndpointEquiv root j a)
  simp_rw [hCard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Fintype.card_congr e] at h
  exact h

/-- Uniformly drawing from all original names can be performed by
choosing a physical endpoint uniformly and then drawing a uniform
compatible original naming. -/
theorem sum_warmTransport_uniformNameAtEndpoint (root : I) (e : I ≃ J) (f : (I ≃ J) → ℝ≥0∞) :
    (Fintype.card (I ≃ J) : ℝ≥0∞)⁻¹ * (∑ n, f n) =
      (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ j : J,
        (Fintype.card {n : I ≃ J // n root = j} : ℝ≥0∞)⁻¹ * ∑ n : {n : I ≃ J // n root = j}, f n.val := by
  rw [← (Equiv.sigmaFiberEquiv (fun n : I ≃ J ↦ n root)).sum_comp f, Fintype.sum_sigma,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hCard : (Fintype.card (I ≃ J) : ℝ≥0∞) =
      (Fintype.card I : ℝ≥0∞) * (Fintype.card {n : I ≃ J // n root = j} : ℝ≥0∞) := by
    exact_mod_cast (card_mul_card_warmTransportNameAtEndpoint root j e).symm
  rw [hCard, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
  rfl

end
end BoseEinstein
