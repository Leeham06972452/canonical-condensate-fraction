import BoseEinstein.ExchangeFillingHardSphereColumnWave
import BoseEinstein.ExchangeFillingBoundedColumnWave
import BoseEinstein.ScatteringTrialDensityMatrixSector

/-! Exact hard-sphere energy and mass of the same spectator form columns. -/
namespace BoseEinstein

open MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section

set_option maxHeartbeats 1300000 in
/-- The hard-sphere form energy of the actual spectator columns sums to the
ordinary positive spectral diagonal of their measured marginal. -/
theorem tsum_exchangeFillingHardSphereColumn_energy_eq_diagonal {Y I J : Type}
    [MeasurableSpace Y] [Countable I] {ν : Measure Y} [IsFiniteMeasure ν]
    (b : Box) (a : SideLength) (A : HilbertBasis I ℂ (ConfigurationL2 b))
    (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (u : J → hilbertFormDomain b (.hardSphere a))
    (hCol : ∀ j, (formEmbedding b (.hardSphere a) (u j)).val = localExchangeOutputColumn f (B j))
    (hDiag : Summable (fun k : HardSphereEigenIndex b a ↦ hardSphereEigenenergy b a k *
      (localExchangeOutputMarginal B f (localExchangeRankOne (hardSphereEigenvector b a k).val)).re)) :
    (∑' j, quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (u j).val)) =
      ∑' k : HardSphereEigenIndex b a, hardSphereEigenenergy b a k *
        (localExchangeOutputMarginal B f (localExchangeRankOne (hardSphereEigenvector b a k).val)).re := by
  let K := HardSphereEigenIndex b a
  let P (k : K) := (hardSphereEigenvector b a k).val
  let e (k : K) := hardSphereEigenenergy b a k
  let q (j : J) (k : K) := e k * ‖⟪P k, localExchangeOutputColumn f (B j)⟫_ℂ‖ ^ 2
  have hQ (j : J) (k : K) : 0 ≤ q j k := mul_nonneg (hardSphereEigenenergy_nonneg b a k) (sq_nonneg _)
  have h := summable_localExchangeColumn_spectralEnergy b A B f P e (hardSphereEigenenergy_nonneg b a) hDiag
  have hProd : Summable (fun jk : J × K ↦ q jk.1 jk.2) :=
    (summable_prod_of_nonneg (fun jk : J × K ↦ hQ jk.1 jk.2)).2 h
  have hSwap : Summable (fun kj : K × J ↦ q kj.2 kj.1) :=
    (Equiv.prodComm K J).summable_iff.mpr hProd
  have hRow (j : J) : (∑' k, q j k) = quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (u j).val) := by
    refine ((hardSphereEigenbasis_energy_hasSum b a (u j)).congr_fun fun k ↦ ?_).tsum_eq
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, Submodule.coe_inner, hardSphereFormEmbedding_val, hCol]
    rfl
  have hColumn (k : K) : (∑' j, q j k) = e k * (localExchangeOutputMarginal B f (localExchangeRankOne (P k))).re := by
    rw [localExchangeOutputMarginal_rankOne A, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [← inner_localExchangeOutputColumn]
  calc
    _ = ∑' j, ∑' k, q j k := tsum_congr fun j ↦ (hRow j).symm
    _ = ∑' jk : J × K, q jk.1 jk.2 := (hProd.tsum_prod' h.1).symm
    _ = ∑' kj : K × J, q kj.2 kj.1 := (Equiv.prodComm J K).tsum_eq (fun kj : K × J ↦ q kj.2 kj.1)
    _ = ∑' k, ∑' j, q j k := hSwap.tsum_prod' hSwap.prod_factor
    _ = _ := tsum_congr hColumn

/-- The lifted hard-sphere form mass and energy sum to its full graph norm. -/
theorem norm_sq_exchangeFillingHardSphereColumn (b : Box) (a : SideLength)
    (u : hilbertFormDomain b (.hardSphere a)) :
    ‖u‖ ^ 2 = ‖(formEmbedding b (.hardSphere a) u).val‖ ^ 2 +
      quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) := by
  change ‖u.val‖ ^ 2 = _
  rw [hilbertJet_norm_sq, formEmbedding_val]
  simp only [quadraticEnergy, Interaction.pairEnergy, zero_mul, integral_zero, add_zero]

end
end BoseEinstein
