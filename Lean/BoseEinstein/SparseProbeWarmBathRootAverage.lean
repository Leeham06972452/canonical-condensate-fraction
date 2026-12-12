import BoseEinstein.SparseProbeWarmBathMeshSum
import BoseEinstein.SparseProbeWarmBathSplitMean

/-! Average the common offset of all uniform probe roots after the
correlated fixed-offset bath estimate. -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

/-- A bath bound on almost every common offset can be integrated over
that offset, with old retained sets still depending on the old bath. -/
theorem sparseProbe_warmBathCommonRootAverage_le_ae {P X I J : Type*}
    [MeasurableSpace P] [MeasurableSpace X] [Fintype I] [Fintype J]
    (μ : Measure P) (ν : Measure X) [SFinite μ] [SFinite ν]
    (q B : ℝ≥0∞) (active : I → P → Finset J)
    (hActive : ∀ i j, MeasurableSet {p | j ∈ active i p})
    (cost : I → J → P × X → ℝ≥0∞) (hCost : ∀ i j, Measurable (cost i j))
    (hBound : ∀ᵐ x ∂ν, (∑ i, q * ∫⁻ p, ∑ j ∈ active i p, cost i j (p, x) ∂μ) ≤ B) :
    (∑ i, q * ∫⁻ p, ∑ j ∈ active i p, (∫⁻ x, cost i j (p, x) ∂ν) ∂μ) ≤ B * ν univ := by
  let F (i : I) (p : P × X) := ∑ j ∈ active i p.1, cost i j p
  have hF (i : I) : Measurable (F i) := by
    let A (j : J) : Set (P × X) := Prod.fst ⁻¹' {p | j ∈ active i p}
    have hA (j : J) : MeasurableSet (A j) := (hActive i j).preimage measurable_fst
    have hEq : F i = fun p ↦ ∑ j, (A j).indicator (cost i j) p := by
      funext p
      unfold F
      simp only [Set.indicator, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [A]) (fun _ _ ↦ rfl)
    rw [hEq]
    exact Finset.measurable_sum _ (fun j _ ↦ (hCost i j).indicator (hA j))
  have hInner (i : I) (p : P) : (∑ j ∈ active i p, (∫⁻ x, cost i j (p, x) ∂ν)) =
      ∫⁻ x, F i (p, x) ∂ν := by
    unfold F
    exact (lintegral_finsetSum (active i p) (fun j _ ↦ (hCost i j).comp
      (measurable_const.prodMk measurable_id))).symm
  let G (i : I) (x : X) := ∫⁻ p, F i (p, x) ∂μ
  have hG (i : I) : Measurable (G i) := (hF i).lintegral_prod_left'
  calc
    _ = ∑ i, (∫⁻ x, q * G i x ∂ν) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [hInner i]
      rw [lintegral_lintegral_swap (hF i).aemeasurable, lintegral_const_mul q (hG i)]
    _ = ∫⁻ x, ∑ i, q * G i x ∂ν :=
      (lintegral_finsetSum _ fun i _ ↦ (hG i).const_mul q).symm
    _ ≤ ∫⁻ _x, B ∂ν := lintegral_mono_ae hBound
    _ = _ := lintegral_const B

/-- Integrate a pointwise bound over the common root offset. -/
theorem sparseProbe_warmBathCommonRootAverage_le {P X I J : Type*}
    [MeasurableSpace P] [MeasurableSpace X] [Fintype I] [Fintype J]
    (μ : Measure P) (ν : Measure X) [SFinite μ] [SFinite ν]
    (q B : ℝ≥0∞) (active : I → P → Finset J)
    (hActive : ∀ i j, MeasurableSet {p | j ∈ active i p})
    (cost : I → J → P × X → ℝ≥0∞) (hCost : ∀ i j, Measurable (cost i j))
    (hBound : ∀ x, (∑ i, q * ∫⁻ p, ∑ j ∈ active i p, cost i j (p, x) ∂μ) ≤ B) :
    (∑ i, q * ∫⁻ p, ∑ j ∈ active i p, (∫⁻ x, cost i j (p, x) ∂ν) ∂μ) ≤ B * ν univ :=
  sparseProbe_warmBathCommonRootAverage_le_ae μ ν q B active hActive cost hCost (ae_of_all _ hBound)

end
end BoseEinstein
