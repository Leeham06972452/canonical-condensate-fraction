import BoseEinstein.FiniteHusimiGeometricReference
import BoseEinstein.LocalStateWeylThermalReference

/-!
# Canonical Husimi entropy against the physical upper-mode reference
-/

namespace BoseEinstein

open MeasureTheory InformationTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

/-- A finite canonical selected-mode measurement on the physical annulus
has relative entropy against the actual upper-mode ideal Husimi law bounded
by its retained spectral cost. -/
theorem SectorSpectralTrial.exists_upperHusimi_klDiv_le
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    {β m r R : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) (hr : 0 ≤ r) :
    let S := thermalAnnulusModes b.side r R
    let A := SelectedModeCounts b.particles S
    let p (j : S) := idealGeometricSuccess (idealModeGap b.side β m j)
      (idealModeGap_nonneg b.side hβ.le hm j)
    ∃ (e : OrthonormalBasis (Fin (Fintype.card A)) ℂ (EuclideanSpace ℂ A)) (w : Fin (Fintype.card A) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      s.selectedHusimiMeasure S =
        finiteHusimiSpectralMeasure (fun a : A ↦ fun j ↦ (a j : ℕ)) e w ∧
      klDiv (s.selectedHusimiMeasure S) (upperIdealHusimi b.side β m r R hβ.le hm) ≤ ENNReal.ofReal
        (∑ ia : Fin (Fintype.card A) × A, w ia.1 * Complex.normSq
          ⟪(EuclideanSpace.basisFun A ℂ) ia.2, e ia.1⟫_ℂ *
          (Real.log (w ia.1) - Real.log (finiteGeometricOccupationWeight b.particles p ia.2))) := by
  let S := thermalAnnulusModes b.side r R
  let p (j : S) := idealGeometricSuccess (idealModeGap b.side β m j)
    (idealModeGap_nonneg b.side hβ.le hm j)
  have hp (j : S) : 0 < (p j : ℝ) := by
    have hj := ((mem_thermalAnnulusModes _ _ _ _).1 j.property).1
    have hgap : 0 < idealModeGap b.side β m j :=
      mul_pos hβ (add_pos_of_pos_of_nonneg
        (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos (hr.trans_lt hj))) hm)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hgap))
  have hp' (j : S) : (p j : ℝ) < 1 := by
    change 1 - Real.exp (-idealModeGap b.side β m j) < 1
    linarith only [Real.exp_pos (-idealModeGap b.side β m j)]
  exact s.exists_selectedHusimi_klDiv_geometricProduct_le S p hp hp'

end
end BoseEinstein
