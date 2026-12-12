import BoseEinstein.ExchangeFillingNativeFockProduct
import BoseEinstein.ExchangeFillingIdealInputNumber
import BoseEinstein.ExchangeFillingIdealGibbsEntropy

/-! The actual mixed native input for upper counting. -/
namespace BoseEinstein

open scoped InnerProductSpace

open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

local notation "AuxLabels" => ℕ × ExcitedOccupation

/-- The product of a physical spectral vector and an ideal occupation eigenstate,
as an actual native bosonic Fock vector. -/
def exchangeFillingIdealGibbsInputVector {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (L : SideLength) (q : s.Index × AuxLabels) :
    ExchangeFillingNativeInputFock b.side L :=
  let k := grandOccupationZeroModeEquiv.symm q.2
  exchangeFillingNativeFockTensor b ⟨k.1, L⟩ (formEmbedding b v (s.state q.1))
    (occupationBasis ⟨k.1, L⟩ k.2)

theorem orthonormal_exchangeFillingIdealGibbsInputVector {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (L : SideLength) :
    Orthonormal ℂ (exchangeFillingIdealGibbsInputVector s L) := by
  let f := formEmbedding b v ∘ s.state
  let g (n : ℕ) := occupationBasis ⟨n, L⟩
  let e : s.Index × AuxLabels ≃ s.Index × (Σ n : ℕ, Occupation n) :=
    Equiv.prodCongr (Equiv.refl _) grandOccupationZeroModeEquiv.symm
  exact (orthonormal_exchangeFillingNativeFockTensor_fockAux b L s.orthonormal_state
    (fun n ↦ (g n).orthonormal)).comp e e.injective

theorem exchangeFillingIdealGibbsInputWeight_hasSum {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (L : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun q : s.Index × AuxLabels ↦ s.weight q.1 * displacedThermalWeight L β u q.2) 1 :=
  localExchangeInputWeight_hasSum s.weight_nonneg (fun _ ↦ (displacedThermalWeight_pos L β u _).le)
    s.weight_sum (displacedThermalWeight_hasSum L hβ hu)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- The total number of the actual product input has a finite square moment.
Any retained arm of the native occupation output inherits this moment. -/
theorem summable_exchangeFillingIdealGibbsInput_totalNumber_sq {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (L : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    Summable (fun q : s.Index × AuxLabels ↦ s.weight q.1 * displacedThermalWeight L β u q.2 *
      ((b.particles + idealExchangeInputNumber q.2 : ℕ) : ℝ) ^ 2) := by
  let w := displacedThermalWeight L β u
  let N (x : AuxLabels) := (idealExchangeInputNumber x : ℝ)
  let q (x : s.Index × AuxLabels) := s.weight x.1 * w x.2
  have hWeight₀ (x : AuxLabels) : 0 ≤ w x := (displacedThermalWeight_pos L β u x).le
  have hP : HasSum q 1 := exchangeFillingIdealGibbsInputWeight_hasSum s L hβ hu
  have hQ := summable_idealExchangeInputNumber_sq L hβ hu
  have hProd : Summable (fun x : s.Index × AuxLabels ↦ s.weight x.1 * (w x.2 * N x.2 ^ 2)) :=
    (exchange_hasSum_prod_weight s.weight_nonneg (fun x ↦ mul_nonneg (hWeight₀ x) (sq_nonneg _))
      s.weight_sum hQ.hasSum).summable
  have hB : Summable (fun x : s.Index × AuxLabels ↦
      q x * (2 * (b.particles : ℝ) ^ 2) + 2 * (s.weight x.1 * (w x.2 * N x.2 ^ 2))) :=
    (hP.summable.mul_right _).add (hProd.mul_left 2)
  have hDomin (x : s.Index × AuxLabels) :
      q x * ((b.particles : ℝ) + N x.2) ^ 2 ≤
        q x * (2 * (b.particles : ℝ) ^ 2) + 2 * (s.weight x.1 * (w x.2 * N x.2 ^ 2)) := by
    have hSquare : ((b.particles : ℝ) + N x.2) ^ 2 ≤ 2 * (b.particles : ℝ) ^ 2 + 2 * N x.2 ^ 2 := by
      nlinarith only [sq_nonneg ((b.particles : ℝ) - N x.2)]
    calc
      _ ≤ q x * (2 * (b.particles : ℝ) ^ 2 + 2 * N x.2 ^ 2) :=
        mul_le_mul_of_nonneg_left hSquare (mul_nonneg (s.weight_nonneg x.1) (hWeight₀ x.2))
      _ = _ := by unfold q; ring
  have hAll : Summable (fun x : s.Index × AuxLabels ↦ q x * ((b.particles : ℝ) + N x.2) ^ 2) :=
    hB.of_nonneg_of_le (fun x ↦ mul_nonneg (mul_nonneg (s.weight_nonneg x.1) (hWeight₀ x.2)) (sq_nonneg _)) hDomin
  exact hAll.congr (fun x ↦ congrArg (fun r : ℝ ↦ q x * r ^ 2) (Nat.cast_add _ _).symm)

end
end BoseEinstein
