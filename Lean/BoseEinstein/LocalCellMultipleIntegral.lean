import BoseEinstein.LocalCellSliceIntegral

/-!
# The integrated multiple-occupation inequality on one cell
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical

noncomputable section

set_option maxHeartbeats 1400000 in
/-- A bound for a distinguished-coordinate slice containing a selected
partner yields an integrated bound on all particles in the multiply
occupied cell. The kinetic and error terms are counted once per label. -/
theorem localMultipleCount_integral_le_of_slices {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {n : ℕ} (x₀ : X) {Q : Set X} (hQ : MeasurableSet Q)
    (a b c : ℝ) (hc : 0 ≤ c)
    (mass : (Fin (n + 1) → X) → ℝ)
    (pair : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → X) → ℝ)
    (kinetic : Fin (n + 1) → (Fin (n + 1) → X) → ℝ)
    (err : Fin (n + 1) → (Fin n → X) → ℝ)
    (hMass : Integrable mass (Measure.pi (fun _ ↦ μ)))
    (hPair : ∀ i j, Integrable (pair i j) (Measure.pi (fun _ ↦ μ)))
    (hKin : ∀ i, Integrable (kinetic i) (Measure.pi (fun _ ↦ μ)))
    (hErr : ∀ i, Integrable (err i) (Measure.pi (fun _ ↦ μ)))
    (hKin₀ : ∀ i z, 0 ≤ kinetic i z) (hErr₀ : ∀ i R, 0 ≤ err i R)
    (hSlice : ∀ (i : Fin (n + 1)) (R : Fin n → X) (j : Fin (n + 1)),
      selectedCellPartner (localCellLabels Q (i.insertNth x₀ R)) i = some j →
      a * (∫ x in Q, mass (i.insertNth x R) ∂μ) ≤
        b * (∫ x in Q, pair i j (i.insertNth x R) ∂μ) +
          c * (∫ x in Q, kinetic i (i.insertNth x R) ∂μ) + err i R) :
    a * (∫ z, (localMultipleCount Q z : ℝ) * mass z ∂Measure.pi (fun _ ↦ μ)) ≤
      b * (∑ i, ∫ z, if z i ∈ Q then
        (selectedCellPartner (localCellLabels Q z) i).elim 0 (fun j ↦ pair i j z) else 0
        ∂Measure.pi (fun _ ↦ μ)) +
      c * (∑ i, ∫ z, if z i ∈ Q then kinetic i z else 0 ∂Measure.pi (fun _ ↦ μ)) +
      ∑ i, ∫ R, err i R ∂Measure.pi (fun _ ↦ μ) := by
  let ν : Measure (Fin (n + 1) → X) := Measure.pi (fun _ ↦ μ)
  let η : Measure (Fin n → X) := Measure.pi (fun _ ↦ μ)
  let p (i : Fin (n + 1)) (R : Fin n → X) :=
    selectedCellPartner (localCellLabels Q (i.insertNth x₀ R)) i
  let L (i : Fin (n + 1)) (z : Fin (n + 1) → X) := if z i ∈ Q then
    (selectedCellPartner (localCellLabels Q z) i).elim 0 (fun _ ↦ mass z) else 0
  let U (i : Fin (n + 1)) (z : Fin (n + 1) → X) := if z i ∈ Q then
    (selectedCellPartner (localCellLabels Q z) i).elim 0 (fun j ↦ pair i j z) else 0
  let K (i : Fin (n + 1)) (z : Fin (n + 1) → X) := if z i ∈ Q then kinetic i z else 0
  let L₁ (i : Fin (n + 1)) (R : Fin n → X) := (p i R).elim 0
    (fun _ ↦ ∫ x in Q, mass (i.insertNth x R) ∂μ)
  let U₁ (i : Fin (n + 1)) (R : Fin n → X) := (p i R).elim 0
    (fun j ↦ ∫ x in Q, pair i j (i.insertNth x R) ∂μ)
  let K₁ (i : Fin (n + 1)) (R : Fin n → X) := ∫ x in Q, kinetic i (i.insertNth x R) ∂μ
  have hL (i : Fin (n + 1)) : Integrable (L i) ν :=
    integrable_localCellPartnerCharge hQ i (fun _ ↦ mass) (fun _ ↦ hMass)
  have hL₁ (i : Fin (n + 1)) :
      ((∫ z, L i z ∂ν) = ∫ R, L₁ i R ∂η) ∧ Integrable (L₁ i) η :=
    localCell_partnerChargeIntegral_eq_slice i x₀ hQ (fun _ ↦ mass) (fun _ ↦ hMass)
  have hU₁ (i : Fin (n + 1)) :
      ((∫ z, U i z ∂ν) = ∫ R, U₁ i R ∂η) ∧ Integrable (U₁ i) η :=
    localCell_partnerChargeIntegral_eq_slice i x₀ hQ (pair i) (hPair i)
  have hK₁ (i : Fin (n + 1)) :
      ((∫ z, K i z ∂ν) = ∫ R, K₁ i R ∂η) ∧ Integrable (K₁ i) η :=
    localCell_setIntegral_insertNth i hQ (kinetic i) (hKin i)
  have hPoint (i : Fin (n + 1)) (R : Fin n → X) :
      a * L₁ i R ≤ b * U₁ i R + c * K₁ i R + err i R := by
    cases h : p i R with
    | none =>
      have hK : 0 ≤ K₁ i R := integral_nonneg (fun x ↦ hKin₀ i (i.insertNth x R))
      simp only [L₁, U₁, h, Option.elim, mul_zero, zero_add]
      exact add_nonneg (mul_nonneg hc hK) (hErr₀ i R)
    | some j => simpa only [L₁, U₁, h, Option.elim] using hSlice i R j h
  have hOne (i : Fin (n + 1)) :
      a * (∫ z, L i z ∂ν) ≤ b * (∫ z, U i z ∂ν) + c * (∫ z, K i z ∂ν) + ∫ R, err i R ∂η := by
    have hLInt : Integrable (fun R ↦ a * L₁ i R) η := (hL₁ i).2.const_mul a
    have hUInt : Integrable (fun R ↦ b * U₁ i R) η := (hU₁ i).2.const_mul b
    have hKInt : Integrable (fun R ↦ c * K₁ i R) η := (hK₁ i).2.const_mul c
    have hUK : Integrable (fun R ↦ b * U₁ i R + c * K₁ i R) η := hUInt.add hKInt
    have h := integral_mono_ae hLInt (hUK.add (hErr i)) (Eventually.of_forall (hPoint i))
    change (∫ R, a * L₁ i R ∂η) ≤ ∫ R, b * U₁ i R + c * K₁ i R + err i R ∂η at h
    rw [integral_add hUK (hErr i), integral_add hUInt hKInt, integral_const_mul,
      integral_const_mul, integral_const_mul, ← (hL₁ i).1, ← (hU₁ i).1, ← (hK₁ i).1] at h
    exact h
  have hCount : (∫ z, (localMultipleCount Q z : ℝ) * mass z ∂ν) =
      ∑ i, ∫ z, L i z ∂ν := by
    rw [← integral_finsetSum _ (fun i _ ↦ hL i)]
    exact integral_congr_ae (Eventually.of_forall (fun z ↦ localMultipleCount_mul_eq_sum_partnerMass Q z (mass z)))
  change a * (∫ z, (localMultipleCount Q z : ℝ) * mass z ∂ν) ≤
    b * (∑ i, ∫ z, U i z ∂ν) + c * (∑ i, ∫ z, K i z ∂ν) + ∑ i, ∫ R, err i R ∂η
  rw [hCount, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ hOne i)

end
end BoseEinstein
