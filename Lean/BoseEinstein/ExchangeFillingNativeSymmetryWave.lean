import BoseEinstein.ExchangeFillingNativeJointWave

/-! Relabelling commutes with the native screened exchange. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InputPoint" => Torus L ⊕ Torus M
local notation "OutputPoint" => ExchangeFillingChartPoint L M M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

omit [DecidableEq ι] in
private theorem exchangeScreenAssignmentAmplitude_relabel (σ : Equiv.Perm ι)
    (θ : ι → ℝ) (d : ι → Bool) :
    exchangeScreenAssignmentAmplitude (θ ∘ σ) (d ∘ σ) = exchangeScreenAssignmentAmplitude θ d := by
  unfold exchangeScreenAssignmentAmplitude
  exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)

/-- Equivariant screening preserves the permutation symmetry of the
original position wave in the actual discarded-tagged space. -/
theorem exchangeFillingNativeRouting_preserves_symmetry
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (u : Lp ℂ 2 inputVolume)
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂inputVolume, u (x ∘ σ) = u x) :
    ∀ σ : Equiv.Perm ι, ∀ᵐ z ∂outputVolume,
      exchangeFillingNativeRouting volume volume θ hθ hPhysical u (z ∘ σ) =
        exchangeFillingNativeRouting volume volume θ hθ hPhysical u z := by
  intro σ
  let μ := localExchangeSumVolume L M
  let ν := exchangeFillingWithSpectatorMeasure μ (volume : Measure (Torus M))
  let _ : IsFiniteMeasure μ := by unfold μ localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν exchangeFillingWithSpectatorMeasure; infer_instance
  have hπ : MeasurePreserving (fun z : ι → OutputPoint ↦ z ∘ σ) outputVolume outputVolume :=
    (measurePreserving_piCongrLeft (fun _ : ι ↦ ν) σ).symm _
  have h := exchangeFillingNativeRouting_ae volume volume θ hθ hPhysical u u (EventuallyEq.rfl)
  have hForget := (exchangeFillingForgetRoute_quasiMeasurePreserving
    (volume : Measure (Torus L)) (volume : Measure (Torus M))).ae (hSym σ)
  filter_upwards [h, hπ.quasiMeasurePreserving.ae h, hForget] with z hz hzσ hforget
  rw [show exchangeFillingNativeRouting volume volume θ hθ hPhysical u (z ∘ σ) =
    exchangeFillingNativeRoutingValue θ u (z ∘ σ) from hzσ, hz]
  let x (i : ι) := exchangeFillingForgetRoute (z i)
  let d (i : ι) := exchangeFillingReadRoute (z i)
  have hAngle : (fun a ↦ θ a (x ∘ σ)) = (fun a ↦ θ a x) ∘ σ := funext fun a ↦ hEqv σ x a
  change (exchangeScreenAssignmentAmplitude (fun a ↦ θ a (x ∘ σ)) (d ∘ σ) : ℂ) * u (x ∘ σ) =
    (exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) d : ℂ) * u x
  rw [hAngle, exchangeScreenAssignmentAmplitude_relabel, hforget]

/-- Rotating all labels of a symmetric screened wave preserves bosonic
symmetry across the physical, auxiliary and discarded assignments. -/
theorem exchangeFillingLabelledChartRotationWithSpectators_preserves_symmetry
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (hOrder : ∀ σ : Equiv.Perm ι, (order.map σ).Perm order)
    (u : Lp ℂ 2 outputVolume)
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ z ∂outputVolume, u (z ∘ σ) = u z) :
    ∀ σ : Equiv.Perm ι, ∀ᵐ z ∂outputVolume,
      exchangeFillingLabelledChartRotationWithSpectators L M o p volume hL hM φ hφ hSupport order u (z ∘ σ) =
        exchangeFillingLabelledChartRotationWithSpectators L M o p volume hL hM φ hφ hSupport order u z := by
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure (exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
      (volume : Measure (Torus M))) := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  unfold exchangeFillingLabelledChartRotationWithSpectators
  exact exchangeFillingRotateCoordinates_preserves_symmetry _ _ _ _ _ _ _ _ _ _ order hOrder u hSym

/-- The screened and rotated joint output of a bosonic input is
bosonic, before disintegration into its occupation sectors. -/
theorem exchangeFillingNativeJointRotation_preserves_symmetry
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (hOrder : ∀ σ : Equiv.Perm ι, (order.map σ).Perm order)
    (u : Lp ℂ 2 inputVolume)
    (hSym : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂inputVolume, u (x ∘ σ) = u x) :
    ∀ σ : Equiv.Perm ι, ∀ᵐ z ∂outputVolume,
      exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order u (z ∘ σ) =
        exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order u z :=
  exchangeFillingLabelledChartRotationWithSpectators_preserves_symmetry o p hL hM φ hφ hSupport order hOrder _
    (exchangeFillingNativeRouting_preserves_symmetry θ hθ hPhysical hEqv u hSym)

end
end BoseEinstein
