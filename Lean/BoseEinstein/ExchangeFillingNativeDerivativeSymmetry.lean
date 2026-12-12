import BoseEinstein.ExchangeFillingNativeArmSpectralKinetic

/-! Label equivariance of the actual output derivative and its graph limits. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private swapAt waveRelabel waveRelabel_ae measurePreserving_waveRelabel
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeFillingChartSwap from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private exchangeScreenAssignmentAmplitude_relabel from BoseEinstein.ExchangeFillingNativeSymmetryWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InPoint" => Torus L ⊕ Torus M
local notation "Point" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "nativeVolume" => Measure.pi fun _ : ι ↦ pointVolume
local notation "NativeWave" => Lp ℂ 2 nativeVolume

omit [DecidableEq ι] in
private theorem exchangeFillingNativeRoutingValue_permute (θ : ι → (ι → InPoint) → ℝ)
    (hθ : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (U : (ι → InPoint) → ℂ) (hU : ∀ (σ : Equiv.Perm ι) x, U (x ∘ σ) = U x)
    (σ : Equiv.Perm ι) (z : ι → Point) :
    exchangeFillingNativeRoutingValue θ U (z ∘ σ) = exchangeFillingNativeRoutingValue θ U z := by
  let x (i : ι) := exchangeFillingForgetRoute (z i)
  let d (i : ι) := exchangeFillingReadRoute (z i)
  have hA : (fun i ↦ θ i (x ∘ σ)) = (fun i ↦ θ i x) ∘ σ := funext fun i ↦ hθ σ x i
  change (exchangeScreenAssignmentAmplitude (fun i ↦ θ i (x ∘ σ)) (d ∘ σ) : ℂ) * U (x ∘ σ) =
    (exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d : ℂ) * U x
  rw [hA, exchangeScreenAssignmentAmplitude_relabel, hU]

omit [Fintype ι] in
private theorem exchangeFillingPointwiseChartStep_permute (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (σ : Equiv.Perm ι) (a : ι) (U : (ι → Point) → ℂ) (x : ι → Point) :
    exchangeFillingPointwiseChartStep o p H φ a U (x ∘ σ) =
      exchangeFillingPointwiseChartStep o p H φ (σ a) (fun y ↦ U (y ∘ σ)) x := by
  let S := exchangeFillingChartSwap (D := M) o p H
  have hSwap : swapAt S a (x ∘ σ) = swapAt S (σ a) x ∘ σ := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [swapAt, Function.comp_apply]
    · simp [swapAt, Function.comp_apply, hi, σ.injective.ne hi]
  unfold exchangeFillingPointwiseChartStep
  rw [hSwap]
  rfl

omit [Fintype ι] in
private theorem exchangeFillingPointwiseChartRotation_permute (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (order : List ι) (σ : Equiv.Perm ι) (U : (ι → Point) → ℂ) (x : ι → Point) :
    exchangeFillingPointwiseChartRotation o p H φ order U (x ∘ σ) =
      exchangeFillingPointwiseChartRotation o p H φ (order.map σ) (fun y ↦ U (y ∘ σ)) x := by
  induction order generalizing x with
  | nil => rfl
  | cons a rest ih =>
    change exchangeFillingPointwiseChartStep o p H φ a
      (exchangeFillingPointwiseChartRotation o p H φ rest U) (x ∘ σ) = _
    rw [exchangeFillingPointwiseChartStep_permute]
    rw [funext ih]
    rfl

/-- The actual pointwise screened and rotated wave is permutation
symmetric when its input and all native tests have this symmetry. -/
theorem exchangeFillingPointwiseNativeJointRotation_symmetric (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (order : List ι) (hOrder : ∀ σ : Equiv.Perm ι, (order.map σ).Perm order)
    (θ : ι → (ι → InPoint) → ℝ) (hθ : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (U : (ι → InPoint) → ℂ) (hU : ∀ (σ : Equiv.Perm ι) x, U (x ∘ σ) = U x)
    (σ : Equiv.Perm ι) (x : ι → Point) :
    exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U) (x ∘ σ) =
      exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ U) x := by
  rw [exchangeFillingPointwiseChartRotation_permute o p H φ order σ, funext
    (exchangeFillingNativeRoutingValue_permute θ hθ U hU σ),
      exchangeFillingPointwiseChartRotation_eq_of_perm o p H φ (hOrder σ)]

omit [Fintype ι] in
/-- The actual Cartesian derivative of a symmetric native output is
equivariant under relabelling the differentiated coordinate. -/
theorem exchangeFillingDirectionalDerivative_symmetric (V : (ι → Point) → ℂ)
    (hV : ∀ (σ : Equiv.Perm ι) z, V (z ∘ σ) = V z) (σ : Equiv.Perm ι) (a : ι) (j : Fin 3) (x : ι → Point) :
    exchangeFillingDirectionalDerivative a j V (x ∘ σ) = exchangeFillingDirectionalDerivative (σ a) j V x := by
  have hShift (t : ℝ) : exchangeFillingShiftAt a j t (x ∘ σ) = exchangeFillingShiftAt (σ a) j t x ∘ σ := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [exchangeFillingShiftAt, Function.comp_apply]
    · simp [exchangeFillingShiftAt, Function.comp_apply, hi, σ.injective.ne hi]
  unfold exchangeFillingDirectionalDerivative
  simp_rw [hShift, hV]

local instance : IsFiniteMeasure pointVolume := by
  unfold exchangeFillingWithSpectatorMeasure localExchangeSumVolume
  infer_instance

omit [DecidableEq ι] in
/-- The permutation covariance of the native output derivatives is
closed under strong L² limits in each coordinate. -/
theorem exchangeFillingNativeDerivativeLimit_equivariant
    (D : ℕ → ι × Fin 3 → NativeWave) (e : ι × Fin 3 → NativeWave)
    (hD : ∀ q, Tendsto (fun n ↦ D n q) atTop (𝓝 (e q)))
    (hSym : ∀ n (σ : Equiv.Perm ι) (q : ι × Fin 3), ∀ᵐ x ∂nativeVolume,
      D n q (x ∘ σ) = D n (σ q.1, q.2) x) :
    ∀ (σ : Equiv.Perm ι) (q : ι × Fin 3), ∀ᵐ x ∂nativeVolume,
      e q (x ∘ σ) = e (σ q.1, q.2) x := by
  intro σ q
  let R := waveRelabel (μ := pointVolume) σ
  have hL (n : ℕ) : R (D n q) = D n (σ q.1, q.2) :=
    Lp.ext ((waveRelabel_ae σ (D n q)).trans (hSym n σ q))
  have hLeft := (R.continuous.tendsto (e q)).comp (hD q)
  have hRight : Tendsto (fun n ↦ R (D n q)) atTop (𝓝 (e (σ q.1, q.2))) :=
    (hD (σ q.1, q.2)).congr fun n ↦ (hL n).symm
  have h := tendsto_nhds_unique hLeft hRight
  exact (waveRelabel_ae σ (e q)).symm.trans (by rw [show R (e q) = _ from h])

end
end BoseEinstein
