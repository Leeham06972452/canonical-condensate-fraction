import BoseEinstein.ExchangeFillingNativeOccupationWave

/-! Native exchange on the full bosonic Fock sum. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)
open private waveRelabel waveRelabel_ae from BoseEinstein.ExchangeFillingCoordinateRotationWave

local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "InputWave" => Lp ℂ 2 inputVolume

local instance : IsFiniteMeasure (localExchangeSumVolume L M) := by
  unfold localExchangeSumVolume
  infer_instance

/-- The subspace of bosonic joint labelled waves of a fixed total
particle number on the physical and auxiliary tori. -/
def exchangeFillingNativeBosonicInput : Submodule ℂ InputWave where
  carrier := {u | ∀ σ : Equiv.Perm ι, waveRelabel σ u = u}
  zero_mem' := fun σ ↦ map_zero (waveRelabel σ)
  add_mem' := by
    intro u v hu hv σ
    exact (map_add (waveRelabel σ) u v).trans (congrArg₂ (· + ·) (hu σ) (hv σ))
  smul_mem' := by
    intro c u hu σ
    exact (map_smul (waveRelabel σ) c u).trans (congrArg (c • ·) (hu σ))

omit [DecidableEq ι] in
theorem mem_exchangeFillingNativeBosonicInput (u : InputWave) :
    u ∈ exchangeFillingNativeBosonicInput (ι := ι) L M ↔
      ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂inputVolume, u (x ∘ σ) = u x := by
  change (∀ σ : Equiv.Perm ι, waveRelabel σ u = u) ↔ _
  constructor
  · intro h σ
    have hAe := waveRelabel_ae σ u
    rw [h σ] at hAe
    exact hAe.symm
  · intro h σ
    exact Lp.ext ((waveRelabel_ae σ u).trans (h σ))

set_option maxHeartbeats 950000 in
/-- Linear isometry from the native bosonic input into actual
three-species occupation sectors at fixed total particle number. -/
def exchangeFillingNativeOccupationIsometry (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hEqv : ∀ (σ : Equiv.Perm ι) x a, θ a (x ∘ σ) = θ (σ a) x)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (hOrder : ∀ σ : Equiv.Perm ι, (order.map σ).Perm order) :
    exchangeFillingNativeBosonicInput (ι := ι) L M →ₗᵢ[ℂ]
      ExchangeOccupationHilbertSum (I := ι) (exchangeFillingOutputSpeciesVolume L M) := by
  let μ := exchangeFillingOutputSpeciesVolume L M
  let A := (exchangeFillingAssignmentIsometry (I := ι) μ).comp
    ((exchangeFillingNativeTagging L M).comp
      (exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order))
  have hA (u : exchangeFillingNativeBosonicInput (ι := ι) L M) :
      A u.val ∈ exchangeBosonicLabelled (I := ι) μ :=
    exchangeFillingAssignmentIsometry_mem_bosonic μ _ (exchangeFillingNativeTagging_preserves_symmetry L M _
      (exchangeFillingNativeJointRotation_preserves_symmetry o p hL hM θ hθ hPhysical hEqv φ hφ
        hSupport order hOrder u.val ((mem_exchangeFillingNativeBosonicInput L M u.val).mp u.property)))
  let T : exchangeFillingNativeBosonicInput (ι := ι) L M →ₗᵢ[ℂ]
      exchangeBosonicLabelled (I := ι) μ :=
    { toLinearMap :=
        { toFun := fun u ↦ ⟨A u.val, hA u⟩
          map_add' := fun u v ↦ Subtype.ext (map_add A u.val v.val)
          map_smul' := fun c u ↦ Subtype.ext (map_smul A c u.val) }
      norm_map' := fun u ↦ A.norm_map u.val }
  exact (exchangeBosonicReblock μ).comp T

/-- The full bosonic input Fock space over the two native tori. -/
abbrev ExchangeFillingNativeInputFock :=
  lp (fun n : ℕ ↦ exchangeFillingNativeBosonicInput (ι := Fin n) L M) 2

set_option maxHeartbeats 1000000 in
/-- The Fock-space isometry for the native exchange. Each total-number
sector is acted on by its own permutation-equivariant screening angles. -/
def exchangeFillingNativeFockIsometry (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ∀ n, Fin n → (Fin n → Torus L ⊕ Torus M) → ℝ)
    (hθ : ∀ n a, Measurable (θ n a))
    (hPhysical : ∀ n x a u, x a = Sum.inl u → θ n a x = 0)
    (hEqv : ∀ n (σ : Equiv.Perm (Fin n)) x a, θ n a (x ∘ σ) = θ n (σ a) x)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : ∀ n, List (Fin n)) (hOrder : ∀ n (σ : Equiv.Perm (Fin n)), ((order n).map σ).Perm (order n)) :
    ExchangeFillingNativeInputFock L M →ₗᵢ[ℂ]
      ExchangeOccupationFock (exchangeFillingOutputSpeciesVolume L M) := by
  let A n := exchangeFillingNativeOccupationIsometry L M o p hL hM (θ n) (hθ n) (hPhysical n) (hEqv n)
    φ hφ hSupport (order n) (hOrder n)
  let T : ExchangeFillingNativeInputFock L M →L[ℂ]
      ExchangeOccupationFock (exchangeFillingOutputSpeciesVolume L M) :=
    lp.mapCLM 2 (fun n ↦ (A n).toContinuousLinearMap) zero_le_one
      (fun n ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u ↦ by simp))
  refine ⟨T.toLinearMap, fun u ↦ ?_⟩
  change ‖T u‖ = ‖u‖
  have hOut := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (T u)
  have hIn := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hOut hIn
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [hOut, hIn]
  apply tsum_congr
  intro n
  change ‖A n (u n)‖ ^ 2 = ‖u n‖ ^ 2
  rw [LinearIsometry.norm_map]

/-- The standard enumeration rotates every label exactly once and
is permutation invariant in the sense required by bosonic symmetry. -/
theorem exchangeFillingFinRange_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map σ).Perm (List.finRange n) := by
  apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_finRange n).map σ.injective)
    (List.nodup_finRange n)
  ext i
  simp only [List.mem_toFinset, List.mem_finRange, List.mem_map, true_and, iff_true]
  exact ⟨σ.symm i, σ.apply_symm_apply i⟩

/-- Native exchange rotating every label in each total particle-number
sector of the bosonic input Fock space. -/
def exchangeFillingNativeFockExchange (o : Torus L) (p : Torus M)
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (θ : ∀ n, Fin n → (Fin n → Torus L ⊕ Torus M) → ℝ)
    (hθ : ∀ n a, Measurable (θ n a))
    (hPhysical : ∀ n x a u, x a = Sum.inl u → θ n a x = 0)
    (hEqv : ∀ n (σ : Equiv.Perm (Fin n)) x a, θ n a (x ∘ σ) = θ n (σ a) x)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H) :
    ExchangeFillingNativeInputFock L M →ₗᵢ[ℂ]
      ExchangeOccupationFock (exchangeFillingOutputSpeciesVolume L M) :=
  exchangeFillingNativeFockIsometry L M o p hL hM θ hθ hPhysical hEqv φ hφ
    hSupport List.finRange exchangeFillingFinRange_perm

end
end BoseEinstein
