import BoseEinstein.DisplacedThermalTrial
import BoseEinstein.KineticForm

/-!
# Sector realization of the displaced occupation amplitudes
-/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

private theorem hasSum_amplitudeNormSq {I : Type*} (u : OccupationAmplitudes I) :
    HasSum (fun i ↦ ‖u i‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

theorem occupationExteriorExpectation_eq_tsum {I J : Type*} (e : J → ℝ≥0∞)
    (u : OccupationAmplitudes (I × J)) :
    occupationExteriorExpectation e u = ∑' q : I × J, e q.2 * ENNReal.ofReal (‖u q‖ ^ 2) := by
  calc
    _ = ∑' q : J × I, e q.1 * ENNReal.ofReal (‖u (q.2, q.1)‖ ^ 2) := by
      rw [occupationExteriorExpectation, ENNReal.tsum_prod']
      refine tsum_congr (fun j ↦ ?_)
      have h := hasSum_amplitudeNormSq (occupationWaveSlice u j)
      rw [occupationWaveSliceWeight, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable]
      change e j * (∑' i : I, ENNReal.ofReal (‖u (i, j)‖ ^ 2)) =
        ∑' i : I, e j * ENNReal.ofReal (‖u (i, j)‖ ^ 2)
      exact ENNReal.tsum_mul_left.symm
    _ = _ := (Equiv.prodComm J I).tsum_eq
      (fun q : I × J ↦ e q.2 * ENNReal.ofReal (‖u q‖ ^ 2))

theorem splitOccupationKineticExpectation_eq_tsum (L : SideLength)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) :
    splitOccupationKineticExpectation L u = ∑' x : ℕ × ExcitedOccupation,
      ENNReal.ofReal (excitedOccupationKineticEnergy L x.2 * ‖u x‖ ^ 2) := by
  unfold splitOccupationKineticExpectation
  rw [occupationExteriorExpectation_eq_tsum]
  exact tsum_congr (fun x ↦ (ENNReal.ofReal_mul (excitedOccupationKineticEnergy_nonneg L x.2)).symm)

theorem splitOccupationKineticExpectation_displaced_single (L : SideLength)
    (U : OccupationAmplitudes ℕ ≃ₗᵢ[ℂ] OccupationAmplitudes ℕ) (x : ℕ × ExcitedOccupation) :
    splitOccupationKineticExpectation L (occupationUnitaryLift U (lp.single 2 x 1)) =
      ENNReal.ofReal (excitedOccupationKineticEnergy L x.2) := by
  classical
  rw [splitOccupationKineticExpectation_unitaryLift, splitOccupationKineticExpectation_eq_tsum,
    tsum_eq_single x]
  · simp [lp.single_apply]
  · intro y hy
    simp [lp.single_apply, hy]

/-- Extract the occupation coefficients in a fixed particle-number sector. -/
def displacedOccupationSectorCoefficients (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) (n : ℕ) :
    OccupationAmplitudes (Occupation n) :=
  ⟨fun k ↦ u (grandOccupationZeroModeEquiv ⟨n, k⟩), by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply (hasSum_amplitudeNormSq u).summable.comp_injective
    intro k l h
    have hcounts := congrArg (fun a : Σ i : ℕ, Occupation i ↦ a.2.counts)
      (grandOccupationZeroModeEquiv.injective h)
    cases k
    cases l
    simp_all⟩

/-- The physical bosonic wave in a fixed sector of the full Fock state. -/
def displacedOccupationSectorWave (L : SideLength)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) (n : ℕ) : BosonicL2 ⟨n, L⟩ :=
  (occupationBasis ⟨n, L⟩).repr.symm (displacedOccupationSectorCoefficients u n)

@[simp] theorem repr_displacedOccupationSectorWave (L : SideLength)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation)) (n : ℕ) (k : Occupation n) :
    (occupationBasis ⟨n, L⟩).repr (displacedOccupationSectorWave L u n) k =
      u (grandOccupationZeroModeEquiv ⟨n, k⟩) := by
  rw [displacedOccupationSectorWave, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Every physical sector of a finite-kinetic-energy displaced Fock wave
is in the corresponding kinetic form domain. -/
theorem displacedOccupationSectorWave_mem_kineticForm (L : SideLength)
    (u : OccupationAmplitudes (ℕ × ExcitedOccupation))
    (hFin : splitOccupationKineticExpectation L u ≠ ⊤) (n : ℕ) :
    displacedOccupationSectorWave L u n ∈ Set.range (kineticFormEmbedding ⟨n, L⟩) := by
  rw [splitOccupationKineticExpectation_eq_tsum] at hFin
  have hE := (ENNReal.summable_toReal hFin).congr (fun x ↦ ENNReal.toReal_ofReal
    (mul_nonneg (excitedOccupationKineticEnergy_nonneg L x.2) (sq_nonneg _)))
  have hinj : Function.Injective (fun k : Occupation n ↦ grandOccupationZeroModeEquiv ⟨n, k⟩) := by
    intro k l h
    have hcounts := congrArg (fun a : Σ i : ℕ, Occupation i ↦ a.2.counts)
      (grandOccupationZeroModeEquiv.injective h)
    cases k
    cases l
    simp_all
  apply (mem_range_kineticFormEmbedding_iff _ _).2
  refine (hE.comp_injective hinj).congr (fun k ↦ ?_)
  rw [repr_displacedOccupationSectorWave]
  change excitedOccupationKineticEnergy L (grandOccupationZeroModeEquiv ⟨n, k⟩).2 *
      ‖u (grandOccupationZeroModeEquiv ⟨n, k⟩)‖ ^ 2 = _
  rw [← occupationKineticEnergy_zeroModeEquiv, Equiv.symm_apply_apply]

end

end BoseEinstein
