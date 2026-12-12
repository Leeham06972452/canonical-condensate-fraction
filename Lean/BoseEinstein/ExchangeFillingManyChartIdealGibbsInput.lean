import BoseEinstein.ExchangeFillingManyChartInputNumber
import BoseEinstein.ExchangeFillingManyChartSymmetricInputGridCount
import BoseEinstein.ExchangeFillingIdealGibbsNativeInput

/-! The physical canonical state times all independent massive ideal auxiliary states. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

open private boundedFormOfKineticDiagonal boundedFormOfKineticDiagonal_wave from BoseEinstein.ExchangeFillingBoundedColumnWave
open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

local notation "Ideal" => ℕ × ExcitedOccupation

private theorem occupationBasis_summable_kineticDiagonal (b : Box) (a : Occupation b.particles) :
    Summable (fun i ↦ occupationKineticEnergy b.side i * ‖(occupationBasis b).repr ((occupationBasis b) a) i‖ ^ 2) := by
  have h (i : Occupation b.particles) : occupationKineticEnergy b.side i * ‖(occupationBasis b).repr ((occupationBasis b) a) i‖ ^ 2 =
      if i = a then occupationKineticEnergy b.side a else 0 := by
    rw [HilbertBasis.repr_self]
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi]
  refine summable_of_hasFiniteSupport ((Set.finite_singleton a).subset ?_)
  intro i hi
  by_contra hia
  apply hi
  change occupationKineticEnergy b.side i * ‖(occupationBasis b).repr ((occupationBasis b) a) i‖ ^ 2 = 0
  rw [h, ite_eq_right (fun hi ↦ (hia (Set.mem_singleton_iff.mpr hi)).elim)]

/-- The auxiliary ideal occupation has its ordinary form jet and ideal
kinetic energy. The bounded form parameter fixes the common domain. -/
def manyChartIdealInputForm (M : SideLength) (v : BoundedRepulsion) (x : Ideal) :
    hilbertFormDomain ⟨idealExchangeInputNumber x, M⟩ (.bounded v) :=
  let b : Box := ⟨idealExchangeInputNumber x, M⟩
  let a := (grandOccupationZeroModeEquiv.symm x).2
  boundedFormOfKineticDiagonal b v ((occupationBasis b) a) (occupationBasis_summable_kineticDiagonal b a)

theorem manyChartIdealInputForm_wave (M : SideLength) (v : BoundedRepulsion) (x : Ideal) :
    formEmbedding ⟨idealExchangeInputNumber x, M⟩ (.bounded v) (manyChartIdealInputForm M v x) =
      (occupationBasis ⟨idealExchangeInputNumber x, M⟩) (grandOccupationZeroModeEquiv.symm x).2 :=
  boundedFormOfKineticDiagonal_wave _ _ _ _

/-- Original physical spectral label and the independent ideal occupations of all charts. -/
abbrev ManyChartIdealInputLabel {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (C : Type*) :=
  s.Index × (C → Ideal)

variable {C : Type*} [Fintype C] {b : Box} {v : Interaction}

def manyChartIdealInputNumberBySpecies (z : C → Ideal) : Option C → ℕ
  | none => b.particles
  | some c => idealExchangeInputNumber (z c)

/-- The independent weighted Gibbs input has exactly the canonical Gibbs coefficient in each factor. -/
def manyChartIdealInputWeight (s : SectorSpectralTrial b v) (M : SideLength) (β u : ℝ)
    (j : ManyChartIdealInputLabel s C) : ℝ :=
  s.weight j.1 * ∏ c : C, displacedThermalWeight M β u (j.2 c)

theorem manyChartIdealInputWeight_nonneg (s : SectorSpectralTrial b v) (M : SideLength) (β u : ℝ)
    (j : ManyChartIdealInputLabel s C) : 0 ≤ manyChartIdealInputWeight s M β u j :=
  mul_nonneg (s.weight_nonneg j.1) (Finset.prod_nonneg (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le))

set_option maxHeartbeats 800000 in
theorem manyChartIdealInputWeight_hasSum (s : SectorSpectralTrial b v) (M : SideLength) {β u : ℝ}
    (hβ : 0 < β) (hu : 0 < u) : HasSum (manyChartIdealInputWeight (C := C) s M β u) 1 := by
  let W (z : C → Ideal) := ∏ c, displacedThermalWeight M β u (z c)
  have hW : HasSum W 1 := hasSum_exchangeFillingFiniteProductWeight (I := fun _ : C ↦ Ideal)
    (fun _ ↦ displacedThermalWeight M β u) (fun _ x ↦ (displacedThermalWeight_pos M β u x).le)
    (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
  change HasSum (fun j : s.Index × (C → Ideal) ↦ s.weight j.1 * W j.2) 1
  exact localExchangeInputWeight_hasSum (p := s.weight) (q := W) s.weight_nonneg
    (fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le)) s.weight_sum hW

/-- All pure factors of the actual input are normalized canonical waves. -/
def manyChartIdealInputJet (s : SectorSpectralTrial b v) (M : SideLength) (w : BoundedRepulsion)
    (j : ManyChartIdealInputLabel s C) : ∀ t, Jet (inputSpeciesBox b.side M (manyChartIdealInputNumberBySpecies (b := b) j.2) t)
  | none => hilbertJetEquiv b (s.state j.1).val
  | some c => hilbertJetEquiv ⟨idealExchangeInputNumber (j.2 c), M⟩ (manyChartIdealInputForm M w (j.2 c)).val

def manyChartIdealInputInteraction (v : Interaction) (w : BoundedRepulsion) : Option C → Interaction
  | none => v
  | some _ => .bounded w

omit [Fintype C] in
theorem manyChartIdealInputJet_mem_formDomain (s : SectorSpectralTrial b v) (M : SideLength) (w : BoundedRepulsion)
    (j : ManyChartIdealInputLabel s C) (t : Option C) :
    manyChartIdealInputJet s M w j t ∈ formDomain (inputSpeciesBox b.side M (manyChartIdealInputNumberBySpecies (b := b) j.2) t)
      (manyChartIdealInputInteraction v w t) := by
  cases t with
  | none => exact (mem_hilbertFormDomain b v _).mp (s.state j.1).property
  | some c => exact (mem_hilbertFormDomain _ _ _).mp (manyChartIdealInputForm M w (j.2 c)).property

omit [Fintype C] in
theorem manyChartIdealInputJet_isBosonic (s : SectorSpectralTrial b v) (M : SideLength) (w : BoundedRepulsion)
    (j : ManyChartIdealInputLabel s C) (t : Option C) :
    IsBosonic (inputSpeciesBox b.side M (manyChartIdealInputNumberBySpecies (b := b) j.2) t)
      (manyChartIdealInputJet s M w j t).1 := (manyChartIdealInputJet_mem_formDomain s M w j t).2

omit [Fintype C] in
theorem norm_manyChartIdealInputJet_wave (s : SectorSpectralTrial b v) (M : SideLength) (w : BoundedRepulsion)
    (j : ManyChartIdealInputLabel s C) (t : Option C) : ‖(manyChartIdealInputJet s M w j t).1‖ = 1 := by
  cases t with
  | none => exact s.orthonormal_state.norm_eq_one j.1
  | some c =>
      change ‖(formEmbedding _ (.bounded w) (manyChartIdealInputForm M w (j.2 c))).val‖ = 1
      rw [manyChartIdealInputForm_wave]
      exact (occupationBasis ⟨idealExchangeInputNumber (j.2 c), M⟩).orthonormal.norm_eq_one _

end
end BoseEinstein
