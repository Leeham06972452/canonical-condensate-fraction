import BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
import BoseEinstein.ExchangeFillingManyChartVacuumSpectrum
import BoseEinstein.ExchangeFillingNativeManyChartLowerOccupations

/-! The actual simultaneous exchange applied to the full independent Gibbs spectrum. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory
open scoped BigOperators Classical ENNReal InnerProductSpace
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "SpeciesVolume" => outputSpeciesVolume L M (C := C)
local notation "SourceIndex[" n "]" => NativeGibbsTotalIndex L M v input n

/-- The simultaneous exchange of the true independent Gibbs product in
every total-number sector, with the exact empty-sector action. -/
def nativeGibbsOutputOccupations
    (angle : ∀ m : ℕ, Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ)
    (hAngle : ∀ m a, Measurable (angle m a))
    (hZero : ∀ m x a t, x a = Sum.inl t → angle m a x = 0)
    (hPerm : ∀ m (σ : Equiv.Perm (Fin (m + 1))) x a, angle m a (x ∘ σ) = angle m (σ a) x)
    (n : ℕ) (x : SourceIndex[n]) :
    ExchangeOccupationHilbertSum (I := Fin n) SpeciesVolume := by
  cases n with
  | zero => exact manyChartVacuumOccupations L M (nativeGibbsTotalWave L M v input 0 x)
  | succ m =>
    let E := nativeGibbsLabelEquiv (m + 1) x.1
    let V := nativeGibbsSectorJet L M v input x.1.val x.2
    let U := symmetricProductInputRepresentative L M x.1.val E V
    exact F.jointOccupations (angle m) (hAngle m) (hZero m) (hPerm m)
      (nativeGibbsTotalWave L M v input (m + 1) x) U
      (measurable_symmetricProductInputRepresentative L M x.1.val E V)
      (symmetricProductInputRepresentative_ae L M x.1.val E V)
      (symmetricProductInputRepresentative_symmetric L M x.1.val E V)

set_option maxHeartbeats 1200000 in
theorem inner_nativeGibbsOutputOccupations
    (angle : ∀ m : ℕ, Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ)
    (hAngle : ∀ m a, Measurable (angle m a))
    (hZero : ∀ m x a t, x a = Sum.inl t → angle m a x = 0)
    (hPerm : ∀ m (σ : Equiv.Perm (Fin (m + 1))) x a, angle m a (x ∘ σ) = angle m (σ a) x)
    (n : ℕ) (x y : SourceIndex[n]) :
    ⟪F.nativeGibbsOutputOccupations v input angle hAngle hZero hPerm n x,
      F.nativeGibbsOutputOccupations v input angle hAngle hZero hPerm n y⟫_ℂ =
      ⟪nativeGibbsTotalWave L M v input n x, nativeGibbsTotalWave L M v input n y⟫_ℂ := by
  cases n with
  | zero => exact inner_manyChartVacuumOccupations L M _ _
  | succ m =>
    simp only [nativeGibbsOutputOccupations]
    apply inner_jointOccupations

/-- The actual physical exchange of every vector in the original independent Gibbs product. -/
def nativeGibbsExchangeWave
    (angle : ∀ m : ℕ, Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ)
    (hAngle : ∀ m a, Measurable (angle m a))
    (hZero : ∀ m x a t, x a = Sum.inl t → angle m a x = 0)
    (hPerm : ∀ m (σ : Equiv.Perm (Fin (m + 1))) x a, angle m a (x ∘ σ) = angle m (σ a) x)
    (x : ∀ s, (input s).FullSpectralIndex) : ExchangeFillingOccupationAmbient SpeciesVolume :=
  exchangeFillingOccupationSpectralWave SpeciesVolume
    (F.nativeGibbsOutputOccupations v input angle hAngle hZero hPerm) (nativeGibbsTotalIndexEquiv L M v input x)

set_option maxHeartbeats 1100000 in
/-- All Gibbs vectors remain orthonormal under the actual simultaneous exchange. -/
theorem orthonormal_nativeGibbsExchangeWave
    (angle : ∀ m : ℕ, Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ)
    (hAngle : ∀ m a, Measurable (angle m a))
    (hZero : ∀ m x a t, x a = Sum.inl t → angle m a x = 0)
    (hPerm : ∀ m (σ : Equiv.Perm (Fin (m + 1))) x a, angle m a (x ∘ σ) = angle m (σ a) x) :
    Orthonormal ℂ (F.nativeGibbsExchangeWave v input angle hAngle hZero hPerm) := by
  have h (n : ℕ) : Orthonormal ℂ (F.nativeGibbsOutputOccupations v input angle hAngle hZero hPerm n) := by
    apply orthonormal_iff_ite.mpr
    intro x y
    rw [F.inner_nativeGibbsOutputOccupations]
    exact (orthonormal_iff_ite.mp (orthonormal_nativeGibbsTotalWave L M v input n)) x y
  exact (orthonormal_exchangeFillingOccupationSpectralWave SpeciesVolume _ h).comp _
    (nativeGibbsTotalIndexEquiv L M v input).injective

/-- The true mixed-spectrum upper exchange on the original product index. -/
def nativeGibbsUpperExchangeWave (K r : ℝ) : (∀ s, (input s).FullSpectralIndex) →
    ExchangeFillingOccupationAmbient SpeciesVolume :=
  F.nativeGibbsExchangeWave v input (fun _ ↦ F.upperScreenAngle K r)
    (fun _ ↦ F.measurable_upperScreenAngle K r) (fun _ ↦ F.upperScreenAngle_physical_zero K r)
    (fun _ ↦ F.upperScreenAngle_relabel K r)

/-- The true mixed-spectrum lower exchange on the original product index. -/
def nativeGibbsLowerExchangeWave (H K r : ℝ) : (∀ s, (input s).FullSpectralIndex) →
    ExchangeFillingOccupationAmbient SpeciesVolume :=
  F.nativeGibbsExchangeWave v input (fun _ ↦ F.lowerScreenAngle H K r)
    (fun _ ↦ F.measurable_lowerScreenAngle H K r) (fun _ ↦ F.lowerScreenAngle_physical_zero H K r)
    (fun _ ↦ F.lowerScreenAngle_relabel H K r)

theorem orthonormal_nativeGibbsUpperExchangeWave (K r : ℝ) :
    Orthonormal ℂ (F.nativeGibbsUpperExchangeWave v input K r) :=
  F.orthonormal_nativeGibbsExchangeWave v input _ _ _ _

theorem orthonormal_nativeGibbsLowerExchangeWave (H K r : ℝ) :
    Orthonormal ℂ (F.nativeGibbsLowerExchangeWave v input H K r) :=
  F.orthonormal_nativeGibbsExchangeWave v input _ _ _ _

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
