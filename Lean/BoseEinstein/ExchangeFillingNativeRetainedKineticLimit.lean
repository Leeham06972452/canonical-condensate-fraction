import BoseEinstein.ExchangeFillingNativeArmSpectralKinetic
import BoseEinstein.ExchangeFillingMarginalFormClosure

/-! The retained kinetic diagonal of the actual closed native occupation output. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section

open private exchangeFibresFin exchangeOccupationRepresentative exchangeOccupationRepresentative_spec
  from BoseEinstein.ExchangeFillingFockReblockingWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L M : SideLength)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "Tori" => exchangeFillingOutputTorus L M
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume L M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "nativeVolume" => Measure.pi fun _ : ι ↦ pointVolume
local notation "NativeWave" => Lp ℂ 2 nativeVolume
local notation "Occupations" => ExchangeOccupations (Option Bool) (Fintype.card ι)

set_option maxHeartbeats 2100000 in
/-- A strong native graph limit of actual smooth exchange outputs gives
the finite retained kinetic diagonal of that same occupation marginal.
The spectral energy is bounded by the retained share of the reblocked
native kinetic form. -/
theorem exists_hasSum_exchangeFillingNativeRetainedArm_kinetic_limit {I J : Type*}
    [Countable I] [Countable J] (o : Torus L) (p : Torus M) (k : Occupations) (w : BoundedRepulsion)
    (A : HilbertBasis I ℂ (ConfigurationL2 ⟨k.val (some true), M⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure SpeciesVolume k.val (some true))))
    (V : ℕ → (ι → Point) → ℂ) (hV : ∀ n, ExchangeFillingChartSmooth o p p (V n))
    (u : ℕ → NativeWave) (U : NativeWave) (hu : Tendsto u atTop (𝓝 U))
    (hSym : ∀ n (σ : Equiv.Perm ι), ∀ᵐ x ∂nativeVolume, u n (x ∘ σ) = u n x)
    (hSymU : ∀ (σ : Equiv.Perm ι), ∀ᵐ x ∂nativeVolume, U (x ∘ σ) = U x)
    (hRep : ∀ n, u n =ᵐ[nativeVolume] V n)
    (e : ι × Fin 3 → NativeWave)
    (hD : ∀ q, Tendsto (fun n ↦ (memLp_exchangeFillingDirectionalDerivative o p (hV n) q.1 q.2).toLp
      (exchangeFillingDirectionalDerivative q.1 q.2 (V n))) atTop (𝓝 (e q)))
    (g : ℕ → ExchangeSectorSpectators (X := Tori) k.val (some true) → SmoothTest ⟨k.val (some true), M⟩ (.bounded w))
    (hG : ∀ n X y, (g n y).toFun X = exchangeFillingNativeReblockedArmValue L M (V n) k (some true) (X, y))
    (hSymG : ∀ n y (σ : Equiv.Perm (Fin (k.val (some true)))) X,
      (g n y).toFun (relabelConfiguration ⟨k.val (some true), M⟩ σ X) = (g n y).toFun X) :
    let b : Box := ⟨k.val (some true), M⟩
    let W := exchangeSectorArmWave SpeciesVolume k.val (some true) (exchangeFillingNativeBosonicReblock L M U hSymU k).val
    ∃ K : ℝ, HasSum (fun n : Occupation b.particles ↦ occupationKineticEnergy M n *
       (localExchangeOutputMarginal B W (localExchangeRankOne ((occupationBasis b) n).val)).re) K ∧
        K ≤ ∑ q : Direction b, ‖exchangeFillingNativeReblockedDerivative L M e k (⟨some true, q.1⟩, q.2)‖ ^ 2 := by
  intro b W
  let Wn (n : ℕ) := exchangeSectorArmWave SpeciesVolume k.val (some true)
    (exchangeFillingNativeBosonicReblock L M (u n) (hSym n) k).val
  let D (n : ℕ) (q : ι × Fin 3) := (memLp_exchangeFillingDirectionalDerivative o p (hV n) q.1 q.2).toLp
    (exchangeFillingDirectionalDerivative q.1 q.2 (V n))
  let P := exchangeFillingNativeReblockedArmCLM L M k (some true)
  have hWn : Tendsto Wn atTop (𝓝 W) := by
    have hEq (n : ℕ) : P (u n) = Wn n :=
      exchangeFillingNativeReblockedArmCLM_apply_bosonic L M (u n) (hSym n) k (some true)
    have hU : P U = W := exchangeFillingNativeReblockedArmCLM_apply_bosonic L M U hSymU k (some true)
    rw [← hU]
    exact ((P.continuous.tendsto U).comp hu).congr hEq
  have hE (q : Direction b) : Tendsto (fun n ↦ exchangeFillingNativeReblockedDerivative L M (D n) k (⟨some true, q.1⟩, q.2))
      atTop (𝓝 (exchangeFillingNativeReblockedDerivative L M e k (⟨some true, q.1⟩, q.2))) := by
    let a := exchangeOccupationRepresentative k
    let ha := exchangeOccupationRepresentative_spec k
    let G := exchangeFillingNativeGroupAssignment L M a k ha
    let Q := (exchangeFibresFin a k ha ⟨some true, q.1⟩, q.2)
    exact ((G.continuous.tendsto (e Q)).comp (hD Q)).const_smul
      (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)))
  let ν := exchangeSectorSpectatorMeasure SpeciesVolume k.val (some true)
  let μ := (volume : Measure (Configuration b))
  let _ : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let _ : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  exact exists_hasSum_localExchangeOutputMarginal_energy_of_tendsto (μ := μ) (ν := ν) A B
    (fun n : Occupation b.particles ↦ ((occupationBasis b) n).val)
    (occupationKineticEnergy M) (occupationKineticEnergy_nonneg M) Wn W hWn
    (tendsto_finsetSum Finset.univ fun q _ ↦ (hE q).norm.pow 2)
    (fun n ↦ ⟨_, hasSum_exchangeFillingNativeRetainedArm_kinetic L M o p (hV n) (u n) (hSym n)
      (hRep n) k w A B (g n) (hG n) (hSymG n), le_rfl⟩)

end
end BoseEinstein
