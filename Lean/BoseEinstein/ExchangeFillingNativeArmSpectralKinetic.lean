import BoseEinstein.ExchangeFillingNativeArmWave
import BoseEinstein.ExchangeFillingBoundedColumnWave

/-! Actual retained occupation marginal kinetic diagonal on the smooth exchange core. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate
noncomputable section

open private exchangeOccupationRepresentative exchangeOccupationRepresentative_spec
  from BoseEinstein.ExchangeFillingFockReblockingWave
open private measurePreserving_exchangeFillingNativeOfTagged_pi from BoseEinstein.ExchangeFillingNativeOccupationWave
open private exchangeAssignment_quasiMeasurePreserving from BoseEinstein.ExchangeFillingSpeciesDisintegrationWave
open private exchangeFillingOutputTag exchangeFillingOutputLift exchangeFillingOutputProject_lift
  from BoseEinstein.ExchangeFillingNativeDerivativeLp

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

private theorem exists_bound_exchangeFillingChartSmooth (o : Torus L) (p : Torus M)
    {V : (ι → Point) → ℂ} (hV : ExchangeFillingChartSmooth o p p V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖V x‖ ≤ C := by
  let s (x : ι → Point) := fun i ↦ exchangeFillingOutputTag (x i)
  let X (x : ι → Point) := fun i ↦ exchangeFillingOutputLift o p (x i)
  let A : Set (ι → Fin 3 → ℝ) := Icc 0 (fun _ _ ↦ max L.val M.val)
  have hA : IsCompact A := isCompact_Icc
  have hPos (x : Point) (j : Fin 3) : exchangeFillingOutputLift o p x j ∈ Icc 0 (max L.val M.val) := by
    cases x with
    | inl x =>
      cases x with
      | inl x =>
        have h := liftedCoordinate_mem_Ico L ((x - o) j)
        exact ⟨h.1, h.2.le.trans (le_max_left _ _)⟩
      | inr x =>
        have h := liftedCoordinate_mem_Ico M ((x - p) j)
        exact ⟨h.1, h.2.le.trans (le_max_right _ _)⟩
    | inr x =>
      have h := liftedCoordinate_mem_Ico M ((x - p) j)
      exact ⟨h.1, h.2.le.trans (le_max_right _ _)⟩
  choose C hC using fun d : ι → Option Bool ↦ hA.exists_bound_of_continuousOn (hV d).continuous.continuousOn
  refine ⟨∑ d, max 0 (C d), Finset.sum_nonneg (fun d _ ↦ le_max_left _ _), fun x ↦ ?_⟩
  have hx : X x ∈ A := ⟨fun i j ↦ (hPos (x i) j).1, fun i j ↦ (hPos (x i) j).2⟩
  have h := hC (s x) (X x) hx
  have he : (fun i ↦ exchangeFillingChartProject o p p (s x i) (X x i)) = x :=
    funext fun i ↦ exchangeFillingOutputProject_lift o p (x i)
  rw [he] at h
  exact h.trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun d _ ↦ le_max_left 0 (C d)) (Finset.mem_univ (s x))))

set_option maxHeartbeats 1700000 in
/-- For actual smooth retained slices, the free kinetic spectral
diagonal of the retained marginal is the retained part of the normalized
native output derivative energy. This is the diagonal used to recover
the physical form-domain spectator columns. -/
theorem hasSum_exchangeFillingNativeRetainedArm_kinetic {I J : Type*} [Countable I] [Countable J]
    (o : Torus L) (p : Torus M) {V : (ι → Point) → ℂ} (hV : ExchangeFillingChartSmooth o p p V)
    (u : NativeWave) (hu : ∀ σ : Equiv.Perm ι, ∀ᵐ x ∂nativeVolume, u (x ∘ σ) = u x) (hRep : u =ᵐ[nativeVolume] V)
    (k : Occupations) (w : BoundedRepulsion)
    (A : HilbertBasis I ℂ (ConfigurationL2 ⟨k.val (some true), M⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure SpeciesVolume k.val (some true))))
    (g : ExchangeSectorSpectators (X := Tori) k.val (some true) → SmoothTest ⟨k.val (some true), M⟩ (.bounded w))
    (hG : ∀ X y, (g y).toFun X = exchangeFillingNativeReblockedArmValue L M V k (some true) (X, y))
    (hSym : ∀ y (σ : Equiv.Perm (Fin (k.val (some true)))) X,
      (g y).toFun (relabelConfiguration ⟨k.val (some true), M⟩ σ X) = (g y).toFun X) :
    let b : Box := ⟨k.val (some true), M⟩
    let D := fun q : ι × Fin 3 ↦ (memLp_exchangeFillingDirectionalDerivative o p hV q.1 q.2).toLp
      (exchangeFillingDirectionalDerivative q.1 q.2 V)
    let W := exchangeSectorArmWave SpeciesVolume k.val (some true) (exchangeFillingNativeBosonicReblock L M u hu k).val
    HasSum (fun n : Occupation b.particles ↦ occupationKineticEnergy M n *
      (localExchangeOutputMarginal B W (localExchangeRankOne ((occupationBasis b) n).val)).re)
      (∑ q : Direction b, ‖exchangeFillingNativeReblockedDerivative L M D k (⟨some true, q.1⟩, q.2)‖ ^ 2) := by
  intro b D W
  let Y := ExchangeSectorSpectators (X := Tori) k.val (some true)
  let ν : Measure Y := exchangeSectorSpectatorMeasure SpeciesVolume k.val (some true)
  let μ := (volume : Measure (Configuration b))
  let _ : IsFiniteMeasure ν := by dsimp only [ν, Y]; infer_instance
  let _ : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  let F : Configuration b × Y → ℂ := exchangeFillingNativeReblockedArmValue L M V k (some true)
  let a := exchangeOccupationRepresentative k
  let ha := exchangeOccupationRepresentative_spec k
  let E := exchangeSectorArmSplit (X := Tori) k.val (some true)
  let Q := measurePreserving_exchangeFillingNativeOfTagged_pi (ι := ι) L M
  let R := exchangeAssignment_quasiMeasurePreserving SpeciesVolume a
  let P := measurePreserving_exchangeJoinSector SpeciesVolume a k ha
  let r := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
  have hNativeV : Measurable V := measurable_exchangeFillingChartFunction o p (fun s ↦ (hV s).continuous.measurable)
  have hF : Measurable F := measurable_const.mul
    (hNativeV.comp (Q.measurable.comp (R.measurable.comp (P.measurable.comp E.symm.measurable))))
  obtain ⟨C, hC, hBound⟩ := exists_bound_exchangeFillingChartSmooth L M o p hV
  have hFBound (z : Configuration b × ExchangeSectorSpectators (X := Tori) k.val (some true)) : ‖F z‖ ≤ r * C := by
    change ‖(r : ℂ) * V (exchangeFillingNativeAssignmentEmbed L M a (exchangeJoinSector a k ha (E.symm z)))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hBound _) (Real.sqrt_nonneg _)
  let hFLp : MemLp F 2 (μ.prod ν) :=
    MemLp.of_bound hF.aestronglyMeasurable (r * C) (Eventually.of_forall hFBound)
  have hWave : hFLp.toLp F = W := Lp.ext
    (hFLp.coeFn_toLp.trans (exchangeFillingNativeBosonicReblock_armWave_ae L M u hu hRep k (some true)).symm)
  obtain ⟨hInt, hI⟩ := exchangeFillingNativeRetainedArmSmoothSlice_kinetic L M o p hV k g hG
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  let P₀ (n : Occupation b.particles) := ((occupationBasis b) n).val
  have hSlice (y : Y) : HasSum
      (fun n : Occupation b.particles ↦ occupationKineticEnergy b.side n *
        ‖cutSliceCoefficient μ F (P₀ n) y‖ ^ 2) (∑ d, ‖(g y).jet.2 d‖ ^ 2) := by
    let f := (g y).toBosonicFormTrial (hSym y)
    have hJet : hilbertJetEquiv b f.val = (g y).jet := (hilbertJetEquiv b).apply_symm_apply _
    have hW : (formEmbedding b (.bounded w) f).val = (g y).jet.1 := congrArg Prod.fst hJet
    have hCoef (n : Occupation b.particles) :
        (occupationBasis b).repr (formEmbedding b (.bounded w) f) n = cutSliceCoefficient μ F (P₀ n) y := by
      rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, hW, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(g y).memLp.coeFn_toLp] with X hX
      change (g y).jet.1 X = (g y).toFun X at hX
      change ⟪P₀ n X, (g y).jet.1 X⟫_ℂ = conj (P₀ n X) * F (X, y)
      rw [hX, hG, RCLike.inner_apply, mul_comm]
      rfl
    simpa only [hCoef, hJet] using formEmbedding_kinetic_hasSum b (.bounded w) f
  have h := hasSum_localExchangeOutputMarginal_energy (μ := μ) (ν := ν) A B P₀ (occupationKineticEnergy b.side)
    (occupationKineticEnergy_nonneg b.side) hF hFBound hInt hSlice
  change HasSum (fun n ↦ occupationKineticEnergy M n *
    (localExchangeOutputMarginal B (hFLp.toLp F) (localExchangeRankOne (P₀ n))).re)
    (∫ y, ∑ d, ‖(g y).jet.2 d‖ ^ 2 ∂ν) at h
  rw [hWave, hI] at h
  exact h

end
end BoseEinstein
