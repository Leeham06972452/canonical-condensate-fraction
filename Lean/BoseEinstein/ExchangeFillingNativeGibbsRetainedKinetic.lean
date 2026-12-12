import BoseEinstein.ExchangeFillingNativeSymmetricGibbsCore
import BoseEinstein.HardSphereStepComparison

/-! Retained spectral kinetic energy of the actual exchanged Gibbs product. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section

open private measurePreserving_waveRelabel from BoseEinstein.ExchangeFillingCoordinateRotationWave

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (b c : Box)

local notation "InPoint" => Torus b.side ⊕ Torus c.side
local notation "Point" => ExchangeFillingChartPoint b.side c.side c.side
local notation "Tori" => exchangeFillingOutputTorus b.side c.side
local notation "SpeciesVolume" => exchangeFillingOutputSpeciesVolume b.side c.side
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume b.side c.side)
  (volume : Measure (Torus c.side))

set_option maxHeartbeats 2500000 in
/-- The actual exchanged product of two physical form inputs has a
finite retained kinetic spectral diagonal in every occupation sector.
One equivariant native derivative limit controls all of these diagonals,
with the exact two input kinetic forms and angular charges as its budget. -/
theorem exists_exchangeFillingNativeGibbsRetainedKinetic {H δ : ℝ}
    (hL : H ≤ b.side.val) (hM : H ≤ c.side.val) (hδ : 0 < δ)
    (o : Torus b.side) (p : Torus c.side)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {m : ℕ} (hCount : b.particles + c.particles = m + 1)
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ) (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hEqv : ∀ (σ : Equiv.Perm (Fin (m + 1))) x a, θ a (x ∘ σ) = θ (σ a) x)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (Cs Cr : Fin (m + 1) × Fin 3 → ℝ) (hCs : ∀ q, 0 ≤ Cs q) (hCr : ∀ q, 0 ≤ Cr q)
    (hs : ∀ q x, (∑ a, exchangeFillingInputDirectionalDerivative q.1 q.2 (θ a) x ^ 2) ≤ Cs q)
    (hr : ∀ q z, z ∈ localHalfOpenCube 0 H → fderiv ℝ φ z (Pi.single q.2 1) ^ 2 ≤ Cr q)
    {v w : Interaction} {u : Jet b} {z : Jet c} (hu : u ∈ formDomain b v) (hz : z ∈ formDomain c w) :
    let ν := Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume b.side c.side
    let μ := Measure.pi fun _ : Fin (m + 1) ↦ pointVolume
    let T := exchangeFillingNativeJointRotation o p hL hM θ (hθ.measurable o p) hPhysical φ
      hφ.continuous.measurable (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) (List.finRange (m + 1))
    let X := exchangeFillingNativeProductJetAt b c hCount u z
    ∃ (e : Fin (m + 1) × Fin 3 → Lp ℂ 2 μ)
      (hBos : ∀ σ : Equiv.Perm (Fin (m + 1)), ∀ᵐ x ∂μ, T X.1 (x ∘ σ) = T X.1 x),
      (∀ (σ : Equiv.Perm (Fin (m + 1))) (q : Fin (m + 1) × Fin 3), ∀ᵐ x ∂μ,
        e q (x ∘ σ) = e (σ q.1, q.2) x) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ q, ‖u.2 q‖ ^ 2) * ‖z.1‖ ^ 2 + ‖u.1‖ ^ 2 * (∑ q, ‖z.2 q‖ ^ 2) +
        (∑ q : Fin (m + 1) × Fin 3,
          ∫ x, exchangeFillingNativeJointAngularWeight o p H φ q.1 q.2 θ x * ‖X.1 x‖ ^ 2 ∂ν) ∧
      ∀ (k : ExchangeOccupations (Option Bool) (Fintype.card (Fin (m + 1)))) {I J : Type*}
        [Countable I] [Countable J] (_A : HilbertBasis I ℂ (ConfigurationL2 ⟨k.val (some true), c.side⟩))
        (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure SpeciesVolume k.val (some true)))),
        let a : Box := ⟨k.val (some true), c.side⟩
        let W := exchangeSectorArmWave SpeciesVolume k.val (some true)
          (exchangeFillingNativeBosonicReblock b.side c.side (T X.1) hBos k).val
        ∃ K : ℝ, HasSum (fun n : Occupation a.particles ↦ occupationKineticEnergy c.side n *
          (localExchangeOutputMarginal B W (localExchangeRankOne ((occupationBasis a) n).val)).re) K ∧
          K ≤ ∑ q : Direction a, ‖exchangeFillingNativeReblockedDerivative b.side c.side e k (⟨some true, q.1⟩, q.2)‖ ^ 2 := by
  intro ν μ T X
  obtain ⟨U, hU, hNum, hUSym, hT⟩ := exists_exchangeFillingNativeSymmetricProductJet_sequence b c hCount o p hu hz
  let hLp (n : ℕ) := memLp_exchangeFillingInputSmooth o p (hU n)
  have hIn : Tendsto (fun n ↦ (hLp n).1.toLp (U n)) atTop (𝓝 X.1) := (continuous_fst.tendsto X).comp hT
  have hDir (q : Fin (m + 1) × Fin 3) : Tendsto (fun n ↦ ((hLp n).2 q.1 q.2).toLp
      (exchangeFillingInputDirectionalDerivative q.1 q.2 (U n))) atTop (𝓝 (X.2 q)) :=
    (((continuous_apply q).comp continuous_snd).tendsto X).comp hT
  let order := List.finRange (m + 1)
  have hOrder : order.Nodup := List.nodup_finRange _
  have hAll (a : Fin (m + 1)) : a ∈ order := List.mem_finRange a
  obtain ⟨e, hGraph, _⟩ := exists_tendsto_exchangeFillingNativeJointJet o p hL hM hδ hφ hSupport θ hθ
    hPhysical b.particles order hOrder hAll Cs Cr hCs hCr hs hr U hU hNum X.1 X.2 hIn hDir
  let V (n : ℕ) := exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ (U n))
  let hV (n : ℕ) := exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
    (exchangeFillingNativeRoutingValue_smooth o p hθ (hU n))
  let W (n : ℕ) := T ((hLp n).1.toLp (U n))
  let D (n : ℕ) (q : Fin (m + 1) × Fin 3) :=
    (memLp_exchangeFillingDirectionalDerivative o p (hV n) q.1 q.2).toLp
      (exchangeFillingDirectionalDerivative q.1 q.2 (V n))
  have hG : Tendsto (fun n ↦ (W n, D n)) atTop (𝓝 (T X.1, e)) := hGraph
  have hD (q : Fin (m + 1) × Fin 3) : Tendsto (fun n ↦ D n q) atTop (𝓝 (e q)) :=
    (((continuous_apply q).comp continuous_snd).tendsto (T X.1, e)).comp hG
  have hWL : Tendsto W atTop (𝓝 (T X.1)) := (continuous_fst.tendsto (T X.1, e)).comp hG
  have hRep (n : ℕ) : W n =ᵐ[μ] V n :=
    exchangeFillingNativeJointRotation_ae o p hL hM θ (hθ.measurable o p) hPhysical φ hφ.continuous.measurable
      (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order ((hLp n).1.toLp (U n)) (U n) (hLp n).1.coeFn_toLp
  have hVSym (n : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → Point) : V n (x ∘ σ) = V n x :=
    exchangeFillingPointwiseNativeJointRotation_symmetric o p H φ order (exchangeFillingFinRange_perm (m + 1))
      θ hEqv (U n) (hUSym n) σ x
  let _ : IsFiniteMeasure pointVolume := by unfold exchangeFillingWithSpectatorMeasure localExchangeSumVolume; infer_instance
  have hWSym (n : ℕ) (σ : Equiv.Perm (Fin (m + 1))) : ∀ᵐ x ∂μ, W n (x ∘ σ) = W n x := by
    filter_upwards [hRep n, (measurePreserving_waveRelabel (μ := pointVolume) σ).quasiMeasurePreserving.ae (hRep n)]
      with x hx hσ
    exact hσ.trans ((hVSym n σ x).trans hx.symm)
  have hBos : ∀ σ : Equiv.Perm (Fin (m + 1)), ∀ᵐ x ∂μ, T X.1 (x ∘ σ) = T X.1 x := by
    intro σ
    exact exchangeFillingNativeDerivativeLimit_equivariant (fun n _ ↦ W n) (fun _ ↦ T X.1)
      (fun _ ↦ hWL) (fun n p _ ↦ hWSym n p) σ (0, 0)
  have heSym : ∀ (σ : Equiv.Perm (Fin (m + 1))) (q : Fin (m + 1) × Fin 3), ∀ᵐ x ∂μ,
      e q (x ∘ σ) = e (σ q.1, q.2) x := by
    apply exchangeFillingNativeDerivativeLimit_equivariant D e hD
    intro n σ q
    have hAC (r : Fin (m + 1) × Fin 3) : D n r =ᵐ[μ] exchangeFillingDirectionalDerivative r.1 r.2 (V n) :=
      (memLp_exchangeFillingDirectionalDerivative o p (hV n) r.1 r.2).coeFn_toLp
    filter_upwards [hAC (σ q.1, q.2), (measurePreserving_waveRelabel (μ := pointVolume) σ).quasiMeasurePreserving.ae (hAC q)]
      with x h₁ h₂
    exact h₂.trans ((exchangeFillingDirectionalDerivative_symmetric (V n) (hVSym n) σ q.1 q.2 x).trans h₁.symm)
  have hCost (q : Fin (m + 1) × Fin 3) : ‖e q‖ ^ 2 = ‖X.2 q‖ ^ 2 +
      ∫ x, exchangeFillingNativeJointAngularWeight o p H φ q.1 q.2 θ x * ‖X.1 x‖ ^ 2 ∂ν :=
    norm_sq_exchangeFillingNativeJointDerivativeLimit_eq o p hL hM hδ hφ hSupport q.1 q.2 θ hθ hPhysical
      b.particles order hOrder (hAll q.1) (hCr q) (hs q) (hr q) U hU hNum X.1 (X.2 q) (e q) hIn (hDir q) (hD q)
  refine ⟨e, hBos, heSym, ?_, ?_⟩
  · simp_rw [hCost, Finset.sum_add_distrib]
    rw [sum_norm_sq_exchangeFillingNativeProductJetAt b c hCount hu hz]
  · intro k I J _ _ A B
    let w₀ := boundedStepRepulsion 1 1 zero_lt_one zero_lt_one
    exact exists_hasSum_exchangeFillingNativeRetainedArm_kinetic_limit b.side c.side o p k w₀ A B
      V hV W (T X.1) hWL hWSym hBos hRep e hD
      (fun n ↦ exchangeFillingNativeBoundedRetainedSmoothTest b.side c.side o p (hV n) k w₀)
      (fun _ _ _ ↦ rfl)
      (fun n y σ X ↦ exchangeFillingNativeRetainedArmValue_symmetric b.side c.side (hVSym n) k y σ X)

end
end BoseEinstein
