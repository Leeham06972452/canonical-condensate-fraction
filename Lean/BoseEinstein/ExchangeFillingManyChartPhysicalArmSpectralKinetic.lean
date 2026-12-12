import BoseEinstein.ExchangeFillingManyChartPhysicalArmKinetic
import BoseEinstein.ExchangeFillingNativeArmSpectralKinetic
import BoseEinstein.ExchangeFillingMarginalFormClosure

/-! Kinetic spectral diagonals of actual physical occupation arms. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate ENNReal InnerProductSpace Topology
noncomputable section

variable {C : Type} [Fintype C] [MeasurableSpace C] {L M : SideLength} {m : ℕ}
local notation "I" => Fin (m + 1)
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "η" => fun s : S ↦ (volume : Measure (Tori s))
local notation "nativeVolume" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "nativeWave" => Lp ℂ 2 nativeVolume
local notation "B[" k "," s "]" => Box.mk ((Subtype.val k) s) (outputSpeciesSide L M s)

set_option maxHeartbeats 1400000 in
/-- The smooth occupation-arm spectral kinetic diagonal is exactly the
selected share of the true projected gradient norm. -/
theorem hasSum_physicalGroupedArm_kinetic {J : Type*}
    (k : Occ) (s : S) {v : Interaction}
    (A : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k.val s)))
    (V : (I → Point) → ℂ) (hV : Measurable V) {M₀ : ℝ} (hBound : ∀ x, ‖V x‖ ≤ M₀)
    (u : nativeWave) (hRep : u =ᵐ[nativeVolume] V)
    (g : ExchangeSectorSpectators (X := Tori) k.val s → SmoothTest B[k,s] v)
    (hG : ∀ x y, (g y).toFun x = physicalGroupedArmValue k s V (x, y))
    (hSym : ∀ y (σ : Equiv.Perm (Fin (k.val s))) x, (g y).toFun (relabelConfiguration B[k,s] σ x) = (g y).toFun x)
    (e : I × Fin 3 → nativeWave) (hE : ∀ q : I × Fin 3, e q =ᵐ[nativeVolume] directionalDerivative q.1 q.2 V) :
    HasSum (fun n : Occupation (k.val s) ↦ occupationKineticEnergy (outputSpeciesSide L M s) n *
      (localExchangeOutputMarginal A (physicalGroupedArmWave k s u)
        (localExchangeRankOne ((occupationBasis B[k,s]) n).val)).re)
      (∑ q : Direction B[k,s], ‖physicalGroupedArmWave k s (e (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2))‖ ^ 2) := by
  let b := B[k,s]
  let Y := ExchangeSectorSpectators (X := Tori) k.val s
  let ν : Measure Y := exchangeSectorSpectatorMeasure η k.val s
  let μ := (volume : Measure (Configuration b))
  let _ : IsFiniteMeasure ν := by dsimp only [ν, Y]; infer_instance
  let _ : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  let f : Configuration b × Y → ℂ := physicalGroupedArmValue k s V
  let r := Real.sqrt (Fintype.card (ExchangeOccupationFiber k))
  have hf : Measurable f := measurable_const.mul (hV.comp ((physicalGroupedNativeEmbedding_quasiMeasurePreserving k).measurable.comp
    (exchangeSectorArmSplit k.val s).symm.measurable))
  have hfBound (z : Configuration b × Y) : ‖f z‖ ≤ r * M₀ := by
    change ‖(r : ℂ) * V (physicalGroupedNativeEmbedding k ((exchangeSectorArmSplit k.val s).symm z))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hBound _) (Real.sqrt_nonneg _)
  let hfLp : MemLp f 2 (μ.prod ν) := MemLp.of_bound hf.aestronglyMeasurable (r * M₀) (Eventually.of_forall hfBound)
  have hWave : hfLp.toLp f = physicalGroupedArmWave k s u := Lp.ext
    (hfLp.coeFn_toLp.trans (physicalGroupedArmWave_ae k s u V hRep).symm)
  obtain ⟨hInt, hI⟩ := physicalGroupedArmSmoothSlice_kinetic k s V g hG e hE
  let P (n : Occupation b.particles) := ((occupationBasis b) n).val
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  have hSlice (y : Y) : HasSum (fun n : Occupation b.particles ↦ occupationKineticEnergy b.side n *
      ‖cutSliceCoefficient μ f (P n) y‖ ^ 2) (∑ d, ‖(g y).jet.2 d‖ ^ 2) := by
    let a := (g y).toBosonicFormTrial (hSym y)
    have hJet : hilbertJetEquiv b a.val = (g y).jet := (hilbertJetEquiv b).apply_symm_apply _
    have hW : (formEmbedding b v a).val = (g y).jet.1 := congrArg Prod.fst hJet
    have hCoef (n : Occupation b.particles) :
        (occupationBasis b).repr (formEmbedding b v a) n = cutSliceCoefficient μ f (P n) y := by
      rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, hW, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(g y).memLp.coeFn_toLp] with x hx
      change (g y).jet.1 x = (g y).toFun x at hx
      change ⟪P n x, (g y).jet.1 x⟫_ℂ = conj (P n x) * f (x, y)
      rw [hx, hG, RCLike.inner_apply, mul_comm]
    simpa only [hCoef, hJet] using formEmbedding_kinetic_hasSum b v a
  have h := hasSum_localExchangeOutputMarginal_energy (μ := μ) (ν := ν) (configurationFourierBasis b) A
    P (occupationKineticEnergy b.side) (occupationKineticEnergy_nonneg b.side) hf hfBound hInt hSlice
  change HasSum _ (∫ y, ∑ d, ‖(g y).jet.2 d‖ ^ 2 ∂ν) at h
  rw [hWave, hI] at h
  exact h

set_option maxHeartbeats 1250000 in
/-- The physical arm of an actual native graph limit has finite kinetic
spectral energy, bounded by its own projected native derivative share. -/
theorem exists_physicalGroupedArm_kinetic_of_graph {J : Type*}
    (k : Occ) (s : S) {v : Interaction}
    (A : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure η k.val s)))
    (G : Set ((I → Point) → ℂ)) (hBound : ∀ V ∈ G, ∃ M₀ : ℝ, ∀ x, ‖V x‖ ≤ M₀)
    (hSmooth : ∀ V ∈ G, ∃ g : ExchangeSectorSpectators (X := Tori) k.val s → SmoothTest B[k,s] v,
      (∀ x y, (g y).toFun x = physicalGroupedArmValue k s V (x, y)) ∧
      ∀ y (σ : Equiv.Perm (Fin (k.val s))) x, (g y).toFun (relabelConfiguration B[k,s] σ x) = (g y).toFun x)
    (u : nativeWave) (e : I × Fin 3 → nativeWave) (hGraph : (u, e) ∈ closure (outputDirectionalJets G)) :
    ∃ K, HasSum (fun n : Occupation (k.val s) ↦ occupationKineticEnergy (outputSpeciesSide L M s) n *
      (localExchangeOutputMarginal A (physicalGroupedArmWave k s u)
        (localExchangeRankOne ((occupationBasis B[k,s]) n).val)).re) K ∧
      K ≤ ∑ q : Direction B[k,s], ‖physicalGroupedArmWave k s (e (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2))‖ ^ 2 := by
  let b := B[k,s]
  let ν := exchangeSectorSpectatorMeasure η k.val s
  obtain ⟨X, hX, hLim⟩ := mem_closure_iff_seq_limit.mp hGraph
  choose V hV hMeas hDiff hVLp hDLp hEq using hX
  choose M₀ hVBound using fun n ↦ hBound (V n) (hV n)
  choose g hG hSym using fun n ↦ hSmooth (V n) (hV n)
  have hRep (n : ℕ) : (X n).1 =ᵐ[nativeVolume] V n := by
    rw [hEq n]
    exact (hVLp n).coeFn_toLp
  have hD (n : ℕ) (q : I × Fin 3) : (X n).2 q =ᵐ[nativeVolume] directionalDerivative q.1 q.2 (V n) := by
    rw [hEq n]
    exact (hDLp n q).coeFn_toLp
  let W := physicalGroupedArmWave (L := L) (M := M) k s
  have hFirst : Tendsto (fun n ↦ (X n).1) atTop (𝓝 u) := (continuous_fst.tendsto (u, e)).comp hLim
  have hLimU : Tendsto (fun n ↦ W (X n).1) atTop (𝓝 (W u)) :=
    (W.continuous.tendsto u).comp hFirst
  have hSecond : Tendsto (fun n ↦ (X n).2) atTop (𝓝 e) := (continuous_snd.tendsto (u, e)).comp hLim
  have hLimD (q : Direction b) :
      Tendsto (fun n ↦ W ((X n).2 (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2))) atTop
        (𝓝 (W (e (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2)))) := by
    let i : I × Fin 3 := (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2)
    have hi : Tendsto (fun n ↦ (X n).2 i) atTop (𝓝 (e i)) := ((continuous_apply i).tendsto e).comp hSecond
    exact (W.continuous.tendsto (e i)).comp hi
  refine exists_hasSum_localExchangeOutputMarginal_energy_of_tendsto
    (μ := (volume : Measure (Configuration b))) (ν := ν) (configurationFourierBasis b) A
    (fun n : Occupation b.particles ↦ ((occupationBasis b) n).val)
    (occupationKineticEnergy b.side) (occupationKineticEnergy_nonneg b.side)
    (fun n ↦ W (X n).1) (W u) hLimU
    (b := fun n ↦ ∑ q : Direction b, ‖W ((X n).2 (physicalGroupedNativeLabel k ⟨s, q.1⟩, q.2))‖ ^ 2) ?_ ?_
  · exact tendsto_finsetSum Finset.univ fun q _ ↦ (hLimD q).norm.pow 2
  · intro n
    exact ⟨_, hasSum_physicalGroupedArm_kinetic k s A (V n) (hMeas n) (hVBound n) (X n).1 (hRep n)
      (g n) (hG n) (hSym n) (X n).2 (hD n), le_rfl⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
