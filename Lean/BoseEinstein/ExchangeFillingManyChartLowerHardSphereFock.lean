import BoseEinstein.ExchangeFillingManyChartLowerPureHardSphereKinetic
import BoseEinstein.ExchangeFillingManyChartSelectedHardSphereReadout
import BoseEinstein.ExchangeFillingManyChartPhysicalSectorSupport
import BoseEinstein.ExchangeFillingManyChartCanonicalPhysicalFreeEnergy

/-! Actual selected live Fock states of the fully interacting lower Gibbs exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private auxiliaryPhysicalOccupationWave_apply_of_total auxiliaryPhysicalOccupationWave_apply_of_other
  from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (a : SideLength)
variable (input : ∀ s : Option C, FockSpectralTrial (inputSpeciesSide L M s) (.hardSphere a))

local notation "v" => (fun _ : Option C ↦ Interaction.hardSphere a)
local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (side s)))
local notation "Ω" => GibbsProductIndex L M v input
local notation "Occ[" N "]" => ExchangeOccupations S (Fintype.card (Fin N))
local notation "B[" n "," s "]" => Box.mk n (side s)

local instance lowerHardSphereFockOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option maxHeartbeats 1450000 in
omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem selectedLowerHardSphereSupportAndColumns (s : S) (ψ : ExchangeFillingOccupationAmbient η)
    (k : S → ℕ) (n : ℕ) (hn : k s = n)
    (hSupp : ∀ᵐ z ∂((volume : Measure (Configuration B[k s,s])).prod (exchangeSectorSpectatorMeasure η k s)),
      z.1 ∉ hardSphereDomain B[k s,s] a.val → exchangeSectorArmWave η k s (ψ k) z = 0)
    (hSym : ψ k ∈ exchangeBosonicSector η k) :
    let f := exchangeFillingSelectedArmWave side s ψ k n hn
    let ν := (volume : Measure (Configuration B[n,s])).prod (exchangeSectorSpectatorMeasure η k s)
    (∀ᵐ z ∂ν, z.1 ∉ hardSphereDomain B[n,s] a.val → f z = 0) ∧
    ∀ j, IsBosonic B[n,s] (localExchangeOutputColumn f (manyChartPhysicalSpectatorBasis k s j)) := by
  subst n
  intro f ν
  refine ⟨hSupp, fun j ↦ isBosonic_localExchangeOutputColumn B[k s,s] f _ (fun σ ↦ ?_)⟩
  have h := exchangeSectorArmWave_ae_relabel η k s ⟨ψ k, hSym⟩ σ
  filter_upwards [h] with z hz
  rw [show relabelConfiguration B[k s,s] σ z.1 = z.1 ∘ σ from funext (relabelConfiguration_apply _ _ _)]
  exact hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Every actual live lower output is an interacting Fock spectrum with the
correct measured particle-number law, full energy and graded entropy probes. -/
theorem exists_nativeGibbsLower_liveHardSphereFock {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (ha : a.val < min (K / 2) (2 * r)) (w : BoundedRepulsion)
    (hKinetic : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      F.nativeGibbsLowerKineticEnvelope v input H K r x))
    (s : S) (hs : IsLowerLiveSpecies s) :
    let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
    let p (x : Ω) := ∏ z, (input z).fullSpectralWeight (x z)
    let Rest := {t : S // t ≠ s} → ℕ
    ∃ out : FockSpectralTrial (side s) (.hardSphere a),
      (∀ n, out.numberWeight n = ∑' xd : Ω × Rest,
        p xd.1 * ‖ψ xd.1 (exchangeFillingGradedArmCounts s n xd.2)‖ ^ 2) ∧
      HasSum out.weightedSectorEnergy (∑' z : ℕ × Ω × Rest, p z.2.1 *
        ∑' i, hardSphereGradedArmEnergyDiagonal s a (ψ z.2.1) z.1 z.2.2 i) ∧
      (∀ n (g : ConfigurationL2 B[n,s]), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' x, p x * ∑' d, exchangeFillingGradedArmProbe η s (ψ x) n g d) := by
  intro ψ p Rest
  let N := nativeGibbsTotalCount L M v input
  let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
  have hp₀ (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hp : HasSum p 1 := hasSum_exchangeFillingFiniteProductWeight _
    (fun z ↦ (input z).fullSpectralWeight_nonneg) (fun z ↦ (input z).fullSpectralWeight_hasSum)
  have hN : Summable (fun x ↦ p x * (N x : ℝ)) := (nativeGibbsTotalCount_hasSum v input).summable
  have hψ (x : Ω) : ‖ψ x‖ = 1 := (F.orthonormal_nativeGibbsPhysicalExchangeWave v input true H K r).norm_eq_one x
  have hTotal (x : Ω) (k : S → ℕ) : (∑ t, k t) ≠ N x → ψ x k = 0 :=
    F.nativeGibbsPhysicalExchangeWave_eq_zero_of_total_ne v input true H K r x k
  have hψW (x : Ω) : ψ x = auxiliaryPhysicalOccupationWave (N x) (W x) := rfl
  have hψk (x : Ω) (k : Occ[N x]) :
      ψ x k.val = physicalOutputSectorWave k.val (W x k).val :=
    congrArg (fun X : ExchangeFillingOccupationAmbient η ↦ X k.val) (hψW x) |>.trans
      (auxiliaryPhysicalOccupationWave_apply_of_total (N x) (W x) k)
  have hPure (x : Ω) := F.exists_nativeGibbsLower_pureHardSphereKineticAtSector a input hK hF hr hrL ha
    (nativeGibbsTotalIndexEquiv L M v input x).1 (nativeGibbsTotalIndexEquiv L M v input x).2 w
  choose E hLive hDis hEnergy using hPure
  have hTot (x : Ω) : (∑ k : Occ[N x], ∑ t : S, E x k t) ≤ F.nativeGibbsLowerKineticEnvelope v input H K r x :=
    hEnergy x
  have hD (x : Ω) (k : Occ[N x]) : HasSum (hardSphereOccupationArmEnergyDiagonal s a (ψ x) k.val) (E x k s) := by
    unfold hardSphereOccupationArmEnergyDiagonal
    rw [hψk x k]
    exact (hLive x k s hs).1
  have hBound (x : Ω) (k : Occ[N x]) (t : S) : 0 ≤ E x k t := by
    have hMarg (g : ConfigurationL2 B[k.val t,t]) : 0 ≤
        (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k.val t)
          (exchangeSectorArmWave η k.val t (physicalOutputSectorWave k.val (W x k).val)) (localExchangeRankOne g)).re :=
      (sq_nonneg _).trans_eq (localExchangeOutputMarginal_rankOne_eq_norm
        (finiteMeasureL2HilbertBasis (volume : Measure (Configuration B[k.val t,t])))
        (manyChartPhysicalSpectatorBasis k.val t) g _).symm
    by_cases ht : IsLowerLiveSpecies t
    · exact ((hLive x k t ht).1).nonneg (fun i ↦ mul_nonneg (hardSphereEigenenergy_nonneg _ _ i) (hMarg _))
    · exact (hDis x k t ht).nonneg (fun i ↦ mul_nonneg (occupationKineticEnergy_nonneg _ i) (hMarg _))
  have hSelectedSum : Summable (fun x ↦ p x * ∑ k : Occ[N x], E x k s) := by
    apply hKinetic.of_nonneg_of_le
    · exact fun x ↦ mul_nonneg (hp₀ x) (Finset.sum_nonneg (fun k _ ↦ hBound x k s))
    · exact fun x ↦ mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum (fun t _ ↦ hBound x k t) (Finset.mem_univ s)).trans (hTot x))
        (hp₀ x)
  have hD' (x : Ω) (k : Occ[N x]) :
      HasSum (hardSphereOccupationArmEnergyDiagonal s a (auxiliaryPhysicalOccupationWave (N x) (W x)) k.val) (E x k s) :=
    hψW x ▸ hD x k
  obtain ⟨hDiag, hWeighted⟩ := hasSum_selectedHardSphereGradedArmEnergy_weighted s a N W p hp₀
    (fun x k ↦ E x k s) hD' hSelectedSum
  have hCore (x : Ω) (k : S → ℕ) :
      (∀ᵐ z ∂((volume : Measure (Configuration B[k s,s])).prod (exchangeSectorSpectatorMeasure η k s)),
        z.1 ∉ hardSphereDomain B[k s,s] a.val → exchangeSectorArmWave η k s (ψ x k) z = 0) ∧
      ψ x k ∈ exchangeBosonicSector η k := by
    by_cases hk : (∑ t, k t) = N x
    · let q : Occ[N x] := ⟨k, hk.trans (Fintype.card_fin _).symm⟩
      rw [hψk x q]
      exact ⟨(hLive x q s hs).2, physicalOutputSectorWave_mem_bosonic k (W x q)⟩
    · rw [hTotal x k hk, map_zero]
      exact ⟨(Lp.coeFn_zero ℂ ..).mono (fun _ hz _ ↦ hz), Submodule.zero_mem _⟩
  let counts := exchangeFillingGradedArmCounts s
  have hGraded (n : ℕ) (x : Ω) (d : Rest) := selectedLowerHardSphereSupportAndColumns a s (ψ x)
    (counts n d) n (exchangeFillingGradedArmCounts_self s n d) (hCore x (counts n d)).1 (hCore x (counts n d)).2
  obtain ⟨out, hOutN, hOutE, hOutP⟩ := exists_manyChartSelectedHardSphereFock s a ψ p hp₀ hp hψ N hTotal hN
    (fun n x d ↦ (hGraded n x d).1) (fun n x d ↦ (hGraded n x d).2)
    (fun n x d ↦ (hψW x).symm ▸ hDiag n x d)
    (hWeighted.summable.congr (fun z ↦ congrArg (fun u ↦ p z.2.1 * ∑' i, hardSphereGradedArmEnergyDiagonal s a u z.1 z.2.2 i)
      (hψW z.2.1).symm))
  exact ⟨out, hOutN, hOutE, hOutP⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
