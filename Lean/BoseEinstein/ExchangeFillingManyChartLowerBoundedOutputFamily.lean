import BoseEinstein.ExchangeFillingManyChartSelectedBoundedFock
import BoseEinstein.ExchangeFillingManyChartLowerOutputNumber
import BoseEinstein.ExchangeFillingManyChartPureKineticProbe
import BoseEinstein.ExchangeFillingManyChartKineticProbeMean

/-! Actual lower Gibbs marginals for bounded repulsion on the native physical tori. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private auxiliaryPhysicalOccupationWave_apply_of_total from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient
open private manyChartSelectedBoundedKineticDiagonal_nonneg from BoseEinstein.ExchangeFillingManyChartSelectedBoundedFock
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (side s)))
local notation "Ω" => GibbsProductIndex L M v input
local notation "Occ[" n "]" => ExchangeOccupations S (Fintype.card (Fin n))
local notation "B[" n "," s "]" => Box.mk n (side s)

local instance lowerBoundedOutputOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2150000 in
/-- The full native lower bounded family has summable exact pair and kinetic
energy traces, with all number and rank-one observables on the original wave. -/
theorem exists_nativeGibbsLower_boundedOutputFamily {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (w₀ : BoundedRepulsion) (w : S → BoundedRepulsion)
    (hNumberSq : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (nativeGibbsTotalCount L M v input x : ℝ) ^ 2))
    (hKinetic : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      F.nativeGibbsLowerKineticEnvelope v input H K r x)) :
    let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
    let p (x : Ω) := ∏ z, (input z).fullSpectralWeight (x z)
    ∃ out : ∀ s, FockSpectralTrial (side s) (.bounded (w s)),
      (∀ s n, (out s).numberWeight n = F.nativeGibbsLowerArmNumberMass v input H K r s n) ∧
      (∀ s, HasSum (out s).weightedSectorEnergy (∑' z : Ω × (S → ℕ), p z.1 *
        manyChartSelectedBoundedOccupationEnergy s (w s) (ψ z.1) z.2)) ∧
      (∀ s n (g : ConfigurationL2 B[n,s]), ((out s).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' x, p x * ∑' d, exchangeFillingGradedArmProbe η s (ψ x) n g d) ∧
      (∀ s, Summable (fun z : Ω × (S → ℕ) ↦ p z.1 * ∫ y,
        (Interaction.bounded (w s)).pairEnergy B[z.2 s,s] (y s) * ‖ψ z.1 z.2 y‖ ^ 2 ∂exchangeSectorMeasure η z.2)) ∧
      (∀ s, (out s).rescaledEnergyAboveKinetic = rescaledKineticCoefficient * ∑' z : Ω × (S → ℕ), p z.1 *
        ∫ y, (Interaction.bounded (w s)).pairEnergy B[z.2 s,s] (y s) * ‖ψ z.1 z.2 y‖ ^ 2 ∂exchangeSectorMeasure η z.2) := by
  intro ψ p
  let N := nativeGibbsTotalCount L M v input
  let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
  have hp₀ (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hp : HasSum p 1 := hasSum_exchangeFillingFiniteProductWeight _
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
  have hN : Summable (fun x ↦ p x * (N x : ℝ)) := (nativeGibbsTotalCount_hasSum v input).summable
  have hψ (x : Ω) : ‖ψ x‖ = 1 := (F.orthonormal_nativeGibbsPhysicalExchangeWave v input true H K r).norm_eq_one x
  have hTotal (x : Ω) (k : S → ℕ) : (∑ t, k t) ≠ N x → ψ x k = 0 :=
    F.nativeGibbsPhysicalExchangeWave_eq_zero_of_total_ne v input true H K r x k
  have hψk (x : Ω) (k : Occ[N x]) := auxiliaryPhysicalOccupationWave_apply_of_total (N x) (W x) k
  have hBos (x : Ω) (k : S → ℕ) : ψ x k ∈ exchangeBosonicSector η k := by
    by_cases hk : (∑ s, k s) = N x
    · let q : Occ[N x] := ⟨k, hk.trans (Fintype.card_fin _).symm⟩
      have h : ψ x k = physicalOutputSectorWave k (W x q).val := hψk x q
      exact h.symm ▸ physicalOutputSectorWave_mem_bosonic k (W x q)
    · rw [hTotal x k hk]
      exact Submodule.zero_mem _
  have hPure (x : Ω) := F.exists_nativeGibbsLower_pureArmKineticAtSector v input hK hF hr hrL
    (nativeGibbsTotalIndexEquiv L M v input x).1 (nativeGibbsTotalIndexEquiv L M v input x).2 w₀
  choose E hE hTot using hPure
  have hDiag (s : S) (x : Ω) (k : Occ[N x]) : HasSum (manyChartSelectedBoundedKineticDiagonal s (ψ x) k.val) (E x k s) := by
    have h : ψ x k.val = physicalOutputSectorWave k.val (W x k).val := hψk x k
    unfold manyChartSelectedBoundedKineticDiagonal
    rw [h]
    exact hE x k s
  have hDiag₀ (s : S) (x : Ω) (k : S → ℕ) (hk : (∑ t, k t) ≠ N x) :
      manyChartSelectedBoundedKineticDiagonal s (ψ x) k = 0 := by
    funext i
    let u := ((occupationBasis B[k s,s]) i).val
    let A := exchangeSectorArmWave η k s
    have h := localExchangeOutputMarginal_rankOne_eq_norm
      (finiteMeasureL2HilbertBasis (volume : Measure (Configuration B[k s,s]))) (manyChartPhysicalSpectatorBasis k s)
      u (A (ψ x k))
    have hZero := congrArg (fun f : ExchangeSectorL2 η k ↦ ‖partialInnerProductL u (A f)‖ ^ 2) (hTotal x k hk)
    calc
      _ = occupationKineticEnergy (side s) i * ‖partialInnerProductL u (A (ψ x k))‖ ^ 2 :=
        congrArg (occupationKineticEnergy (side s) i * ·) h
      _ = _ := by rw [hZero, map_zero, map_zero, norm_zero, zero_pow (by decide), mul_zero, Pi.zero_apply]
  have hAll (s : S) (x : Ω) (k : S → ℕ) : Summable (manyChartSelectedBoundedKineticDiagonal s (ψ x) k) := by
    by_cases hk : (∑ t, k t) = N x
    · exact (hDiag s x ⟨k, hk.trans (Fintype.card_fin _).symm⟩).summable
    · rw [hDiag₀ s x k hk]
      exact summable_zero
  let f (s : S) (x : Ω) (k : S → ℕ) := ∑' i, manyChartSelectedBoundedKineticDiagonal s (ψ x) k i
  have hf₀ (s : S) (x : Ω) (k : S → ℕ) : 0 ≤ f s x k :=
    tsum_nonneg (manyChartSelectedBoundedKineticDiagonal_nonneg s (ψ x) k)
  have hE₀ (x : Ω) (q : Occ[N x]) (s : S) : 0 ≤ E x q s :=
    (hDiag s x q).nonneg (manyChartSelectedBoundedKineticDiagonal_nonneg s (ψ x) q.val)
  have hRow (s : S) (x : Ω) : HasSum (f s x) (∑ k : Occ[N x], E x k s) := by
    let U : Set (S → ℕ) := {k | ∑ t, k t = Fintype.card (Fin (N x))}
    have hFit : U.indicator (f s x) = f s x := by
      funext k
      by_cases hk : k ∈ U
      · exact indicator_of_mem hk _
      · rw [indicator_of_notMem hk]
        change _ = ∑' i, manyChartSelectedBoundedKineticDiagonal s (ψ x) k i
        rw [hDiag₀ s x k (by simpa only [U, mem_ofPred_eq, Fintype.card_fin] using hk)]
        exact tsum_zero.symm
    have hA : Summable (f s x) := by
      have h := (summable_subtype_iff_indicator (s := U) (f := f s x)).mp
        (hasSum_fintype (fun k : Occ[N x] ↦ f s x k.val)).summable
      rwa [hFit] at h
    have hT : (∑' k : Occ[N x], f s x k.val) = ∑ k : Occ[N x], E x k s := by
      rw [tsum_fintype]
      exact Finset.sum_congr rfl (fun k _ ↦ (hDiag s x k).tsum_eq)
    exact ((tsum_subtype U (f s x)).trans (congrArg tsum hFit)).symm.trans hT ▸ hA.hasSum
  have hWeightedK (s : S) : Summable (fun z : Ω × (S → ℕ) ↦ p z.1 * f s z.1 z.2) := by
    apply (summable_prod_of_nonneg (fun z ↦ mul_nonneg (hp₀ z.1) (hf₀ s z.1 z.2))).2
    refine ⟨fun x ↦ ((hRow s x).mul_left (p x)).summable, ?_⟩
    have hG : Summable (fun x ↦ p x * ∑ q : Occ[N x], E x q s) :=
      hKinetic.of_nonneg_of_le (fun x ↦ mul_nonneg (hp₀ x) (Finset.sum_nonneg (fun k _ ↦ hE₀ x k s))) (fun x ↦
        mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum (fun t _ ↦ hE₀ x k t) (Finset.mem_univ s)).trans (hTot x)) (hp₀ x))
    exact hG.congr (fun x ↦ ((hRow s x).mul_left (p x)).tsum_eq.symm)
  have hWeightedP (s : S) : Summable (fun z : Ω × (S → ℕ) ↦ p z.1 *
      ∫ y, (Interaction.bounded (w s)).pairEnergy B[z.2 s,s] (y s) * ‖ψ z.1 z.2 y‖ ^ 2 ∂exchangeSectorMeasure η z.2) := by
    obtain ⟨A, hA₀, hA⟩ := (w s).periodize_bounded (side s)
    let Bp (x : Ω) (k : S → ℕ) := ∫ y, (Interaction.bounded (w s)).pairEnergy B[k s,s] (y s) *
      ‖ψ x k y‖ ^ 2 ∂exchangeSectorMeasure η k
    have hBp₀ (x : Ω) (k : S → ℕ) : 0 ≤ Bp x k := integral_nonneg (fun y ↦
      mul_nonneg ((Interaction.bounded (w s)).pairEnergy_nonneg _ _) (sq_nonneg _))
    have hBound (x : Ω) (k : S → ℕ) : Bp x k ≤ A * (N x : ℝ) ^ 2 * ‖ψ x k‖ ^ 2 := by
      by_cases hk : (∑ t, k t) = N x
      · have hs : k s ≤ N x := (Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans_eq hk
        let b := B[k s,s]
        let G (y : ExchangeSectorPositions (fun s ↦ Torus (side s)) k) := (Interaction.bounded (w s)).pairEnergy b (y s)
        have hG (y) : G y ≤ A * (N x : ℝ) ^ 2 := by
          unfold G Interaction.pairEnergy
          calc
            _ ≤ ∑ _i : Fin (k s), ∑ _j : Fin (k s), A := by
              refine Finset.sum_le_sum (fun i _ ↦ ?_)
              exact (Finset.sum_le_sum (fun j _ ↦ hA (y s i - y s j))).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ hA₀))
            _ = A * (k s : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) 2) hA₀
        have hGm : Measurable G := ((Interaction.bounded (w s)).measurable_pairEnergy b).comp (measurable_pi_apply s)
        have hint := integrable_weighted_norm_sq G hGm (fun y ↦ (Interaction.bounded (w s)).pairEnergy_nonneg _ _) hG (ψ x k)
        have hconst := integrable_weighted_norm_sq (fun _ ↦ A * (N x : ℝ) ^ 2) measurable_const
          (fun _ ↦ by positivity) (fun _ ↦ le_rfl) (ψ x k)
        refine (integral_mono hint hconst (fun y ↦ mul_le_mul_of_nonneg_right (hG y) (sq_nonneg _))).trans_eq ?_
        rw [integral_const_mul, integral_lp_norm_sq]
      · unfold Bp
        rw [hTotal x k hk]
        have hz := Lp.coeFn_zero ℂ 2 (exchangeSectorMeasure η k)
        have hZ : (∫ y, (Interaction.bounded (w s)).pairEnergy B[k s,s] (y s) *
            ‖(0 : ExchangeSectorL2 η k) y‖ ^ 2 ∂exchangeSectorMeasure η k) = 0 := by
          calc
            _ = ∫ _ : ExchangeSectorPositions (fun t ↦ Torus (side t)) k, (0 : ℝ) ∂exchangeSectorMeasure η k :=
              integral_congr_ae (hz.mono (fun y hy ↦ by
                change (0 : ExchangeSectorL2 η k) y = (0 : ℂ) at hy
                rw [hy, norm_zero, zero_pow (by decide), mul_zero]))
            _ = _ := integral_zero _ _
        rw [hZ, norm_zero, zero_pow (by decide), mul_zero]
    let Z (x : Ω) (k : S → ℕ) := p x * (A * (N x : ℝ) ^ 2) * ‖ψ x k‖ ^ 2
    have hZ (x : Ω) : HasSum (Z x) (p x * (A * (N x : ℝ) ^ 2)) := by
      have h := (hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 η k) (ψ x)).mul_left (p x * (A * (N x : ℝ) ^ 2))
      simpa only [Z, hψ x, one_pow, mul_one] using h
    have hZsum : Summable (fun z : Ω × (S → ℕ) ↦ Z z.1 z.2) :=
      (summable_prod_of_nonneg (fun z ↦ mul_nonneg (mul_nonneg (hp₀ _) (by positivity)) (sq_nonneg _))).2
        ⟨fun x ↦ (hZ x).summable, ((hNumberSq.mul_left A).congr (fun x ↦ by ring)).congr
          (fun x ↦ (hZ x).tsum_eq.symm)⟩
    refine hZsum.of_nonneg_of_le (fun z ↦ mul_nonneg (hp₀ z.1) (hBp₀ z.1 z.2)) (fun z ↦ ?_)
    change p z.1 * Bp z.1 z.2 ≤ p z.1 * (A * (N z.1 : ℝ) ^ 2) * ‖ψ z.1 z.2‖ ^ 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBound z.1 z.2) (hp₀ z.1)
  have hEnergy (s : S) : Summable (fun z : Ω × (S → ℕ) ↦ p z.1 *
      manyChartSelectedBoundedOccupationEnergy s (w s) (ψ z.1) z.2) := by
    simpa only [manyChartSelectedBoundedOccupationEnergy, f, mul_add] using (hWeightedK s).add (hWeightedP s)
  have hOut (s : S) := exists_manyChartSelectedBoundedFock s (w s) ψ p hp₀ hp hψ N hTotal hN hBos (hAll s) (hEnergy s)
  choose out hOutN hOutE hOutP using hOut
  refine ⟨out, hOutN, hOutE, hOutP, hWeightedP, fun s ↦ ?_⟩
  let Q (x : Ω) (i : GrandOccupation) := ∑' d, exchangeFillingGradedArmProbe η s (ψ x) i.1
    ((occupationBasis B[i.1,s]) i.2).val d
  have hQ (x : Ω) (i : GrandOccupation) : 0 ≤ Q x i := tsum_nonneg (fun _ ↦ sq_nonneg _)
  have hKpure (x : Ω) : HasSum (fun i : GrandOccupation ↦ occupationKineticEnergy (side s) i.2 * Q x i)
      (∑ q : Occ[N x], E x q s) :=
    hasSum_purePhysicalOccupation_grandKinetic (N x) (W x) s (fun q ↦ E x q s) (hDiag s x)
  have hKweighted : Summable (fun x ↦ p x * ∑' i : GrandOccupation, occupationKineticEnergy (side s) i.2 * Q x i) := by
    apply ((summable_prod_of_nonneg (fun z : Ω × (S → ℕ) ↦ mul_nonneg (hp₀ z.1) (hf₀ s z.1 z.2))).mp (hWeightedK s)).2.congr
    intro x
    rw [((hRow s x).mul_left (p x)).tsum_eq, (hKpure x).tsum_eq]
  have hMode := (out s).modeMeanKinetic_eq_weighted_probe p hp₀ Q hQ (fun x ↦ (hKpure x).summable) hKweighted
    (fun i ↦ hOutP s i.1 ((occupationBasis B[i.1,s]) i.2).val)
  have hTrace : (∑' i : GrandOccupation, (out s).modeProbability i * occupationKineticEnergy (side s) i.2) =
      ∑' z : Ω × (S → ℕ), p z.1 * f s z.1 z.2 := by
    rw [hMode, (hWeightedK s).tsum_prod' (fun x ↦ ((hRow s x).mul_left (p x)).summable)]
    exact tsum_congr (fun x ↦ (congrArg (p x * ·) (hKpure x).tsum_eq).trans ((hRow s x).mul_left (p x)).tsum_eq.symm)
  unfold FockSpectralTrial.rescaledEnergyAboveKinetic
  rw [(hOutE s).tsum_eq, hTrace]
  simp_rw [manyChartSelectedBoundedOccupationEnergy, mul_add]
  rw [Summable.tsum_add (hWeightedK s) (hWeightedP s)]
  ring

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
