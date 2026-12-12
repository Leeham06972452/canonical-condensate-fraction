import BoseEinstein.ExchangeFillingManyChartLowerPureArmKinetic
import BoseEinstein.ExchangeFillingManyChartLowerHardSphereArmKinetic
import BoseEinstein.CuttingCanonicalEigenjets

/-! The actual outgoing lower hard-sphere Gibbs arms have a common pure kinetic bound. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (a : SideLength)
variable (input : ∀ s : Option C, FockSpectralTrial (inputSpeciesSide L M s) (.hardSphere a))

local notation "v" => (fun _ : Option C ↦ Interaction.hardSphere a)
local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide L M t)))
local notation "Ω" => GibbsProductIndex L M v input
local notation "Src[" n "]" => NativeGibbsTotalIndex L M v input n
local instance lowerPureHardSphereOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The genuine lower output occupation waves have finite hard-sphere kinetic
diagonals on every live arm, with a single native kinetic bound also controlling the discarded arms. -/
theorem exists_nativeGibbsLower_pureHardSphereKineticAtSector {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (ha : a.val < min (K / 2) (2 * r)) (n : ℕ) (x : Src[n]) (w : BoundedRepulsion) :
    let W := F.nativeGibbsLowerOccupationsAtSector v input H K r n x
    let Occ := ExchangeOccupations S (Fintype.card (Fin n))
    ∃ E : Occ → S → ℝ,
      (∀ k t, IsLowerLiveSpecies t →
        (HasSum (fun i : HardSphereEigenIndex ⟨k.val t, outputSpeciesSide L M t⟩ a ↦
          hardSphereEigenenergy ⟨k.val t, outputSpeciesSide L M t⟩ a i *
          (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k.val t)
            (exchangeSectorArmWave η k.val t (physicalOutputSectorWave k.val (W k).val))
            (localExchangeRankOne (hardSphereEigenvector ⟨k.val t, outputSpeciesSide L M t⟩ a i).val)).re) (E k t)) ∧
        ∀ᵐ z ∂((volume : Measure (Configuration ⟨k.val t, outputSpeciesSide L M t⟩)).prod
          (exchangeSectorSpectatorMeasure η k.val t)),
          z.1 ∉ hardSphereDomain ⟨k.val t, outputSpeciesSide L M t⟩ a.val →
          exchangeSectorArmWave η k.val t (physicalOutputSectorWave k.val (W k).val) z = 0) ∧
      (∀ k t, ¬ IsLowerLiveSpecies t → HasSum (fun a : Occupation (k.val t) ↦ occupationKineticEnergy (outputSpeciesSide L M t) a *
        (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k.val t)
          (exchangeSectorArmWave η k.val t (physicalOutputSectorWave k.val (W k).val))
          (localExchangeRankOne ((occupationBasis ⟨k.val t, outputSpeciesSide L M t⟩) a).val)).re) (E k t)) ∧
      (∑ k, ∑ t, E k t) ≤ nativeGibbsInputKineticAtSector v input n x +
        (F.nativeLowerKineticChargeAt H K r n (nativeGibbsTotalWave L M v input n x)).toReal := by
  cases n with
  | zero =>
    intro W Occ
    have hk (k : Occ) (t : S) : k.val t = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [k.property, Fintype.card_fin] using
        Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
    refine ⟨fun _ _ ↦ 0, ?_, ?_, ?_⟩
    · intro k t _
      let b : Box := ⟨k.val t, outputSpeciesSide L M t⟩
      let : IsEmpty (Fin b.particles) := by
        change IsEmpty (Fin (k.val t))
        rw [hk k t]
        infer_instance
      have hZero (i : HardSphereEigenIndex b a) : hardSphereEigenenergy b a i = 0 := by
        rw [← quadraticEnergy_hardSphereEigenJet b a i]
        simp only [quadraticEnergy, Interaction.pairEnergy, zero_mul, integral_zero, add_zero, Finset.sum_of_isEmpty]
      constructor
      · refine hasSum_zero.congr_fun (fun i ↦ ?_)
        exact (congrArg (· * _) (hZero i)).trans (zero_mul _)
      · exact Eventually.of_forall (fun z hOut ↦ (hOut ((mem_hardSphereDomain_iff_ne b a.val z.1).2
          fun i _ _ ↦ isEmptyElim i)).elim)
    · intro k t _
      have hk := hk k t
      have hZero (a : Occupation (k.val t)) : occupationKineticEnergy (outputSpeciesSide L M t) a = 0 := by
        obtain ⟨b, rfl⟩ := assignmentOccupation_surjective (k.val t) a
        rw [occupationKineticEnergy_assignment]
        let : IsEmpty (Fin (k.val t)) := by rw [hk]; infer_instance
        simp only [Finset.sum_of_isEmpty]
      simp only [hZero, zero_mul]
      exact hasSum_zero
    · simp only [Finset.sum_const_zero]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ENNReal.toReal_nonneg
  | succ m =>
    intro W Occ
    let k := x.1.val
    let e := nativeGibbsLabelEquiv (m + 1) x.1
    let U := nativeGibbsSectorJet L M v input k x.2
    let U₁ := (symmetricProductJetAt L M k e U).1
    let U₀ := symmetricProductInputRepresentative L M k e U
    let θ := F.lowerScreenAngle H K r (ι := Fin (m + 1))
    let hθ := F.measurable_lowerScreenAngle H K r (ι := Fin (m + 1))
    let hz := F.lowerScreenAngle_physical_zero H K r (ι := Fin (m + 1))
    let X := F.jointIsometry θ hθ hz U₁
    have hForm := nativeGibbsSectorJet_mem_formDomain L M v input k x.2
    have hNorm (s : Option C) : ‖(U s).1‖ = 1 := ((input s).sector (k s) (x.2 s).1).orthonormal_state.norm_eq_one (x.2 s).2
    obtain ⟨D, hGraph, hD⟩ := F.exists_lowerSymmetricProduct_liveHardSphereCore_kinetic k e hK hF hr hrL ha U hForm hNorm
    have hGraph' : (X, D) ∈ closure (outputDirectionalJets (manyChartLowerHardSphereBosonicCore a)) := hGraph
    let V := F.jointLabelled θ hθ hz (F.lowerScreenAngle_relabel H K r) U₁ U₀
      (measurable_symmetricProductInputRepresentative L M k e U)
      (symmetricProductInputRepresentative_ae L M k e U)
      (symmetricProductInputRepresentative_symmetric L M k e U)
    have hWave (q : Occ) : physicalGroupedOutputWave q X = physicalOutputSectorWave q.val (W q).val := by
      have hX : exchangeFillingAssignmentIsometry μ (outputTagging X) ∈ exchangeBosonicLabelled μ := V.property
      rw [physicalGroupedOutputWave_eq_bosonicReblock X hX q]
      have hR : exchangeBosonicReblock μ ⟨exchangeFillingAssignmentIsometry μ (outputTagging X), hX⟩ = W := by
        change exchangeBosonicReblock μ V = W
        rfl
      let T (dec : DecidableEq C) : ExchangeOccupationHilbertSum (I := Fin (m + 1)) μ :=
        @exchangeBosonicReblock (Fin (m + 1)) S _ _ (@Option.instDecidableEq _ (@instDecidableEqProd C Bool dec _)) _ _ μ _
          ⟨exchangeFillingAssignmentIsometry μ (outputTagging X), hX⟩
      have hT : T (Classical.decEq C) = W := (congrArg T (Subsingleton.elim (Classical.decEq C) inferInstance)).trans hR
      exact congrArg (fun (W₀ : ExchangeOccupationHilbertSum (I := Fin (m + 1)) μ) ↦ physicalOutputSectorWave q.val (W₀ q).val) hT
    obtain ⟨E, hE, hDis, hTot⟩ := exists_manyChartLowerHardSphereBosonicCore_armKinetic a w
      (fun q t ↦ manyChartPhysicalSpectatorBasis (L := L) (M := M) q.val t) X D hGraph'
    have hArm (q : Occ) (t : S) : physicalGroupedArmWave q t X =
        exchangeSectorArmWave η q.val t (physicalOutputSectorWave q.val (W q).val) :=
      congrArg (exchangeSectorArmWave η q.val t) (hWave q)
    refine ⟨E, ?_, ?_, hTot.trans_eq ?_⟩
    · intro q t ht
      exact hArm q t ▸ ⟨hE q t ht, ae_physicalGroupedArmWave_lowerHardSphereCore a q t ht X D hGraph'⟩
    · intro q t ht
      exact hArm q t ▸ hDis q t ht
    · rw [hD, F.nativeLowerKineticChargeAt_succ_eq_ofReal hK hF hr hrL]
      rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))]
      rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

