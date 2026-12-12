import BoseEinstein.ExchangeFillingManyChartPhysicalProbeTransport

/-! The true auxiliary rank-one probes in the common many-species spectral coordinates. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Filter Set
open scoped Classical ENNReal BigOperators InnerProductSpace

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (outputSpeciesSide L M s)))
local notation "Rest[" s "]" => ({t : S // t ≠ s} → ℕ)

/-- The exact physical occupation spectrum in the original incident total
number, expressed in the true periodic tori of each species. -/
def auxiliaryPhysicalOccupationWave (n : ℕ) (W : ExchangeOccupationHilbertSum (I := Fin n) μ) :
    ExchangeFillingOccupationAmbient η :=
  physicalOutputOccupationWave (exchangeFillingOccupationFockToAmbient μ (lp.single 2 n W))

theorem norm_auxiliaryPhysicalOccupationWave (n : ℕ) (W : ExchangeOccupationHilbertSum (I := Fin n) μ) :
    ‖auxiliaryPhysicalOccupationWave n W‖ = ‖W‖ := by
  simp only [auxiliaryPhysicalOccupationWave, LinearIsometry.norm_map, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private theorem auxiliaryPhysicalOccupationWave_apply_of_total (n : ℕ) (W : ExchangeOccupationHilbertSum (I := Fin n) μ)
    (k : ExchangeOccupations S (Fintype.card (Fin n))) :
    auxiliaryPhysicalOccupationWave n W k.val = physicalOutputSectorWave k.val (W k).val := by
  have h : (∑ t, k.val t) = n := k.property.trans (Fintype.card_fin n)
  unfold auxiliaryPhysicalOccupationWave
  rw [physicalOutputOccupationWave_apply, exchangeFillingOccupationFockToAmbient_apply]
  congr 1
  obtain ⟨k, hk⟩ := k
  dsimp only at h ⊢
  subst n
  rw [lp.single_apply_self]

private theorem auxiliaryPhysicalOccupationWave_apply_of_other (n : ℕ) (W : ExchangeOccupationHilbertSum (I := Fin n) μ)
    (k : S → ℕ) (h : (∑ t, k t) ≠ n) : auxiliaryPhysicalOccupationWave n W k = 0 := by
  rw [auxiliaryPhysicalOccupationWave, physicalOutputOccupationWave_apply, exchangeFillingOccupationFockToAmbient_apply,
    lp.single_apply_ne _ _ _ h]
  change physicalOutputSectorWave k 0 = 0
  exact map_zero _

private def auxiliaryGradedProjection {I : Type} (N : I → ℕ) (s : S) (n : ℕ)
    (z : ExchangeMixedArmFiber N s n) : I × Rest[s] := (z.val.1, fun t ↦ z.val.2.val t.val)

private theorem auxiliaryGradedProjection_counts {I : Type} (N : I → ℕ) (s : S) (n : ℕ)
    (z : ExchangeMixedArmFiber N s n) : exchangeFillingGradedArmCounts s n (auxiliaryGradedProjection N s n z).2 = z.val.2.val := by
  funext t
  by_cases ht : t = s
  · subst t
    rw [exchangeFillingGradedArmCounts_self, z.property]
  · exact exchangeFillingGradedArmCounts_other s n (auxiliaryGradedProjection N s n z).2 ⟨t, ht⟩

private theorem auxiliaryGradedProjection_injective {I : Type} (N : I → ℕ) (s : S) (n : ℕ) :
    Function.Injective (auxiliaryGradedProjection N s n) := by
  intro z y he
  apply Subtype.ext
  have h₁ : z.val.1 = y.val.1 := congrArg Prod.fst he
  have h₂ : z.val.2.val = y.val.2.val := by
    rw [← auxiliaryGradedProjection_counts N s n z, ← auxiliaryGradedProjection_counts N s n y, he]
  rcases z with ⟨⟨i, z⟩, hz⟩
  rcases y with ⟨⟨j, y⟩, hy⟩
  change i = j at h₁
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext h₂)

private theorem mem_range_auxiliaryGradedProjection_iff {I : Type} (N : I → ℕ) (s : S) (n : ℕ) (ad : I × Rest[s]) :
    ad ∈ range (auxiliaryGradedProjection N s n) ↔ (∑ t, exchangeFillingGradedArmCounts s n ad.2 t) = N ad.1 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [auxiliaryGradedProjection_counts]
    exact z.val.2.property.trans (Fintype.card_fin _)
  · intro h
    let k := exchangeFillingGradedArmCounts s n ad.2
    let z : ExchangeMixedArmFiber N s n := ⟨⟨ad.1, ⟨k, h.trans (Fintype.card_fin _).symm⟩⟩,
      exchangeFillingGradedArmCounts_self s n ad.2⟩
    refine ⟨z, Prod.ext rfl ?_⟩
    funext t
    exact exchangeFillingGradedArmCounts_other s n ad.2 t

set_option maxHeartbeats 2200000 in
/-- The exact weighted native rank-one probe over true occupation fibers is
the same measurement of the common physical Fock coordinates used by entropy. -/
theorem tsum_auxiliaryArmRankOneProbe_eq_graded
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp : Summable p)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ ≤ 1)
    (n : ℕ) (u : ConfigurationL2 ⟨n, M⟩) :
    let s : S := some (c, d)
    let ψ (i : I) := auxiliaryPhysicalOccupationWave (N i) (W i)
    (∑' z : ExchangeMixedArmFiber N s n,
      p z.val.1 * auxiliaryArmRankOneProbe c d z.val.2.val n z.property (W z.val.1 z.val.2).val u) =
        ∑' i, p i * ∑' k : Rest[s], exchangeFillingGradedArmProbe η s (ψ i) n u k := by
  intro s ψ
  let proj := auxiliaryGradedProjection N s n
  let R := range proj
  let e := Equiv.ofInjective proj (auxiliaryGradedProjection_injective N s n)
  let G (ad : I × Rest[s]) := p ad.1 * exchangeFillingGradedArmProbe η s (ψ ad.1) n u ad.2
  have hRow (i : I) := summable_tsum_exchangeFillingGradedArmProbe_le (outputSpeciesSide L M) s (ψ i) n u
  have hRows : Summable (fun i ↦ ∑' k : Rest[s], G (i, k)) := by
    apply (hp.mul_right (‖u‖ ^ 2)).of_nonneg_of_le
    · exact fun i ↦ tsum_nonneg (fun k ↦ mul_nonneg (hp₀ i) (sq_nonneg _))
    · intro i
      simp only [G, tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (hp₀ i)
      refine (hRow i).2.trans (mul_le_of_le_one_right (sq_nonneg _) ?_)
      rw [norm_auxiliaryPhysicalOccupationWave]
      nlinarith only [hW i, norm_nonneg (W i)]
  have hG : Summable G := (summable_prod_of_nonneg (fun z ↦ mul_nonneg (hp₀ z.1) (sq_nonneg _))).2
    ⟨fun i ↦ (hRow i).1.mul_left (p i), hRows⟩
  have hOutside (ad : I × Rest[s]) (h : ad ∉ R) : G ad = 0 := by
    let k := exchangeFillingGradedArmCounts s n ad.2
    have hK : (∑ t, k t) ≠ N ad.1 := fun hK ↦ h ((mem_range_auxiliaryGradedProjection_iff N s n ad).2 hK)
    unfold G exchangeFillingGradedArmProbe exchangeFillingOccupationArmProbe
    rw [auxiliaryPhysicalOccupationWave_apply_of_other _ _ _ hK, map_zero, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hAt (z : ExchangeMixedArmFiber N s n) : G (proj z) =
      p z.val.1 * auxiliaryArmRankOneProbe c d z.val.2.val n z.property (W z.val.1 z.val.2).val u := by
    have hcount := auxiliaryGradedProjection_counts N s n z
    unfold G exchangeFillingGradedArmProbe
    apply congrArg (p z.val.1 * ·)
    rcases z with ⟨z, rfl⟩
    have hRewrite (k : S → ℕ) (hk : k = z.2.val) (hs : k s = z.2.val s) :
        exchangeFillingOccupationArmProbe η s (ψ z.1) k (cast (congrArg
          (fun m : ℕ ↦ (ConfigurationL2 ⟨m, M⟩ : Type _)) hs.symm) u) =
        exchangeFillingOccupationArmProbe η s (ψ z.1) z.2.val u := by
      subst k
      rfl
    refine (hRewrite _ hcount (exchangeFillingGradedArmCounts_self _ _ _)).trans ?_
    unfold exchangeFillingOccupationArmProbe ψ
    rw [auxiliaryPhysicalOccupationWave_apply_of_total]
    exact (auxiliaryArmRankOneProbe_eq_physicalOutputSectorWave c d z.2.val (W z.1 z.2).val u).symm
  calc
    _ = ∑' z : ExchangeMixedArmFiber N s n, G (proj z) := tsum_congr (fun z ↦ (hAt z).symm)
    _ = ∑' ad : R, G ad.val := e.tsum_eq (fun ad : R ↦ G ad.val)
    _ = ∑' ad, G ad := by
      rw [tsum_subtype]
      refine tsum_congr (fun ad ↦ ?_)
      by_cases had : ad ∈ R
      · exact Set.indicator_of_mem had _
      · rw [Set.indicator_of_notMem had, hOutside ad had]
    _ = _ := by rw [hG.tsum_prod]; simp only [G, tsum_mul_left]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
