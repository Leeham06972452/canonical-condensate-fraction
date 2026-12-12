import BoseEinstein.ExchangeFillingNativeProductInput

/-! The actual product measure of the ordered two-species input branch. -/

namespace BoseEinstein

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

open private exchangeFillingPhysicalConfiguration exchangeFillingAuxiliaryConfiguration
  from BoseEinstein.ExchangeFillingNativeProductInput
open private exchangeFillingInputVolume_restrict_auxiliary from BoseEinstein.ExchangeFillingRoutingVolume

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "μ" => Measure.pi fun _ : Labels ↦ localExchangeSumVolume b.side c.side
local notation "ν" => Measure.prod (volume : Measure (Configuration b)) (volume : Measure (Configuration c))

private theorem exchangeFillingOrderedInputBranch_eq_pi : exchangeFillingOrderedInputBranch b c =
    univ.pi (Sum.elim (fun _ ↦ range (Sum.inl : Torus b.side → Point))
      (fun _ ↦ range (Sum.inr : Torus c.side → Point))) := by
  ext x
  rw [exchangeFillingOrderedInputBranch, mem_ofPred_eq, mem_univ_pi]
  constructor
  · rintro ⟨hL, hR⟩ (i | j)
    · specialize hL i
      cases h : x (.inl i) <;> simp_all [exchangeFillingInputPhysicalTag]
    · specialize hR j
      cases h : x (.inr j) <;> simp_all [exchangeFillingInputPhysicalTag]
  · intro h
    constructor
    · intro i
      obtain ⟨a, ha⟩ := h (.inl i)
      rw [← ha]
      rfl
    · intro j
      obtain ⟨a, ha⟩ := h (.inr j)
      rw [← ha]
      rfl

theorem measurableSet_exchangeFillingOrderedInputBranch : MeasurableSet (exchangeFillingOrderedInputBranch b c) := by
  rw [exchangeFillingOrderedInputBranch_eq_pi]
  apply MeasurableSet.univ_pi
  rintro (i | j)
  · exact measurableSet_range_inl
  · exact measurableSet_range_inr

/-- Insert the actual physical and auxiliary coordinates into the
corresponding labels of the ordered native branch. -/
def exchangeFillingEmbedOrderedInput (z : Configuration b × Configuration c) : Labels → Point :=
  Sum.elim (Sum.inl ∘ z.1) (Sum.inr ∘ z.2)

private theorem localExchangeSumVolume_restrict_physical :
    (localExchangeSumVolume b.side c.side).restrict (range (Sum.inl : Torus b.side → Point)) =
      (volume : Measure (Torus b.side)).map Sum.inl := by
  ext S hS
  rw [Measure.restrict_apply hS, localExchangeSumVolume, Measure.add_apply,
    Measure.map_apply measurable_inl (hS.inter measurableSet_range_inl),
    Measure.map_apply measurable_inr (hS.inter measurableSet_range_inl),
    Measure.map_apply measurable_inl hS, preimage_inter, preimage_inter]
  simp only [preimage_range, inter_univ]
  have hR : (Sum.inr : Torus c.side → Point) ⁻¹' range Sum.inl = ∅ := by
    ext x
    simp
  rw [hR, inter_empty, measure_empty, add_zero]

set_option maxHeartbeats 1000000 in
/-- Ordered product configurations carry exactly the original native
measure restricted to their species branch. -/
theorem measurePreserving_exchangeFillingEmbedOrderedInput :
    MeasurePreserving (exchangeFillingEmbedOrderedInput b c) ν
      ((μ).restrict (exchangeFillingOrderedInputBranch b c)) := by
  let μL := (volume : Measure (Torus b.side)).map (Sum.inl : Torus b.side → Point)
  let μR := (volume : Measure (Torus c.side)).map (Sum.inr : Torus c.side → Point)
  let A : Labels → Measure Point := Sum.elim (fun _ ↦ μL) (fun _ ↦ μR)
  let _ : IsFiniteMeasure (localExchangeSumVolume b.side c.side) := by
    unfold localExchangeSumVolume
    infer_instance
  let _ (i : Labels) : IsFiniteMeasure (A i) := by cases i <;> dsimp only [A, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hL : MeasurePreserving (fun x : Configuration b ↦ fun i ↦ (Sum.inl (x i) : Point))
      volume (Measure.pi fun _ : Fin b.particles ↦ μL) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨measurable_inl, rfl⟩
  have hR : MeasurePreserving (fun y : Configuration c ↦ fun j ↦ (Sum.inr (y j) : Point))
      volume (Measure.pi fun _ : Fin c.particles ↦ μR) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨measurable_inr, rfl⟩
  have hMap : MeasurePreserving (exchangeFillingEmbedOrderedInput b c) ν (Measure.pi A) :=
    (measurePreserving_sumPiEquivProdPi_symm A).comp (hL.prod hR)
  rw [exchangeFillingOrderedInputBranch_eq_pi, Measure.restrict_pi_pi]
  convert hMap using 2
  funext i
  cases i with
  | inl i => exact localExchangeSumVolume_restrict_physical b c
  | inr j =>
    exact exchangeFillingInputVolume_restrict_auxiliary (volume : Measure (Torus b.side))
      (volume : Measure (Torus c.side))

private def exchangeFillingOrderedInputProjection (x : Labels → Point) : Configuration b × Configuration c :=
  (exchangeFillingPhysicalConfiguration b c x, exchangeFillingAuxiliaryConfiguration b c x)

private theorem measurePreserving_exchangeFillingOrderedInputProjection :
    MeasurePreserving (exchangeFillingOrderedInputProjection b c)
      ((μ).restrict (exchangeFillingOrderedInputBranch b c)) ν := by
  let hE := measurePreserving_exchangeFillingEmbedOrderedInput b c
  have hP : Measurable (exchangeFillingOrderedInputProjection b c) :=
    (Measurable.of_eval fun i ↦ (measurable_id.sumElim measurable_const).comp (measurable_pi_apply (Sum.inl i))).prodMk
      (Measurable.of_eval fun j ↦ (measurable_const.sumElim measurable_id).comp (measurable_pi_apply (Sum.inr j)))
  refine ⟨hP, ?_⟩
  rw [← hE.map_eq, Measure.map_map hP hE.measurable]
  have hComp : exchangeFillingOrderedInputProjection b c ∘ exchangeFillingEmbedOrderedInput b c = id := by
    funext z
    rfl
  rw [hComp, Measure.map_id]

/-- Extend an ordered product wave by zero outside its species branch. -/
def exchangeFillingOrderedInputExtend (F : Configuration b × Configuration c → ℂ) : (Labels → Point) → ℂ :=
  (exchangeFillingOrderedInputBranch b c).indicator (F ∘ exchangeFillingOrderedInputProjection b c)

theorem memLp_exchangeFillingOrderedInputExtend {F : Configuration b × Configuration c → ℂ}
    (hF : MemLp F 2 ν) : MemLp (exchangeFillingOrderedInputExtend b c F) 2 μ :=
  (memLp_indicator_iff_restrict (measurableSet_exchangeFillingOrderedInputBranch b c)).2
    (hF.comp_measurePreserving (measurePreserving_exchangeFillingOrderedInputProjection b c))

private theorem exchangeFillingOrderedInputExtend_ae {F G : Configuration b × Configuration c → ℂ}
    (h : F =ᵐ[ν] G) : exchangeFillingOrderedInputExtend b c F =ᵐ[μ] exchangeFillingOrderedInputExtend b c G := by
  have hR := (measurePreserving_exchangeFillingOrderedInputProjection b c).quasiMeasurePreserving.ae h
  filter_upwards [(ae_restrict_iff' (measurableSet_exchangeFillingOrderedInputBranch b c)).1 hR] with x hx
  by_cases hB : x ∈ exchangeFillingOrderedInputBranch b c
  · simpa only [exchangeFillingOrderedInputExtend, indicator_of_mem hB, Function.comp_apply] using hx hB
  · simp only [exchangeFillingOrderedInputExtend, indicator_of_notMem hB]

private theorem norm_exchangeFillingOrderedInputExtend_toLp (F : Lp ℂ 2 ν) :
    ‖(memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp F)).toLp
      (exchangeFillingOrderedInputExtend b c F)‖ = ‖F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_toLp_complex_sq]
  have h (x : Labels → Point) : ‖exchangeFillingOrderedInputExtend b c F x‖ ^ 2 =
      (exchangeFillingOrderedInputBranch b c).indicator
        (fun z ↦ ‖F (exchangeFillingOrderedInputProjection b c z)‖ ^ 2) x := by
    by_cases hx : x ∈ exchangeFillingOrderedInputBranch b c <;>
      simp [exchangeFillingOrderedInputExtend, hx]
  simp_rw [h]
  rw [integral_indicator (measurableSet_exchangeFillingOrderedInputBranch b c)]
  have hF := norm_toLp_complex_sq (Lp.memLp F)
  rw [Lp.toLp_coeFn] at hF
  rw [hF]
  let hP := measurePreserving_exchangeFillingOrderedInputProjection b c
  have hMeas : AEStronglyMeasurable (fun x ↦ ‖F x‖ ^ 2) ν :=
    ((Lp.memLp F).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).aestronglyMeasurable
  have hM : AEStronglyMeasurable (fun x ↦ ‖F x‖ ^ 2)
      (((μ).restrict (exchangeFillingOrderedInputBranch b c)).map (exchangeFillingOrderedInputProjection b c)) :=
    hP.map_eq.symm ▸ hMeas
  exact ((integral_map hP.measurable.aemeasurable hM).symm).trans (by rw [hP.map_eq])

set_option maxHeartbeats 1400000 in
/-- The actual extension-by-zero is a linear isometry from the
Cartesian product wave to the native labelled position space. -/
def exchangeFillingOrderedInputIsometry : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap :=
    { toFun := fun F ↦ (memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp F)).toLp
        (exchangeFillingOrderedInputExtend b c F)
      map_add' := by
        intro F G
        apply Lp.ext
        filter_upwards [(memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp (F + G))).coeFn_toLp,
          (memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp F)).coeFn_toLp,
          (memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp G)).coeFn_toLp,
          exchangeFillingOrderedInputExtend_ae b c (Lp.coeFn_add F G), Lp.coeFn_add
            ((memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp F)).toLp _)
            ((memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp G)).toLp _)]
          with x hSum hF hG hExt hAdd
        rw [hSum, hExt, hAdd, Pi.add_apply, hF, hG]
        by_cases hx : x ∈ exchangeFillingOrderedInputBranch b c <;>
          simp [exchangeFillingOrderedInputExtend, hx]
      map_smul' := by
        intro r F
        apply Lp.ext
        filter_upwards [(memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp (r • F))).coeFn_toLp,
          (memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp F)).coeFn_toLp,
          exchangeFillingOrderedInputExtend_ae b c (Lp.coeFn_smul r F), Lp.coeFn_smul r
            ((memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp F)).toLp _)] with x hSum hF hExt hmul
        rw [RingHom.id_apply, hSum, hExt, hmul, Pi.smul_apply, hF]
        by_cases hx : x ∈ exchangeFillingOrderedInputBranch b c <;>
          simp [exchangeFillingOrderedInputExtend, hx] }
  norm_map' := norm_exchangeFillingOrderedInputExtend_toLp b c

/-- The isometric ordered embedding uses the pointwise native
extension on every representative of the tensor input state. -/
theorem exchangeFillingOrderedInputIsometry_ae (u : Lp ℂ 2 ν) {F : Configuration b × Configuration c → ℂ}
    (hF : u =ᵐ[ν] F) : exchangeFillingOrderedInputIsometry b c u =ᵐ[μ] exchangeFillingOrderedInputExtend b c F :=
  (memLp_exchangeFillingOrderedInputExtend b c (Lp.memLp u)).coeFn_toLp.trans
    (exchangeFillingOrderedInputExtend_ae b c hF)

end
end BoseEinstein
