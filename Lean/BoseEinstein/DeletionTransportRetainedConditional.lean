import BoseEinstein.DeletionTransportPairedGibbsWeight
import BoseEinstein.DeletionTransportExteriorConditionalCoordinates

/-! # The retained-position law of the paired open arms -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

variable {I O X : Type*} [Fintype I] [DecidableEq I]

/-- The allowed locations of a retained position after the unretained
positions have been exposed. -/
def deletionRetainedPositionMask (S : Finset I) (bad : X → X → Prop)
    (y : {i // i ∉ S} → X) : Set X :=
  {x | ∀ j, ¬ bad x (y j) ∧ ¬ bad (y j) x}

/-- The unary factor includes the already exposed unretained positions. -/
def deletionRetainedPositionUnary (S : Finset I) (bad : X → X → Prop)
    (f : I → X → ℝ) (y : {i // i ∉ S} → X) (i : S) : X → ℝ :=
  (deletionRetainedPositionMask S bad y).indicator (f i)

/-- The remaining hard edges test only pairs of retained positions. -/
def deletionRetainedPositionWeight (S : Finset I) (bad : X → X → Prop)
    [DecidableRel bad] (f : I → X → ℝ)
    (p : ({i // i ∉ S} → X) × (S → X)) : ℝ :=
  deletionPositionGibbsWeight (Finset.univ.filter fun e : S × S ↦ e.1 ≠ e.2)
    (deletionRetainedPositionUnary S bad f p.1) (fun x y ↦ if bad x y then 0 else 1) p.2

/-- The complete hard graph enforces separation of all distinct positions. -/
theorem deletionPositionGibbsWeight_complete_eq_indicator
    {A : Type*} [Fintype A] [DecidableEq A]
    (bad : X → X → Prop) [DecidableRel bad] (f : A → X → ℝ) (u : A → X) :
    deletionPositionGibbsWeight (Finset.univ.filter fun e : A × A ↦ e.1 ≠ e.2)
      f (fun x y ↦ if bad x y then 0 else 1) u =
      (if ∀ i j, i ≠ j → ¬ bad (u i) (u j) then ∏ i, f i (u i) else 0) := by
  classical
  unfold deletionPositionGibbsWeight
  split_ifs with h
  · rw [Finset.prod_eq_one (fun e he ↦ ite_eq_right (h _ _ (Finset.mem_filter.mp he).2)),
      mul_one]
  · push Not at h
    obtain ⟨i, j, hij, hbad⟩ := h
    have he : (i, j) ∈ Finset.univ.filter (fun e : A × A ↦ e.1 ≠ e.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    rw [Finset.prod_eq_zero he (f := fun e ↦ if bad (u e.1) (u e.2) then (0 : ℝ) else 1)
      (ite_eq_left hbad), mul_zero]

variable [MeasurableSpace X]

/-- At fixed unretained positions, the joint weight is the product of their
weight and the Gibbs weight on the retained positions with the fixed masks. -/
theorem deletionPositionGibbsWeight_split_retained (S : Finset I)
    (bad : X → X → Prop) [DecidableRel bad] (f : I → X → ℝ)
    (y : {i // i ∉ S} → X) (v : S → X) :
    deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
        f (fun x y ↦ if bad x y then 0 else 1) ((splitConfinedGroups (fun _ ↦ X) S).symm (y, v)) =
      deletionPositionGibbsWeight
        (Finset.univ.filter fun e : {i // i ∉ S} × {i // i ∉ S} ↦ e.1 ≠ e.2)
        (fun i ↦ f i) (fun x y ↦ if bad x y then 0 else 1) y *
        deletionRetainedPositionWeight S bad f (y, v) := by
  classical
  let u := (splitConfinedGroups (fun _ ↦ X) S).symm (y, v)
  have hOut (i : {i // i ∉ S}) : u i = y i := by
    simp [u, splitConfinedGroups, MeasurableEquiv.prodComm, i.property]
  have hIn (i : S) : u i = v i := by
    simp [u, splitConfinedGroups, MeasurableEquiv.prodComm, i.property]
  have hSplit :
      (∀ i j, i ≠ j → ¬ bad (u i) (u j)) ↔
        (∀ i j, i ≠ j → ¬ bad (y i) (y j)) ∧
        (∀ i j, i ≠ j → ¬ bad (v i) (v j)) ∧
        (∀ i, v i ∈ deletionRetainedPositionMask S bad y) := by
    constructor
    · intro h
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
      · simpa only [hOut] using h i j (fun he ↦ hij (Subtype.ext he))
      · simpa only [hIn] using h i j (fun he ↦ hij (Subtype.ext he))
      · have hne : (i : I) ≠ (j : I) := fun he ↦ j.property (he ▸ i.property)
        exact ⟨by simpa only [hIn, hOut] using h i j hne,
          by simpa only [hOut, hIn] using h j i hne.symm⟩
    · rintro ⟨hout, hin, hcross⟩ i j hij
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simpa only [hIn ⟨i, hi⟩, hIn ⟨j, hj⟩] using
          hin ⟨i, hi⟩ ⟨j, hj⟩ (fun he ↦ hij (congrArg Subtype.val he))
      · simpa only [hIn ⟨i, hi⟩, hOut ⟨j, hj⟩] using (hcross ⟨i, hi⟩ ⟨j, hj⟩).1
      · simpa only [hOut ⟨i, hi⟩, hIn ⟨j, hj⟩] using (hcross ⟨j, hj⟩ ⟨i, hi⟩).2
      · simpa only [hOut ⟨i, hi⟩, hOut ⟨j, hj⟩] using
          hout ⟨i, hi⟩ ⟨j, hj⟩ (fun he ↦ hij (congrArg Subtype.val he))
  have hProd : (∏ i, f i (u i)) = (∏ i : {i // i ∉ S}, f i (y i)) * ∏ i : S, f i (v i) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : I ↦ i ∈ S), mul_comm]
    have hI : Subtype.fintype (fun i : I ↦ i ∈ S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
    rw [hI]
    simp only [hOut, hIn]
  change deletionPositionGibbsWeight _ _ _ u = _
  unfold deletionRetainedPositionWeight
  simp only [deletionPositionGibbsWeight_complete_eq_indicator, hSplit, hProd]
  by_cases ho : ∀ i j, i ≠ j → ¬ bad (y i) (y j)
  · by_cases hi : ∀ i j, i ≠ j → ¬ bad (v i) (v j)
    · by_cases hc : ∀ i, v i ∈ deletionRetainedPositionMask S bad y
      · rw [ite_eq_left ⟨ho, hi, hc⟩, ite_eq_left ho, ite_eq_left hi]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hc i) (f i)).symm
      · obtain ⟨i, hi'⟩ := not_forall.mp hc
        have hz : deletionRetainedPositionUnary S bad f y i (v i) = 0 :=
          Set.indicator_of_notMem hi' _
        have hZero : (∏ i : S, deletionRetainedPositionUnary S bad f y i (v i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hz
        rw [ite_eq_right fun h ↦ hc h.2.2, ite_eq_left ho, ite_eq_left hi, hZero, mul_zero]
    · rw [ite_eq_right fun h ↦ hi h.2.1, ite_eq_right hi, mul_zero]
  · rw [ite_eq_right fun h ↦ ho h.1, ite_eq_right ho, zero_mul]

private theorem measurable_deletionPositionGibbsWeight'
    {A : Type*} [Fintype A] [DecidableEq A] (T : Finset (A × A))
    (f : A → X → ℝ) (H : X → X → ℝ) (hf : ∀ i, Measurable (f i))
    (hH : Measurable (Function.uncurry H)) :
    Measurable (deletionPositionGibbsWeight T f H) := by
  have hCoord (i : A) : Measurable (fun u : A → X ↦ u i) := measurable_pi_apply i
  unfold deletionPositionGibbsWeight
  exact (Finset.measurable_prod _ (fun i _ ↦ (hf i).comp (hCoord i))).mul
    (Finset.measurable_prod T (fun e _ ↦ hH.comp ((hCoord e.1).prodMk (hCoord e.2))))

omit [DecidableEq I] in
private theorem measurableSet_deletionRetainedPositionMask_preimage
    {W : Type*} [MeasurableSpace W] (S : Finset I) (bad : X → X → Prop)
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2})
    {x : W → X} {y : W → {i // i ∉ S} → X}
    (hx : Measurable x) (hy : ∀ j, Measurable (fun w ↦ y w j)) :
    MeasurableSet {w | x w ∈ deletionRetainedPositionMask S bad (y w)} := by
  have hEq : {w | x w ∈ deletionRetainedPositionMask S bad (y w)} =
      ⋂ j : {j // j ∉ S}, ((fun w ↦ (x w, y w j)) ⁻¹' {q : X × X | bad q.1 q.2})ᶜ ∩
        ((fun w ↦ (y w j, x w)) ⁻¹' {q : X × X | bad q.1 q.2})ᶜ := by
    ext w
    simp [deletionRetainedPositionMask]
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦ (hx.prodMk (hy j) hBad).compl.inter
    ((hy j).prodMk hx hBad).compl

private theorem measurable_deletionRetainedPositionWeight (S : Finset I)
    (bad : X → X → Prop) [DecidableRel bad]
    (hBad : MeasurableSet {p : X × X | bad p.1 p.2})
    (f : I → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (deletionRetainedPositionWeight S bad f) := by
  have hv (i : S) : Measurable (fun p : ({i // i ∉ S} → X) × (S → X) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hy (j : {i // i ∉ S}) :
      Measurable (fun p : ({i // i ∉ S} → X) × (S → X) ↦ p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hMask (i : S) : MeasurableSet
      {p : ({i // i ∉ S} → X) × (S → X) | p.2 i ∈ deletionRetainedPositionMask S bad p.1} :=
    measurableSet_deletionRetainedPositionMask_preimage S bad hBad (hv i) hy
  have hH : Measurable (Function.uncurry fun x y ↦ if bad x y then (0 : ℝ) else 1) :=
    measurable_const.piecewise hBad measurable_const
  unfold deletionRetainedPositionWeight deletionPositionGibbsWeight
  exact (Finset.measurable_prod (Finset.univ : Finset S) (fun i _ ↦
    ((hf i).comp (hv i)).indicator (hMask i))).mul
    (Finset.measurable_prod (Finset.univ.filter fun e : S × S ↦ e.1 ≠ e.2)
      (fun e _ ↦ hH.comp ((hv e.1).prodMk (hv e.2))))

private theorem deletionRetainedNormalizedDensity_eq (μ : Measure X) (S : Finset I)
    (bad : X → X → Prop) [DecidableRel bad] (f : I → X → ℝ) (y : {i // i ∉ S} → X)
    (hZ : 0 < ∫ v, deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
      f (fun x y ↦ if bad x y then 0 else 1) ((splitConfinedGroups (fun _ ↦ X) S).symm (y, v))
      ∂(Measure.pi fun _ : S ↦ μ)) (v : S → X) :
    deletionNormalizedDensity (Measure.pi fun _ : S ↦ μ)
        (fun w ↦ deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
          f (fun x y ↦ if bad x y then 0 else 1) ((splitConfinedGroups (fun _ ↦ X) S).symm (y, w))) v =
      deletionNormalizedDensity (Measure.pi fun _ : S ↦ μ)
        (fun w ↦ deletionRetainedPositionWeight S bad f (y, w)) v := by
  let c := deletionPositionGibbsWeight
    (Finset.univ.filter fun e : {i // i ∉ S} × {i // i ∉ S} ↦ e.1 ≠ e.2)
    (fun i ↦ f i) (fun x y ↦ if bad x y then (0 : ℝ) else 1) y
  let g (w : S → X) := deletionRetainedPositionWeight S bad f (y, w)
  have hFactor (w : S → X) :
      deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
        f (fun x y ↦ if bad x y then 0 else 1) ((splitConfinedGroups (fun _ ↦ X) S).symm (y, w)) =
      c * g w := deletionPositionGibbsWeight_split_retained S bad f y w
  simp only [hFactor, integral_const_mul] at hZ
  have hc : c ≠ 0 := (mul_ne_zero_iff.mp hZ.ne').1
  simp only [deletionNormalizedDensity, hFactor, integral_const_mul, mul_div_mul_left _ _ hc]
  rfl

/-- The probability density of the paired positions at a fixed pairing. -/
def openArmPairedPositionMeasure (μ : Measure X) (p : I ≃ O) (fixed : Set X)
    (bad : X → X → Prop) (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞) : Measure (I → X) :=
  let μI := Measure.pi (fun _ : I ↦ μ)
  let d := openArmPairedDensity p fixed {q : X × X | ¬ bad q.1 q.2} k l
  μI.withDensity fun u ↦ d u / ∫⁻ v, d v ∂μI

/-- At fixed pairing and fixed data, the paired-position law disintegrates
into the unretained marginal and the retained Gibbs law. -/
theorem openArmPairedMeasure_map_split_retained (μ : Measure X) [IsFiniteMeasure μ]
    (S : Finset I) (p : I ≃ O) (fixed : Set X) (bad : X → X → Prop) [DecidableRel bad]
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞)
    (hFixed : MeasurableSet fixed) (hBad : MeasurableSet {q : X × X | bad q.1 q.2})
    (hk : ∀ i, Measurable (k i)) (hl : ∀ j, Measurable (l j))
    (hkFin : ∀ i x, k i x ≠ ∞) (hlFin : ∀ j x, l j x ≠ ∞)
    (hInt : ∀ i, Integrable (openArmPairedUnary p fixed k l i) μ)
    (hZ : 0 < ∫ u, deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
      (openArmPairedUnary p fixed k l) (fun x y ↦ if bad x y then 0 else 1) u
      ∂(Measure.pi fun _ : I ↦ μ)) :
    let μS := Measure.pi (fun _ : S ↦ μ)
    let split := splitConfinedGroups (fun _ ↦ X) S
    (openArmPairedPositionMeasure μ p fixed bad k l).map split =
      ((openArmPairedPositionMeasure μ p fixed bad k l).map (Prod.fst ∘ split)) ⊗ₘ
        (deletionExteriorConditional μS (deletionRetainedPositionWeight S bad
          (openArmPairedUnary p fixed k l))) := by
  intro μS split
  let ν := Measure.pi (fun _ : {i // i ∉ S} ↦ μ)
  let μI := Measure.pi (fun _ : I ↦ μ)
  let f := openArmPairedUnary p fixed k l
  let F := deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
      f (fun x y ↦ if bad x y then 0 else 1)
  let G := deletionRetainedPositionWeight S bad f
  have hf (i : I) : Measurable (f i) :=
    ((hk i).ennreal_toReal.mul (hl (p i)).ennreal_toReal).indicator hFixed
  have hf₀ (i : I) (x : X) : 0 ≤ f i x :=
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _
  have hH : Measurable (Function.uncurry fun x y ↦ if bad x y then (0 : ℝ) else 1) :=
    measurable_const.piecewise hBad measurable_const
  have hF : Measurable F := measurable_deletionPositionGibbsWeight' _ _ _ hf hH
  have hBounds (u : I → X) : 0 ≤ F u ∧ F u ≤ ∏ i, f i (u i) := by
    rw [show F u = _ from deletionPositionGibbsWeight_complete_eq_indicator bad f u]
    split_ifs
    · exact ⟨Finset.prod_nonneg (fun i _ ↦ hf₀ i _), le_rfl⟩
    · exact ⟨le_rfl, Finset.prod_nonneg (fun i _ ↦ hf₀ i _)⟩
  have hFInt : Integrable F μI :=
    (Integrable.fintype_prod_dep hInt).mono_nonneg hF.aestronglyMeasurable
      (Eventually.of_forall (fun u ↦ (hBounds u).1)) (Eventually.of_forall (fun u ↦ (hBounds u).2))
  have hDensity (u : I → X) : openArmPairedDensity p fixed {q : X × X | ¬ bad q.1 q.2} k l u =
      ENNReal.ofReal (F u) :=
    openArmPairedDensity_eq_positionGibbsWeight p fixed bad k l u (fun i ↦ hkFin i _) (fun i ↦ hlFin _ _)
  have hLaw : openArmPairedPositionMeasure μ p fixed bad k l =
      μI.withDensity (fun u ↦ ENNReal.ofReal (deletionNormalizedDensity μI F u)) := by
    unfold openArmPairedPositionMeasure
    simp only [hDensity, deletionNormalizedDensity]
    change μI.withDensity (fun u ↦ ENNReal.ofReal (F u) / ∫⁻ v, ENNReal.ofReal (F v) ∂μI) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hFInt (Eventually.of_forall fun u ↦ (hBounds u).1)]
    congr 1
    funext u
    exact (ENNReal.ofReal_div_of_pos hZ).symm
  have hSplit := deletionExteriorMeasure_compProd_eq_map_splitConfinedGroups
    S (fun _ : I ↦ μ) hF (fun u ↦ (hBounds u).1) hFInt
  have hFS : Measurable (F ∘ split.symm) := hF.comp split.symm.measurable
  have hGS : Measurable G := measurable_deletionRetainedPositionWeight S bad hBad f hf
  have hPart := deletionExteriorMeasure_ae_partition_pos ν μS hFS
    (fun w ↦ (hBounds (split.symm w)).1)
  have hMarg : (openArmPairedPositionMeasure μ p fixed bad k l).map (Prod.fst ∘ split) =
      deletionExteriorMeasure ν μS (F ∘ split.symm) := by
    rw [← Measure.map_map measurable_fst split.measurable, hLaw, ← hSplit]
    exact deletionExteriorMeasure_compProd_map_fst ν μS hFS (fun w ↦ (hBounds (split.symm w)).1) hPart
  rw [hMarg, hLaw, ← hSplit]
  apply Measure.compProd_congr
  filter_upwards [hPart] with y hy
  rw [deletionExteriorConditional_apply μS hFS, deletionExteriorConditional_apply μS hGS]
  congr 1
  funext v
  exact congrArg ENNReal.ofReal (deletionRetainedNormalizedDensity_eq μ S bad f y hy v)

/-- The exterior marginal is concentrated on sections where the retained
partition and every masked one-body partition are positive. -/
theorem deletionRetainedPositionWeight_ae_positive_partitions (μ : Measure X) [IsFiniteMeasure μ]
    (S : Finset I) (bad : X → X → Prop) [DecidableRel bad]
    (hBad : MeasurableSet {q : X × X | bad q.1 q.2}) (f : I → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i x, 0 ≤ f i x) (hInt : ∀ i, Integrable (f i) μ) :
    let ν := Measure.pi (fun _ : {i // i ∉ S} ↦ μ)
    let μS := Measure.pi (fun _ : S ↦ μ)
    let F := deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
      f (fun x y ↦ if bad x y then 0 else 1)
    ∀ᵐ y ∂deletionExteriorMeasure ν μS (F ∘ (splitConfinedGroups (fun _ ↦ X) S).symm),
      (0 < ∫ v, deletionRetainedPositionWeight S bad f (y, v) ∂μS) ∧
        ∀ i : S, 0 < ∫ x, deletionRetainedPositionUnary S bad f y i x ∂μ := by
  intro ν μS F
  let split := splitConfinedGroups (fun _ ↦ X) S
  let H (x y : X) : ℝ := if bad x y then 0 else 1
  have hH : Measurable (Function.uncurry H) := measurable_const.piecewise hBad measurable_const
  have hH₀ (x y : X) : 0 ≤ H x y := by unfold H; split <;> norm_num
  have hF₀ (u : I → X) : 0 ≤ F u :=
    mul_nonneg (Finset.prod_nonneg (fun i _ ↦ hf₀ i _)) (Finset.prod_nonneg (fun _ _ ↦ hH₀ _ _))
  have hMeas : Measurable (F ∘ split.symm) :=
    (measurable_deletionPositionGibbsWeight' _ f H hf hH).comp split.symm.measurable
  filter_upwards [deletionExteriorMeasure_ae_partition_pos ν μS hMeas
    (fun b ↦ hF₀ (split.symm b))] with y hy
  let c := deletionPositionGibbsWeight
    (Finset.univ.filter fun e : {i // i ∉ S} × {i // i ∉ S} ↦ e.1 ≠ e.2)
    (fun i ↦ f i) H y
  have hc₀ : 0 ≤ c :=
    mul_nonneg (Finset.prod_nonneg (fun i _ ↦ hf₀ i _)) (Finset.prod_nonneg (fun _ _ ↦ hH₀ _ _))
  have hFactor (v : S → X) : F (split.symm (y, v)) = c * deletionRetainedPositionWeight S bad f (y, v) :=
    deletionPositionGibbsWeight_split_retained S bad f y v
  change 0 < ∫ v, F (split.symm (y, v)) ∂μS at hy
  simp only [hFactor, integral_const_mul] at hy
  have hz := pos_of_mul_pos_right hy hc₀
  refine ⟨hz, fun i ↦ ?_⟩
  let g := deletionRetainedPositionUnary S bad f y
  have hMask : MeasurableSet (deletionRetainedPositionMask S bad y) :=
    measurableSet_deletionRetainedPositionMask_preimage S bad hBad
      (x := id) (y := fun _ : X ↦ y) measurable_id (fun _ ↦ measurable_const)
  have hg₀ (j : S) (x : X) : 0 ≤ g j x := Set.indicator_nonneg (fun z _ ↦ hf₀ j z) x
  have hBounds (v : S → X) : 0 ≤ deletionRetainedPositionWeight S bad f (y, v) ∧
      deletionRetainedPositionWeight S bad f (y, v) ≤ ∏ j, g j (v j) := by
    unfold deletionRetainedPositionWeight
    rw [deletionPositionGibbsWeight_complete_eq_indicator]
    split_ifs
    · exact ⟨Finset.prod_nonneg (fun j _ ↦ hg₀ j _), le_rfl⟩
    · exact ⟨le_rfl, Finset.prod_nonneg (fun j _ ↦ hg₀ j _)⟩
  have hProdInt : Integrable (fun v : S → X ↦ ∏ j, g j (v j)) μS :=
    Integrable.fintype_prod_dep fun j ↦ (hInt j).indicator hMask
  have hProd := hz.trans_le (integral_mono_of_nonneg (Eventually.of_forall fun v ↦ (hBounds v).1)
    hProdInt (Eventually.of_forall fun v ↦ (hBounds v).2))
  rw [integral_fintype_prod_eq_prod g] at hProd
  have hi : (∫ x, g i x ∂μ) ≠ 0 := fun hi ↦ hProd.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  exact lt_of_le_of_ne (integral_nonneg (hg₀ i)) hi.symm

/-- Normalizing every masked unary factor leaves the conditional Gibbs law
unchanged whenever those one-body partition integrals are positive. -/
theorem deletionExteriorConditional_retained_eq_of_normalize_unaries
    (μ : Measure X) [IsFiniteMeasure μ] (S : Finset I)
    (bad : X → X → Prop) [DecidableRel bad]
    (hBad : MeasurableSet {q : X × X | bad q.1 q.2}) (f : I → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (y : {i // i ∉ S} → X)
    (hZ : ∀ i : S, 0 < ∫ x, deletionRetainedPositionUnary S bad f y i x ∂μ) :
    let μS := Measure.pi (fun _ : S ↦ μ)
    let h (i : S) := deletionNormalizedDensity μ (deletionRetainedPositionUnary S bad f y i)
    let W := deletionPositionGibbsWeight (Finset.univ.filter fun e : S × S ↦ e.1 ≠ e.2)
      h (fun x y ↦ if bad x y then 0 else 1)
    deletionExteriorConditional μS (deletionRetainedPositionWeight S bad f) y =
      μS.withDensity (fun v ↦ ENNReal.ofReal (deletionNormalizedDensity μS W v)) := by
  intro μS h W
  let c := ∏ i : S, ∫ x, deletionRetainedPositionUnary S bad f y i x ∂μ
  have hc : c ≠ 0 := (Finset.prod_pos (fun i _ ↦ hZ i)).ne'
  have hW (v : S → X) : W v = deletionRetainedPositionWeight S bad f (y, v) / c := by
    simp only [W, deletionRetainedPositionWeight, deletionPositionGibbsWeight, h,
      deletionNormalizedDensity, Finset.prod_div_distrib, c, div_mul_eq_mul_div]
  rw [deletionExteriorConditional_apply μS (measurable_deletionRetainedPositionWeight S bad hBad f hf)]
  congr 1
  funext v
  simp only [deletionNormalizedDensity, hW, integral_div, div_div_div_cancel_right₀ hc]

omit [DecidableEq I] in
/-- Once the pairing is fixed, retention is decided by the two arm anchors. -/
def openArmRetainedLabels (L : SideLength) (p : I ≃ O)
    (incoming : I → Torus L) (outgoing : O → Torus L) (r : ℝ) : Finset I :=
  Finset.univ.filter fun i ↦ torusDistance L (incoming i) (outgoing (p i)) ≤ r

omit [Fintype I] [DecidableEq I] in
/-- On the torus the fixed mask excludes exactly the union of the hard-core
balls about the unretained positions. -/
theorem deletionRetainedPositionMask_torus (L : SideLength) (S : Finset I)
    (y : {i // i ∉ S} → Torus L) (s : ℝ) :
    deletionRetainedPositionMask S (fun x z ↦ torusDistance L x z ≤ s) y =
      (⋃ j : {i // i ∉ S}, deletionTorusExclusionBall L (y j) s)ᶜ := by
  ext x
  simp [deletionRetainedPositionMask, deletionTorusExclusionBall, torusDistance_comm L x]

omit [Fintype I] [DecidableEq I] in
/-- If the fixed-data mask excludes the exposed phase-zero vertices,
the retained unary factor excludes those vertices and the unretained positions. -/
theorem deletionRetainedPositionUnary_openArmPairedUnary_torus {A : Type*}
    (L : SideLength) (S : Finset I) (p : I ≃ O) (fixedPositions : A → Torus L)
    (y : {i // i ∉ S} → Torus L) (s : ℝ) (k : I → Torus L → ℝ≥0∞)
    (l : O → Torus L → ℝ≥0∞) (i : S) :
    deletionRetainedPositionUnary S (fun x z ↦ torusDistance L x z ≤ s)
      (openArmPairedUnary p (⋃ j, deletionTorusExclusionBall L (fixedPositions j) s)ᶜ k l) y i =
    ((⋃ j, deletionTorusExclusionBall L (fixedPositions j) s) ∪
      ⋃ j, deletionTorusExclusionBall L (y j) s)ᶜ.indicator
        (fun x ↦ (k i x).toReal * (l (p i) x).toReal) := by
  rw [deletionRetainedPositionUnary, deletionRetainedPositionMask_torus, openArmPairedUnary,
    Set.indicator_indicator, Set.inter_comm, ← Set.compl_union]

omit [Fintype I] in
/-- The retained Gibbs weight uses only nearby retained anchors whenever
the original unary factors lie in their radius 6r regions. -/
theorem deletionRetainedPositionWeight_torusAnchorEdges
    (L : SideLength) (S : Finset I) (anchor : I → Torus L) (r s : ℝ)
    (f : I → Torus L → ℝ) (y : {i // i ∉ S} → Torus L) (v : S → Torus L)
    (hSupport : ∀ i x, f i x ≠ 0 → torusDistance L (anchor i) x ≤ 6 * r) :
    deletionRetainedPositionWeight S (fun x z ↦ torusDistance L x z ≤ s) f (y, v) =
      deletionPositionGibbsWeight (deletionTorusAnchorEdges L (fun i : S ↦ anchor i) r s)
        (deletionRetainedPositionUnary S (fun x z ↦ torusDistance L x z ≤ s) f y)
        (fun x z ↦ if torusDistance L x z ≤ s then 0 else 1) v := by
  classical
  let g := deletionRetainedPositionUnary S (fun x z ↦ torusDistance L x z ≤ s) f y
  have hg (i : S) (x : Torus L) (hx : g i x ≠ 0) : torusDistance L (anchor i) x ≤ 6 * r := by
    apply hSupport i x
    intro h
    apply hx
    by_cases hm : x ∈ deletionRetainedPositionMask S (fun x z ↦ torusDistance L x z ≤ s) y
    · simp only [g, deletionRetainedPositionUnary, Set.indicator_of_mem hm, h]
    · exact Set.indicator_of_notMem hm _
  have hEq := (deletionPositionGibbsWeight_torusAnchorEdges L (fun i : S ↦ anchor i) g r s hg v).symm
  unfold deletionRetainedPositionWeight
  convert hEq using 2
  ext e
  simp

omit [DecidableEq I] in
/-- The original names keep their reference law after changing to paired
positions. In particular, a uniform reference law gives independent uniform
names after exposing any function of the paired positions. -/
theorem openArmPairedPositionMeasure_prod_names
    {M : Type*} [Fintype M] [MeasurableSpace (M ≃ I)] [MeasurableSingletonClass (M ≃ I)]
    (η : Measure (M ≃ I)) [IsFiniteMeasure η] (μ : Measure X) [IsFiniteMeasure μ]
    (p : I ≃ O) (fixed : Set X) (bad : X → X → Prop)
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞)
    (hFixed : MeasurableSet fixed) (hBad : MeasurableSet {q : X × X | bad q.1 q.2})
    (hk : ∀ i, Measurable (k i)) (hl : ∀ j, Measurable (l j)) :
    let sep := {q : X × X | ¬ bad q.1 q.2}
    let d := openArmPairedDensity p fixed sep k l
    let z := ∫⁻ v, d v ∂(Measure.pi fun _ : I ↦ μ)
    let assign := fun a : (M ≃ I) × (M → X) ↦
      (openArmClosedAllowed fixed sep).indicator
        (fun u ↦ (∏ j, k (a.1 j) (u j)) * (∏ j, l ((a.1.trans p) j) (u j))) a.2
    ((η.prod (Measure.pi fun _ : M ↦ μ)).withDensity fun a ↦ assign a / z).map
      (fun a ↦ (a.1, openArmPairedPositions a.1 a.2)) =
      η.prod (openArmPairedPositionMeasure μ p fixed bad k l) := by
  classical
  intro sep d z assign
  let μM := Measure.pi (fun _ : M ↦ μ)
  let μI := Measure.pi (fun _ : I ↦ μ)
  let T (a : (M ≃ I) × (M → X)) := (a.1, openArmPairedPositions a.1 a.2)
  have hT : Measurable T := measurable_from_prod_countable_right fun a ↦
    measurable_const.prodMk (openArmPairedPositions (X := X) a).measurable
  have hPres : MeasurePreserving T (η.prod μM) (η.prod μI) := by
    refine ⟨hT, ?_⟩
    ext t ht
    rw [Measure.map_apply hT ht, Measure.prod_apply (hT ht), Measure.prod_apply ht]
    apply lintegral_congr
    intro a
    have ha : MeasurePreserving (openArmPairedPositions (X := X) a) μM μI :=
      measurePreserving_piCongrLeft (fun _ : I ↦ μ) a
    rw [← ha.map_eq, Measure.map_apply ha.measurable (measurable_prodMk_left ht)]
    rfl
  have hD : Measurable d := measurable_openArmPairedDensity p hFixed hBad.compl k l hk hl
  have hPull : (fun a ↦ assign a / z) = (fun a : (M ≃ I) × (I → X) ↦ d a.2 / z) ∘ T := by
    funext a
    change assign a / z = d (openArmPairedPositions a.1 a.2) / z
    congr 1
    have hPair : a.1.symm.trans (a.1.trans p) = p := by ext i; simp
    exact (hPair ▸ openArmPairedDensity_comp_assignments a.1 (a.1.trans p) fixed sep k l a.2).symm
  change ((η.prod μM).withDensity fun a ↦ assign a / z).map T =
    η.prod (μI.withDensity fun u ↦ d u / z)
  have hMeas : Measurable (fun a : (M ≃ I) × (I → X) ↦ d a.2 / z) :=
    (hD.div_const z).comp measurable_snd
  rw [hPull, map_withDensity_comp_of_preserving hPres hMeas,
    prod_withDensity_right (hD.div_const z)]

end
end BoseEinstein
