import BoseEinstein.ExchangeFillingNativeManyChartTensor

/-! Exact placement of independent canonical configurations in the labelled input branches. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

variable {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ)

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Labels" => Σ s, Fin (k s)

/-- The original torus of each input species. -/
def inputSpeciesSide : Option C → SideLength
  | none => L
  | some _ => M

/-- The physical or auxiliary canonical sector with its actual particle number. -/
def inputSpeciesBox (s : Option C) : Box := ⟨k s, inputSpeciesSide L M s⟩

local notation "B" => inputSpeciesBox L M k
/-- The independent configurations before assigning global labels. -/
abbrev InputSpeciesConfigurations := ∀ s : Option C, Fin (k s) → Torus (inputSpeciesSide L M s)
local notation "Config" => InputSpeciesConfigurations L M k
/-- The product volume of the independent canonical configurations. -/
abbrev inputSpeciesConfigurationVolume : Measure Config :=
  Measure.pi (fun s : Option C ↦ Measure.pi (fun _ : Fin (k s) ↦ (volume : Measure (Torus (inputSpeciesSide L M s)))))
local notation "ν" => inputSpeciesConfigurationVolume L M k
local notation "μ" => Measure.pi (fun _ : Labels ↦ inputVolume C L M)

/-- A point on one actual torus, tagged by its physical or auxiliary identity. -/
def insertSpecies : (s : Option C) → Torus (inputSpeciesSide L M s) → InPoint
  | none, x => .inl x
  | some c, y => .inr (c, y)

/-- Recover the coordinates in the specified torus. This is only used on its branch. -/
def readSpecies : (s : Option C) → InPoint → Torus (inputSpeciesSide L M s)
  | none, .inl x => x
  | none, .inr _ => 0
  | some _, .inl _ => 0
  | some _, .inr (_, y) => y

/-- The identity of the original torus in an input position. -/
def inputTag : InPoint → Option C
  | .inl _ => none
  | .inr (c, _) => some c

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
@[simp] theorem inputTag_insertSpecies (s : Option C) (t : Torus (inputSpeciesSide L M s)) :
    inputTag L M (insertSpecies L M s t) = s := by cases s <;> rfl

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
@[simp] theorem readSpecies_insertSpecies (s : Option C) (t : Torus (inputSpeciesSide L M s)) :
    readSpecies L M s (insertSpecies L M s t) = t := by cases s <;> rfl

omit [Fintype C] in
theorem measurableEmbedding_insertSpecies (s : Option C) : MeasurableEmbedding (insertSpecies L M s) := by
  cases s with
  | none => exact ⟨Sum.inl_injective, measurable_inl, fun _ ↦ MeasurableSet.inl_image⟩
  | some c =>
    have h : MeasurableEmbedding (Sum.inr : C × Torus M → InPoint) :=
      ⟨Sum.inr_injective, measurable_inr, fun _ ↦ MeasurableSet.inr_image⟩
    exact h.comp (measurableEmbedding_prodMk_left c)

omit [Fintype C] [MeasurableSingletonClass C] in
theorem measurable_readSpecies (s : Option C) : Measurable (readSpecies L M s) := by
  cases s with
  | none => exact Measurable.sumElim measurable_id measurable_const
  | some c => exact Measurable.sumElim measurable_const measurable_snd

omit [MeasurableSingletonClass C] in
private theorem inputVolume_eq_speciesSum : inputVolume C L M =
    ∑ s : Option C, (volume : Measure (Torus (inputSpeciesSide L M s))).map (insertSpecies L M s) := by
  unfold inputVolume exchangeFillingWithSpectatorMeasure auxiliaryVolume
  rw [Fintype.sum_option, Measure.map_finset_sum' measurable_inr.aemeasurable]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact Measure.map_map measurable_inr (measurable_const.prodMk measurable_id)

private theorem inputVolume_restrict_species (s : Option C) :
    Measure.restrict (inputVolume C L M) (range (insertSpecies L M s)) =
      (volume : Measure (Torus (inputSpeciesSide L M s))).map (insertSpecies L M s) := by
  classical
  have hS := (measurableEmbedding_insertSpecies L M s).measurableSet_range
  rw [inputVolume_eq_speciesSum, ← Measure.sum_fintype, Measure.restrict_sum _ hS, Measure.sum_fintype,
    Finset.sum_eq_single s]
  · rw [Measure.restrict_map (measurableEmbedding_insertSpecies L M s).measurable hS,
      preimage_range, Measure.restrict_univ]
  · intro d _ hd
    rw [Measure.restrict_map (measurableEmbedding_insertSpecies L M d).measurable hS]
    have he : insertSpecies L M d ⁻¹' range (insertSpecies L M s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨y, hy⟩
      have hs : s = d := by simpa only [inputTag_insertSpecies] using congrArg (inputTag L M) hy
      exact hd hs.symm
    rw [he, Measure.restrict_empty, Measure.map_zero]
  · simp

/-- The rectangular position branch containing precisely the native ordered species assignment. -/
def inputSpeciesBranch : Set (Labels → InPoint) :=
  univ.pi fun i ↦ range (insertSpecies L M i.1)

theorem measurableSet_inputSpeciesBranch : MeasurableSet (inputSpeciesBranch L M k) :=
  MeasurableSet.univ_pi fun i ↦ (measurableEmbedding_insertSpecies L M i.1).measurableSet_range

/-- Relabel a product of independent canonical configurations as its ordered input assignment. -/
def embedInputSpecies (x : Config) (i : Labels) : InPoint :=
  insertSpecies L M i.1 (x i.1 i.2)

/-- Remove the tags in the ordered native input branch. -/
def projectInputSpecies (x : Labels → InPoint) (s : Option C) (i : Fin (k s)) :
    Torus (inputSpeciesSide L M s) :=
  readSpecies L M s (x ⟨s, i⟩)

set_option maxHeartbeats 1350000 in
theorem measurePreserving_embedInputSpecies :
    MeasurePreserving (embedInputSpecies L M k) ν (Measure.restrict μ (inputSpeciesBranch L M k)) := by
  let f := embedInputSpecies L M k
  let V (i : Labels) := (volume : Measure (Torus (inputSpeciesSide L M i.1))).map (insertSpecies L M i.1)
  have hf : Measurable f := Measurable.of_eval fun i ↦ (measurableEmbedding_insertSpecies L M i.1).measurable.comp
    ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
  have hV : Measure.restrict μ (inputSpeciesBranch L M k) = Measure.pi V := by
    unfold inputSpeciesBranch
    rw [Measure.restrict_pi_pi]
    congr 1
    funext i
    exact inputVolume_restrict_species L M i.1
  refine ⟨hf, ?_⟩
  rw [hV]
  symm
  apply Measure.pi_eq
  intro r hr
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hr)]
  have he : f ⁻¹' univ.pi r = univ.pi (fun s ↦ univ.pi (fun j : Fin (k s) ↦
      insertSpecies L M s ⁻¹' r ⟨s, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, f, embedInputSpecies]
    exact ⟨fun h s j ↦ h ⟨s, j⟩, fun h i ↦ h i.1 i.2⟩
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro s _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ ↦
    (Measure.map_apply (measurableEmbedding_insertSpecies L M s).measurable (hr ⟨s, j⟩)).symm

theorem measurePreserving_projectInputSpecies :
    MeasurePreserving (projectInputSpecies L M k) (Measure.restrict μ (inputSpeciesBranch L M k)) ν := by
  have hf : Measurable (projectInputSpecies L M k) := Measurable.of_eval fun s ↦ Measurable.of_eval fun j ↦
    (measurable_readSpecies L M s).comp (measurable_pi_apply (⟨s, j⟩ : Labels))
  refine ⟨hf, ?_⟩
  have he := measurePreserving_embedInputSpecies L M k
  rw [← he.map_eq, Measure.map_map hf he.measurable]
  rw [show projectInputSpecies L M k ∘ embedInputSpecies L M k = id by
    funext x s j
    exact readSpecies_insertSpecies L M s (x s j), Measure.map_id]

/-- Extend a canonical-sector product by zero to the original labelled volume. -/
def extendInputSpecies (U : Config → ℂ) : (Labels → InPoint) → ℂ :=
  (inputSpeciesBranch L M k).indicator (U ∘ projectInputSpecies L M k)

theorem memLp_extendInputSpecies {U : Config → ℂ} (hU : MemLp U 2 ν) :
    MemLp (extendInputSpecies L M k U) 2 μ :=
  (memLp_indicator_iff_restrict (measurableSet_inputSpeciesBranch L M k)).2
    (hU.comp_measurePreserving (measurePreserving_projectInputSpecies L M k))

private theorem extendInputSpecies_ae {U V : Config → ℂ} (h : U =ᵐ[ν] V) :
    extendInputSpecies L M k U =ᵐ[μ] extendInputSpecies L M k V := by
  have hR := (measurePreserving_projectInputSpecies L M k).quasiMeasurePreserving.ae h
  filter_upwards [(ae_restrict_iff' (measurableSet_inputSpeciesBranch L M k)).1 hR] with x hx
  by_cases hB : x ∈ inputSpeciesBranch L M k
  · simpa only [extendInputSpecies, indicator_of_mem hB, Function.comp_apply] using hx hB
  · simp only [extendInputSpecies, indicator_of_notMem hB]

set_option maxHeartbeats 1200000 in
/-- The branch extension is a linear isometry of the original finite product L² space. -/
def inputSpeciesExtension : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap :=
    { toFun := fun u ↦ (memLp_extendInputSpecies L M k (Lp.memLp u)).toLp (extendInputSpecies L M k u)
      map_add' := by
        intro u v
        let h (w : Lp ℂ 2 ν) := memLp_extendInputSpecies L M k (Lp.memLp w)
        apply Lp.ext
        filter_upwards [(h (u + v)).coeFn_toLp, (h u).coeFn_toLp, (h v).coeFn_toLp,
          extendInputSpecies_ae L M k (Lp.coeFn_add u v),
          Lp.coeFn_add ((h u).toLp _) ((h v).toLp _)] with x hSum hu hv he hAdd
        change (h (u + v)).toLp _ x = ((h u).toLp _ + (h v).toLp _) x
        rw [hSum, he, hAdd, Pi.add_apply, hu, hv]
        by_cases hx : x ∈ inputSpeciesBranch L M k <;> simp [extendInputSpecies, hx]
      map_smul' := by
        intro a u
        let h (w : Lp ℂ 2 ν) := memLp_extendInputSpecies L M k (Lp.memLp w)
        apply Lp.ext
        filter_upwards [(h (a • u)).coeFn_toLp, (h u).coeFn_toLp, extendInputSpecies_ae L M k (Lp.coeFn_smul a u),
          Lp.coeFn_smul a ((h u).toLp _)] with x hMul hu he hS
        change (h (a • u)).toLp _ x = (a • (h u).toLp _) x
        rw [hMul, he, hS, Pi.smul_apply, hu]
        by_cases hx : x ∈ inputSpeciesBranch L M k <;> simp [extendInputSpecies, hx] }
  norm_map' u := by
    change ‖(memLp_extendInputSpecies L M k (Lp.memLp u)).toLp (extendInputSpecies L M k u)‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_toLp_complex_sq]
    have h (x : Labels → InPoint) : ‖extendInputSpecies L M k u x‖ ^ 2 =
        (inputSpeciesBranch L M k).indicator (fun z ↦ ‖u (projectInputSpecies L M k z)‖ ^ 2) x := by
      by_cases hx : x ∈ inputSpeciesBranch L M k <;> simp [extendInputSpecies, hx]
    simp_rw [h]
    rw [integral_indicator (measurableSet_inputSpeciesBranch L M k)]
    have hu := norm_toLp_complex_sq (Lp.memLp u)
    rw [Lp.toLp_coeFn] at hu
    rw [hu]
    let hP := measurePreserving_projectInputSpecies L M k
    have hMeas : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ 2) ν :=
      ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).aestronglyMeasurable
    have hM : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ 2)
        (Measure.map (projectInputSpecies L M k) (Measure.restrict μ (inputSpeciesBranch L M k))) :=
      hP.map_eq.symm ▸ hMeas
    exact ((integral_map hP.measurable.aemeasurable hM).symm).trans (by rw [hP.map_eq])

theorem inputSpeciesExtension_ae (u : Lp ℂ 2 ν) (U : Config → ℂ) (hU : u =ᵐ[ν] U) :
    inputSpeciesExtension L M k u =ᵐ[μ] extendInputSpecies L M k U :=
  (memLp_extendInputSpecies L M k (Lp.memLp u)).coeFn_toLp.trans (extendInputSpecies_ae L M k hU)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
