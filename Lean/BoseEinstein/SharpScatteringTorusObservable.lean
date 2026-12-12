import BoseEinstein.LocalScatteringObservableSectors
import BoseEinstein.SharpScatteringPairFormSlice
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The isolated scattering observable on the position torus
-/

namespace BoseEinstein

open Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

/-- The contribution of one distinguished coordinate to the physical shell form. -/
def torusScatteringObservableIntegrand (L : SideLength) {n : ℕ} (i : Fin (n + 1))
    (l : ℝ) (μr : Measure ℝ) (ψ : Configuration (localTorusSliceBox L n) → ℂ)
    (Y : Fin n → Torus L) : ℝ :=
  ∑ j ∈ isolatedTorusScatteringPartners L Finset.univ Y l,
    ‖∫ x, torusScatteringSlice L i Y (Y j) ψ x ∂scatteringShellLaw μr‖ ^ 2

/-- The isolated shell form summed over distinguished coordinates. -/
def torusScatteringObservable (L : SideLength) {n : ℕ} (l : ℝ) (μr : Measure ℝ)
    (ψ : Configuration (localTorusSliceBox L n) → ℂ) : ℝ :=
  ∑ i : Fin (n + 1), ∫ Y : Fin n → Torus L,
    torusScatteringObservableIntegrand L i l μr ψ Y

/-- Ordered pairs whose torus distance rules out isolation. -/
def torusScatteringExclusion (L : SideLength) (l : ℝ) : Set (Torus L × Torus L) :=
  {p | torusDistance L p.1 p.2 ≤ 2 * l}

theorem measurableSet_torusScatteringExclusion (L : SideLength) (l : ℝ) :
    MeasurableSet (torusScatteringExclusion L l) :=
  measurableSet_le (continuous_torusDistance L).measurable measurable_const

theorem mem_isolatedTorusScatteringPartners_iff {ι : Type*} [Fintype ι]
    (L : SideLength) (l : ℝ) (Y : ι → Torus L) (j : ι) :
    j ∈ isolatedTorusScatteringPartners L Finset.univ Y l ↔
      Y ∈ isolatedShellConfigurations univ (torusScatteringExclusion L l) j := by
  simp only [isolatedTorusScatteringPartners, Finset.mem_filter, Finset.mem_univ, true_and,
    true_implies, isolatedShellConfigurations, torusScatteringExclusion, Set.mem_ofPred_eq,
    mem_univ, not_le]
  exact ⟨fun h k ↦ h k k.property, fun h k hk ↦ h ⟨k, hk⟩⟩

theorem measurable_torusScatteringObservableIntegrand (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (l : ℝ) (μr : Measure ℝ) [IsProbabilityMeasure μr]
    {ψ : Configuration (localTorusSliceBox L n) → ℂ} (hψ : Measurable ψ) :
    Measurable (torusScatteringObservableIntegrand L i l μr ψ) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Torus L) i).symm
  have hSlice (j : Fin n) : Measurable (fun p : Position × (Fin n → Torus L) ↦
      torusScatteringSlice L i p.2 (p.2 j) ψ p.1) := by
    have hp : Measurable (fun p : Position × (Fin n → Torus L) ↦
        torusProjectLocalPosition L (p.2 j) p.1) := by
      apply measurable_pi_iff.mpr
      intro d
      exact (((AddCircle.continuous_mk' L.val).comp
        ((PiLp.continuous_apply 2 _ d).comp continuous_fst)).add
          ((continuous_apply d).comp ((continuous_apply j).comp continuous_snd))).measurable
    exact hψ.comp (e.measurable.comp (hp.prodMk measurable_snd))
  unfold torusScatteringObservableIntegrand isolatedTorusScatteringPartners
  simp only [Finset.sum_filter]
  apply Finset.measurable_fun_sum
  intro j _
  refine Measurable.ite ?_ ((hSlice j).stronglyMeasurable.integral_prod_left'.measurable.norm.pow_const 2)
    measurable_const
  have hSet :
      {Y : Fin n → Torus L | ∀ k ∈ Finset.univ, k ≠ j → 2 * l < torusDistance L (Y j) (Y k)} =
        isolatedShellConfigurations univ (torusScatteringExclusion L l) j := by
    ext Y
    simpa only [isolatedTorusScatteringPartners, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
      using mem_isolatedTorusScatteringPartners_iff L l Y j
  rw [hSet]
  exact measurableSet_isolatedShellConfigurations MeasurableSet.univ
    (measurableSet_torusScatteringExclusion L l) j

theorem integrable_torusScatteringObservableIntegrand_of_bound (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (l : ℝ) (μr : Measure ℝ) [IsProbabilityMeasure μr]
    {ψ : Configuration (localTorusSliceBox L n) → ℂ} (hψ : Measurable ψ)
    {B : ℝ} (hψB : ∀ X, ‖ψ X‖ ≤ B) :
    Integrable (torusScatteringObservableIntegrand L i l μr ψ) := by
  apply Integrable.of_bound
    (measurable_torusScatteringObservableIntegrand L i l μr hψ).aestronglyMeasurable
    ((n : ℝ) * B ^ 2)
  filter_upwards [] with Y
  let J := isolatedTorusScatteringPartners L Finset.univ Y l
  let A (j : Fin n) := ∫ x, torusScatteringSlice L i Y (Y j) ψ x ∂scatteringShellLaw μr
  have hA (j : Fin n) : ‖A j‖ ≤ B := by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (C := B) (μ := scatteringShellLaw μr)
        (f := torusScatteringSlice L i Y (Y j) ψ) (Eventually.of_forall fun x ↦ hψB _))
  change ‖∑ j ∈ J, ‖A j‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    _ ≤ ∑ _j ∈ J, B ^ 2 := Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hA j) 2
    _ = (J.card : ℝ) * B ^ 2 := by simp
    _ ≤ _ := by
      have hCard : J.card ≤ n := by simpa using J.card_le_univ
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (sq_nonneg B)

/-- A Euclidean shell density evaluated at the centered torus displacement. -/
def torusScatteringShellKernel (L : SideLength) (h : Position → ℝ≥0)
    (p : Torus L × Torus L) : ℂ :=
  ((h (torusLocalPosition L p.2 p.1) : ℝ) : ℂ)

theorem measurable_torusScatteringShellKernel (L : SideLength)
    {h : Position → ℝ≥0} (hh : Measurable h) : Measurable (torusScatteringShellKernel L h) :=
  Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp
    (hh.comp ((map_centeredPosition_le_volume L).1.comp (measurable_fst.sub measurable_snd))))

theorem torusScatteringShellKernel_bound (L : SideLength) {h : Position → ℝ≥0}
    (hh : Measurable h) {C : ℝ≥0} (hC : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (C : ℝ≥0∞) ^ 2)
    (y : Torus L) : (∫⁻ x, ‖torusScatteringShellKernel L h (x, y)‖ₑ ^ 2) ≤ (C : ℝ≥0∞) ^ 2 := by
  let G (x : Position) := (h x : ℝ≥0∞) ^ 2
  have hG : Measurable G := hh.coe_nnreal_ennreal.pow_const _
  have hShift := measurePreserving_sub_right (volume : Measure (Torus L)) y
  have hNorm (x : Torus L) :
      ‖torusScatteringShellKernel L h (x, y)‖ₑ ^ 2 = G (centeredPosition L (x - y)) := by
    simp [G, torusScatteringShellKernel, torusLocalPosition, ← ofReal_norm,
      abs_of_nonneg (h _).coe_nonneg]
  simp_rw [hNorm]
  change (∫⁻ x, (G ∘ centeredPosition L) (x - y)) ≤ _
  rw [← lintegral_map (hG.comp (map_centeredPosition_le_volume L).1) hShift.measurable,
    hShift.map_eq]
  change (∫⁻ x, G (centeredPosition L x)) ≤ _
  rw [← lintegral_map hG (map_centeredPosition_le_volume L).1]
  exact (lintegral_mono' (map_centeredPosition_le_volume L).2 (fun _ ↦ le_rfl)).trans hC

/-- The chart projects a point of the open half-side ball injectively. -/
theorem torusLocalPosition_torusProjectLocalPosition_of_mem_ball (L : SideLength) (z : Torus L)
    {l : ℝ} (hl : l ≤ L.val / 2) {x : Position} (hx : x ∈ ball 0 l) :
    torusLocalPosition L z (torusProjectLocalPosition L z x) = x := by
  apply PiLp.ext
  intro d
  have hr : ‖x‖ < l := by simpa only [mem_ball, dist_zero_right] using hx
  have hcoord := abs_lt.mp (((abs_position_apply_le_norm x d).trans_lt hr).trans_le hl)
  let e := AddCircle.equivIoc L.val (-L.val / 2)
  let a : Ioc (-L.val / 2) (-L.val / 2 + L.val) :=
    ⟨x d, by constructor <;> linarith only [hcoord.1, hcoord.2]⟩
  change (e (((x d : ℝ) : AddCircle L.val) + z d - z d)).val = x d
  rw [add_sub_cancel_right]
  exact congrArg Subtype.val (e.apply_symm_apply a)

/-- Integrating the periodized shell row is the centered Euclidean shell average. -/
theorem integral_torusScatteringShellKernel_eq (L : SideLength) (y : Torus L)
    {l : ℝ} (hl : l ≤ L.val / 2) {h : Position → ℝ≥0} (hh : Measurable h)
    (hSupp : ∀ x ∉ ball (0 : Position) l, h x = 0)
    {μr : Measure ℝ}
    (hDensity : scatteringShellLaw μr = volume.withDensity (fun x ↦ (h x : ℝ≥0∞)))
    {φ : Torus L → ℂ} (hφ : Measurable φ) :
    (∫ x, conj (torusScatteringShellKernel L h (x, y)) * φ x) =
      ∫ x, φ (torusProjectLocalPosition L y x) ∂scatteringShellLaw μr := by
  let F (x : Torus L) := conj (torusScatteringShellKernel L h (x, y)) * φ x
  let G (x : Position) := (h x : ℝ) • φ (torusProjectLocalPosition L y x)
  have hF : Measurable F := (continuous_star.measurable.comp
    ((measurable_torusScatteringShellKernel L hh).comp measurable_prodMk_right)).mul hφ
  have hp := measurePreserving_torusProjectLocalPosition_scatteringBall L y hl
  change (∫ x, F x) = _
  rw [hDensity, integral_withDensity_eq_integral_smul hh]
  change (∫ x, F x) = ∫ x, G x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := scatteringTorusBall L y l)
      (f := F), ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Position) l)
      (f := G), ← hp.map_eq, integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable]
  · apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    simp [F, G, torusScatteringShellKernel,
      torusLocalPosition_torusProjectLocalPosition_of_mem_ball L y hl hx, Complex.real_smul]
  · intro x hx
    simp [G, hSupp x hx]
  · intro x hx
    have hn : torusLocalPosition L y x ∉ ball (0 : Position) l := by
      simpa [scatteringTorusBall, mem_ball, dist_zero_right, norm_torusLocalPosition] using hx
    simp [F, torusScatteringShellKernel, hSupp _ hn]

private theorem integral_torusProjectedShell_congr_ae (L : SideLength) (y : Torus L)
    {l : ℝ} (hl : l ≤ L.val / 2) {h : Position → ℝ≥0} (hh : Measurable h)
    (hSupp : ∀ x ∉ ball (0 : Position) l, h x = 0) {μr : Measure ℝ}
    (hDensity : scatteringShellLaw μr = volume.withDensity (fun x ↦ (h x : ℝ≥0∞)))
    {φ ψ : Torus L → ℂ} (hφψ : φ =ᵐ[volume] ψ) :
    (∫ x, φ (torusProjectLocalPosition L y x) ∂scatteringShellLaw μr) =
      ∫ x, ψ (torusProjectLocalPosition L y x) ∂scatteringShellLaw μr := by
  let p := torusProjectLocalPosition L y
  let F (φ : Torus L → ℂ) (x : Position) := (h x : ℝ) • φ (p x)
  have hF (φ : Torus L → ℂ) (x : Position) (hx : x ∉ ball (0 : Position) l) :
      F φ x = 0 := by simp [F, hSupp x hx]
  simp only [hDensity, integral_withDensity_eq_integral_smul hh]
  change (∫ x, F φ x) = ∫ x, F ψ x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hF φ),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hF ψ)]
  have hp := measurePreserving_torusProjectLocalPosition_scatteringBall L y hl
  have hPull := hp.quasiMeasurePreserving.ae (ae_restrict_of_ae hφψ)
  exact integral_congr_ae (hPull.mono fun x hx ↦ congrArg ((h x : ℝ) • ·) hx)

/-- The physical shell form in one slice is independent of the almost-everywhere representative. -/
theorem torusScatteringObservableIntegrand_congr_ae (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) {l : ℝ} (hl : l ≤ L.val / 2) {h : Position → ℝ≥0} (hh : Measurable h)
    (hSupp : ∀ x ∉ ball (0 : Position) l, h x = 0) {μr : Measure ℝ}
    (hDensity : scatteringShellLaw μr = volume.withDensity (fun x ↦ (h x : ℝ≥0∞)))
    {φ ψ : Configuration (localTorusSliceBox L n) → ℂ} (hφψ : φ =ᵐ[volume] ψ) :
    torusScatteringObservableIntegrand L i l μr φ =ᵐ[volume]
      torusScatteringObservableIntegrand L i l μr ψ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Torus L) i).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ ↦ (volume : Measure (Torus L))) i).symm e.symm
  filter_upwards [ae_shellFibre (he.quasiMeasurePreserving.ae hφψ)] with Y hY
  unfold torusScatteringObservableIntegrand
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply congrArg (fun a : ℂ ↦ ‖a‖ ^ 2)
  exact integral_torusProjectedShell_congr_ae L (Y j) hl hh hSupp hDensity hY

private def scatteringBathLabel {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ {k : Fin (n + 1) // k ≠ i} :=
  Equiv.ofBijective (fun j ↦ ⟨i.succAbove j, Fin.succAbove_ne _ _⟩)
    ⟨fun _ _ h ↦ i.succAbove_right_injective (congrArg Subtype.val h),
      fun k ↦ by
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq k.property
        exact ⟨j, Subtype.ext hj⟩⟩

private def scatteringBathConfiguration (L : SideLength) {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → Torus L) ≃ᵐ ({k : Fin (n + 1) // k ≠ i} → Torus L) :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ Torus L) (scatteringBathLabel i)

private theorem measurePreserving_scatteringBathConfiguration (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (F : Fintype {k : Fin (n + 1) // k ≠ i}) :
    MeasurePreserving (scatteringBathConfiguration L i) volume
      (@shellConfigurationMeasure _ _ (volume : Measure (Torus L)) _ F) := by
  let _ := F
  exact measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure (Torus L))) (scatteringBathLabel i)

@[simp] private theorem scatteringBathConfiguration_apply (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) (j : Fin n) :
    scatteringBathConfiguration L i Y (scatteringBathLabel i j) = Y j :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

private theorem merge_scatteringBathConfiguration (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (x : Torus L) (Y : Fin n → Torus L) :
    (splitShellConfiguration i).symm (x, scatteringBathConfiguration L i Y) = i.insertNth x Y := by
  funext k
  by_cases hk : k = i
  · subst k
    rw [mergeShellConfiguration_root, Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.insertNth_apply_succAbove]
    change (splitShellConfiguration i).symm (x, scatteringBathConfiguration L i Y)
      (scatteringBathLabel i j).val = Y j
    rw [mergeShellConfiguration_bath, scatteringBathConfiguration_apply]

private theorem scatteringBathConfiguration_mem_isolated (L : SideLength) {n : ℕ}
    (i : Fin (n + 1)) (Y : Fin n → Torus L) (l : ℝ) (j : Fin n) :
    scatteringBathConfiguration L i Y ∈ isolatedShellConfigurations univ
      (torusScatteringExclusion L l) (scatteringBathLabel i j) ↔
      j ∈ isolatedTorusScatteringPartners L Finset.univ Y l := by
  rw [mem_isolatedTorusScatteringPartners_iff]
  constructor
  · intro h
    refine ⟨mem_univ _, fun k ↦ ?_⟩
    simpa only [scatteringBathConfiguration_apply] using
      h.2 ⟨scatteringBathLabel i k, fun hk ↦ k.property ((scatteringBathLabel i).injective hk)⟩
  · intro h
    refine ⟨mem_univ _, fun k ↦ ?_⟩
    obtain ⟨a, ha⟩ := (scatteringBathLabel i).surjective k.val
    have hne : a ≠ j := fun hEq ↦ k.property (ha.symm.trans (congrArg (scatteringBathLabel i) hEq))
    have hNear := h.2 ⟨a, hne⟩
    simpa only [← ha, scatteringBathConfiguration_apply] using hNear

/-- The bounded sector operator with the center of the isolated pair restricted to a window. -/
def torusScatteringSectorOperator (L : SideLength) (n : ℕ) (l : ℝ) {h : Position → ℝ≥0}
    (hh : Measurable h) (Q : Set (Torus L)) (hQ : MeasurableSet Q)
    (C : ℝ≥0) (hC : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (C : ℝ≥0∞) ^ 2) :
    ConfigurationL2 (localTorusSliceBox L n) →L[ℂ] ConfigurationL2 (localTorusSliceBox L n) :=
  isolatedShellSectorOperator volume (torusScatteringShellKernel L h) Q (torusScatteringExclusion L l)
    (measurable_torusScatteringShellKernel L hh) hQ (measurableSet_torusScatteringExclusion L l)
    C (torusScatteringShellKernel_bound L hh hC)

section

variable (L : SideLength) {n : ℕ} {l : ℝ} (hl : l ≤ L.val / 2)
  {h : Position → ℝ≥0} (hh : Measurable h)
  (hSupp : ∀ x ∉ ball (0 : Position) l, h x = 0)
  (C : ℝ≥0) (hC : (∫⁻ x, (h x : ℝ≥0∞) ^ 2) ≤ (C : ℝ≥0∞) ^ 2)
  {μr : Measure ℝ}
  (hDensity : scatteringShellLaw μr = volume.withDensity (fun x ↦ (h x : ℝ≥0∞)))
  (f : ConfigurationL2 (localTorusSliceBox L n))
  {ψ : Configuration (localTorusSliceBox L n) → ℂ} (hψ : Measurable ψ) (hRep : ⇑f =ᵐ[volume] ψ)

local notation "T" => isolatedShellPairOperator (volume : Measure (Torus L))
  (torusScatteringShellKernel L h) univ (torusScatteringExclusion L l)
  (measurable_torusScatteringShellKernel L hh) MeasurableSet.univ
  (measurableSet_torusScatteringExclusion L l) C (torusScatteringShellKernel_bound L hh hC)

include hl hSupp hDensity hψ hRep in
private theorem torusScatteringPairOperator_ae (i : Fin (n + 1)) (j : Fin n) :
    (fun Y : Fin n → Torus L ↦ T i (scatteringBathLabel i j) f (scatteringBathConfiguration L i Y))
      =ᵐ[volume] fun Y ↦ if j ∈ isolatedTorusScatteringPartners L Finset.univ Y l then
        ∫ x, torusScatteringSlice L i Y (Y j) ψ x ∂scatteringShellLaw μr else 0 := by
  let b := scatteringBathConfiguration L i
  let k := scatteringBathLabel i j
  let s := splitShellConfiguration (X := Torus L) i
  let Row := isolatedShellRow (torusScatteringShellKernel L h) univ (torusScatteringExclusion L l) k
  have hSplit := (measurePreserving_splitShellConfiguration (volume : Measure (Torus L)) i).symm s
  have hFibre := ae_shellFibre (hSplit.quasiMeasurePreserving.ae hRep)
  have hPair := isolatedShellPairOperator_ae (volume : Measure (Torus L))
    (torusScatteringShellKernel L h) univ (torusScatteringExclusion L l)
    (measurable_torusScatteringShellKernel L hh) MeasurableSet.univ
    (measurableSet_torusScatteringExclusion L l) C (torusScatteringShellKernel_bound L hh hC) k f
  have hChange : ∀ᵐ Y : Fin n → Torus L, ∀ᵐ x : Torus L,
      f (s.symm (x, b Y)) = ψ (s.symm (x, b Y)) :=
    (measurePreserving_scatteringBathConfiguration L i _).quasiMeasurePreserving.ae
      (p := fun Z ↦ ∀ᵐ x : Torus L, f (s.symm (x, Z)) = ψ (s.symm (x, Z))) hFibre
  have hPair' : ∀ᵐ Y : Fin n → Torus L,
      T i k f (b Y) = shellFibreAmplitude (μ := volume) Row (fun p ↦ f (s.symm p)) (b Y) :=
    (measurePreserving_scatteringBathConfiguration L i _).quasiMeasurePreserving.ae hPair
  filter_upwards [hPair', hChange] with Y hY hF
  change T i k f (b Y) = _
  rw [hY]
  rw [show shellFibreAmplitude (μ := volume) Row (fun p ↦ f (s.symm p)) (b Y) =
      shellFibreAmplitude (μ := volume) Row (fun p ↦ ψ (s.symm p)) (b Y) from
    integral_congr_ae (hF.mono fun _ hx ↦ congrArg (_ * ·) hx)]
  have hIso := scatteringBathConfiguration_mem_isolated L i Y l j
  by_cases hj : j ∈ isolatedTorusScatteringPartners L Finset.univ Y l
  · simp only [hj, ite_true, shellFibreAmplitude]
    change (∫ x, conj (isolatedShellRow _ _ _ k (x, b Y)) * ψ (s.symm (x, b Y))) = _
    simp only [isolatedShellRow, ite_eq_left (hIso.mpr hj), b, k, s,
      scatteringBathConfiguration_apply, merge_scatteringBathConfiguration]
    refine integral_torusScatteringShellKernel_eq L (Y j) hl hh hSupp hDensity ?_
    exact hψ.comp (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Torus L) i).symm.measurable).comp
      measurable_prodMk_right)
  · have hNotIso : b Y ∉ isolatedShellConfigurations univ (torusScatteringExclusion L l) k :=
      fun h ↦ hj (hIso.mp h)
    simp only [ite_eq_right hj, shellFibreAmplitude, Row, isolatedShellRow, ite_eq_right hNotIso,
      map_zero, zero_mul, integral_zero]

private theorem scatteringLp_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  have hInner : ⟪v, v⟫_ℂ = ((∫ x, ‖v x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with x
    change ⟪v x, v x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
  rfl

include hl hSupp hDensity hψ hRep in
/-- The physical form is integrable and equals the quadratic form of the bounded sector operator. -/
theorem torusScatteringSectorOperator_spec :
    (∀ i : Fin (n + 1), Integrable (torusScatteringObservableIntegrand L i l μr ψ)) ∧
      torusScatteringObservable L l μr ψ =
        (⟪f, torusScatteringSectorOperator L n l hh univ MeasurableSet.univ C hC f⟫_ℂ).re := by
  let G (i : Fin (n + 1)) (j : Fin n) (Y : Fin n → Torus L) :=
    if j ∈ isolatedTorusScatteringPartners L Finset.univ Y l then
      ‖∫ x, torusScatteringSlice L i Y (Y j) ψ x ∂scatteringShellLaw μr‖ ^ 2 else 0
  have hG (i : Fin (n + 1)) (j : Fin n) :
      (fun Y : Fin n → Torus L ↦
        ‖T i (scatteringBathLabel i j) f (scatteringBathConfiguration L i Y)‖ ^ 2)
          =ᵐ[volume] G i j := by
    filter_upwards [torusScatteringPairOperator_ae L hl hh hSupp C hC hDensity f hψ hRep i j] with Y hY
    rw [hY]
    by_cases hj : j ∈ isolatedTorusScatteringPartners L Finset.univ Y l <;> simp [G, hj]
  have hInt (i : Fin (n + 1)) (j : Fin n) : Integrable (G i j) := by
    let v := T i (scatteringBathLabel i j) f
    have hv := (Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    refine ((measurePreserving_scatteringBathConfiguration L i _).integrable_comp_of_integrable hv).congr ?_
    exact hG i j
  have hEq (i : Fin (n + 1)) (j : Fin n) :
      (∫ Y, G i j Y) = ‖T i (scatteringBathLabel i j) f‖ ^ 2 := by
    let v := T i (scatteringBathLabel i j) f
    calc
      _ = ∫ Y, ‖v (scatteringBathConfiguration L i Y)‖ ^ 2 := integral_congr_ae (hG i j).symm
      _ = _ := ((measurePreserving_scatteringBathConfiguration L i _).integral_comp'
        (fun Z ↦ ‖v Z‖ ^ 2)).trans (scatteringLp_norm_sq v).symm
  have hSum (i : Fin (n + 1)) :
      torusScatteringObservableIntegrand L i l μr ψ = fun Y ↦ ∑ j, G i j Y := by
    funext Y
    simp only [torusScatteringObservableIntegrand, isolatedTorusScatteringPartners,
      Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and, G]
  constructor
  · intro i
    rw [hSum]
    exact integrable_finsetSum _ (fun j _ ↦ hInt i j)
  · unfold torusScatteringObservable torusScatteringSectorOperator
    rw [isolatedShellSectorOperator_quadratic]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hSum i, integral_finsetSum _ (fun j _ ↦ hInt i j)]
    simp only [hEq]
    let _ : Fintype {k : Fin (n + 1) // k ≠ i} :=
      @Subtype.fintype _ _ (fun k ↦ @instDecidableNot (k = i) (Classical.propDecidable _)) _
    exact Equiv.sum_comp (scatteringBathLabel i) (fun j ↦ ‖T i j f‖ ^ 2)

include hl hSupp hDensity hRep in
/-- The sector identity applies to every representative of the input square-integrable wave. -/
theorem torusScatteringSectorOperator_spec_ae :
    (∀ i : Fin (n + 1), Integrable (torusScatteringObservableIntegrand L i l μr ψ)) ∧
      torusScatteringObservable L l μr ψ =
        (⟪f, torusScatteringSectorOperator L n l hh univ MeasurableSet.univ C hC f⟫_ℂ).re := by
  have hSpec := torusScatteringSectorOperator_spec L hl hh hSupp C hC hDensity f
    (Lp.stronglyMeasurable f).measurable EventuallyEq.rfl
  have hEq (i : Fin (n + 1)) :=
    torusScatteringObservableIntegrand_congr_ae L i hl hh hSupp hDensity hRep
  refine ⟨fun i ↦ (hSpec.1 i).congr (hEq i), ?_⟩
  refine Eq.trans ?_ hSpec.2
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (hEq i).symm

end

end
end BoseEinstein
