import BoseEinstein.OpenArmPinnedFlatFin
import BoseEinstein.OpenArmFiniteKernelFubini

/-! # Integrating all joints of independent physical arm chains -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere
open scoped ENNReal BigOperators MeasureTheory

noncomputable section

abbrev OpenArmFinJoints (b : Box) (n : ℕ) := Fin n → Configuration b
abbrev OpenArmFinPieces (b : Box) (n : ℕ) := Fin (n + 1) → ConfigurationPath b.particles b.side

/-- Numbered joint and path coordinates of the interleaved chain record. -/
def openArmNumberedChain (b : Box) (n : ℕ) (p : OpenArmChainSample b n) :
    OpenArmFinJoints b n × OpenArmFinPieces b n :=
  (openArmJointCoordinates b n (openArmChainFlatten b n p).1,
    openArmPieceCoordinates b n (openArmChainFlatten b n p).2)

theorem measurable_openArmNumberedChain (b : Box) (n : ℕ) : Measurable (openArmNumberedChain b n) :=
  (((openArmJointCoordinates b n).measurable).prodMap (openArmPieceCoordinates b n).measurable).comp
    (measurable_openArmChainFlatten b n)

/-- At known numbered joints, sample all elementary pinned paths with
their own free heat factors. -/
def openArmFinPieceKernel (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t})
    (e : LabelledEndpoints b) : Kernel (OpenArmFinJoints b lengths.length) (OpenArmFinPieces b lengths.length) :=
  ((openArmFlatPieceKernel b last lengths).comap
    (fun y ↦ (e, (openArmJointCoordinates b lengths.length).symm y))
    (measurable_const.prodMk (openArmJointCoordinates b lengths.length).symm.measurable)).map
      (openArmPieceCoordinates b lengths.length)

instance (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    IsFiniteKernel (openArmFinPieceKernel b last lengths e) := by
  unfold openArmFinPieceKernel
  infer_instance

theorem openArmFinPieceKernel_apply (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t})
    (e : LabelledEndpoints b) (y : OpenArmFinJoints b lengths.length) :
    openArmFinPieceKernel b last lengths e y =
      Measure.pi (openArmFlatPieceMeasureAt b last lengths e ((openArmJointCoordinates b lengths.length).symm y)) := by
  unfold openArmFinPieceKernel
  rw [Kernel.map_apply _ (openArmPieceCoordinates b lengths.length).measurable, Kernel.comap_apply]
  exact (measurePreserving_openArmPieceCoordinates b last lengths e
    ((openArmJointCoordinates b lengths.length).symm y)).map_eq

/-- The numbered joint law of a single arm is the volume measure of
all its joints followed by the pinned elementary path kernel. -/
theorem map_openArmCutPinnedMeasure_numbered (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    (openArmCutPinnedMeasure b last lengths e).map (openArmNumberedChain b lengths.length) =
      (Measure.pi fun _ : Fin lengths.length ↦ (volume : Measure (Configuration b))) ⊗ₘ
        openArmFinPieceKernel b last lengths e := by
  refine Measure.ext_of_lintegral _ (fun f hf ↦ ?_)
  rw [lintegral_map hf (measurable_openArmNumberedChain b lengths.length), Measure.lintegral_compProd hf]
  have h := lintegral_openArmCutPinnedMeasure_fin b last lengths e hf
  refine h.trans (lintegral_congr fun y ↦ ?_)
  rw [openArmFinPieceKernel_apply]

/-- Integrating independently sampled strict joint arrays and their
elementary paths is equivalent to sampling independent normalized
uncut arm bridges, scaled only by their outer heat factors. -/
theorem lintegral_openArmIndependentNumberedChains {A : Type*} [Fintype A] (b : Box)
    (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t})
    (e : A → LabelledEndpoints b) {f : (A → OpenArmFinJoints b lengths.length × OpenArmFinPieces b lengths.length) → ℝ≥0∞}
    (hf : Measurable f) :
    let n := lengths.length
    let t := (openArmChainDuration last lengths).val
    (∫⁻ y, ∫⁻ a, f (fun i ↦ (y i, a i)) ∂Measure.pi (fun i ↦ openArmFinPieceKernel b last lengths (e i) (y i))
      ∂Measure.pi (fun _ : A ↦ Measure.pi (fun _ : Fin n ↦ (volume : Measure (Configuration b))))) =
      (∏ i, bridgeEndpointKernel b t (fun _ ↦ 1) (e i)) *
        ∫⁻ ω, f (fun i ↦ openArmNumberedChain b n (openArmChainCut b last lengths (ω i)))
          ∂Measure.pi (fun i ↦ freePinnedPathLaw b t (e i)) := by
  intro n t
  let μ : Measure (OpenArmFinJoints b n) := Measure.pi (fun _ : Fin n ↦ (volume : Measure (Configuration b)))
  let κ (i : A) := openArmFinPieceKernel b last lengths (e i)
  let R (a : A → OpenArmChainSample b n) (i : A) := openArmNumberedChain b n (a i)
  let C (ω : A → ConfigurationPath b.particles b.side) (i : A) := openArmChainCut b last lengths (ω i)
  let ρ (i : A) := openArmCutPinnedMeasure b last lengths (e i)
  let ν (i : A) := freePinnedPathLaw b t (e i)
  let W := ∏ i, bridgeEndpointKernel b t (fun _ ↦ 1) (e i)
  have (i : A) : IsFiniteKernel (κ i) := inferInstanceAs (IsFiniteKernel (openArmFinPieceKernel b last lengths (e i)))
  have (i : A) : IsFiniteMeasure ((ρ i).map (openArmNumberedChain b n)) := by
    unfold ρ
    infer_instance
  have hMaps : (Measure.pi ρ).map R = Measure.pi (fun i ↦ μ ⊗ₘ κ i) := by
    change (Measure.pi ρ).map (fun a i ↦ openArmNumberedChain b n (a i)) = _
    rw [Measure.pi_map_pi (fun _ ↦ (measurable_openArmNumberedChain b n).aemeasurable)]
    congr 1
    exact funext (fun i ↦ map_openArmCutPinnedMeasure_numbered b last lengths (e i))
  have hCut : (W • Measure.pi ν).map C = Measure.pi ρ :=
    map_openArmPinnedArray_eq_pi (fun _ ↦ b) (fun _ ↦ last) (fun _ ↦ lengths) e
  have hR : Measurable R := measurable_pi_iff.mpr fun i ↦
    (measurable_openArmNumberedChain b n).comp (measurable_pi_apply i)
  have hC : Measurable C := measurable_pi_iff.mpr fun i ↦
    (measurable_openArmChainCut b last lengths).comp (measurable_pi_apply i)
  calc
    _ = ∫⁻ p, f p ∂Measure.pi (fun i ↦ μ ⊗ₘ κ i) := lintegral_openArmIndependentKernels (fun _ ↦ μ) κ hf
    _ = ∫⁻ a, (f ∘ R) a ∂Measure.pi ρ := by
      rw [← hMaps]
      exact lintegral_map hf hR
    _ = ∫⁻ ω, (f ∘ R ∘ C) ω ∂W • Measure.pi ν := by
      rw [← hCut]
      exact lintegral_map (hf.comp hR) hC
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]; rfl

end
end BoseEinstein
