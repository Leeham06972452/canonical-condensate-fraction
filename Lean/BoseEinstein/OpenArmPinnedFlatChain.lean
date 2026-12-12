import BoseEinstein.OpenArmWholePeriodElementaryLaw
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Integrating all arm joints before the elementary pinned paths -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The internal configurations, in chronological order. -/
def OpenArmJointArray (b : Box) : ℕ → Type
  | 0 => Unit
  | n + 1 => Configuration b × OpenArmJointArray b n

instance openArmJointArrayMeasurable (b : Box) : ∀ n, MeasurableSpace (OpenArmJointArray b n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n + 1 =>
    letI := openArmJointArrayMeasurable b n
    inferInstanceAs (MeasurableSpace (Configuration b × OpenArmJointArray b n))

/-- The elementary paths, in the same chronological order as the joints. -/
def OpenArmPieceArray (b : Box) : ℕ → Type
  | 0 => ConfigurationPath b.particles b.side
  | n + 1 => ConfigurationPath b.particles b.side × OpenArmPieceArray b n

instance openArmPieceArrayMeasurable (b : Box) : ∀ n, MeasurableSpace (OpenArmPieceArray b n)
  | 0 => inferInstanceAs (MeasurableSpace (ConfigurationPath b.particles b.side))
  | n + 1 =>
    letI := openArmPieceArrayMeasurable b n
    inferInstanceAs (MeasurableSpace (ConfigurationPath b.particles b.side × OpenArmPieceArray b n))

/-- Separate the interleaved cut record into the array of joints and the
array of paths. -/
def openArmChainFlatten (b : Box) : (n : ℕ) → OpenArmChainSample b n → OpenArmJointArray b n × OpenArmPieceArray b n
  | 0, p => ((), p)
  | n + 1, p =>
    let q := openArmChainFlatten b n p.2.2
    ((p.1, q.1), (p.2.1, q.2))

theorem measurable_openArmChainFlatten (b : Box) (n : ℕ) : Measurable (openArmChainFlatten b n) := by
  induction n with
  | zero => exact measurable_const.prodMk measurable_id
  | succ n ih =>
      have hTail : Measurable (fun p : OpenArmChainSample b (n + 1) ↦
          openArmChainFlatten b n p.2.2) := ih.comp measurable_snd.snd
      exact (measurable_fst.prodMk hTail.fst).prodMk (measurable_snd.fst.prodMk hTail.snd)

/-- Product Lebesgue volume of all the internal configurations. -/
def openArmJointVolume (b : Box) : (n : ℕ) → Measure (OpenArmJointArray b n)
  | 0 => Measure.dirac ()
  | n + 1 => (volume : Measure (Configuration b)).prod (openArmJointVolume b n)

instance openArmJointVolume_isFinite (b : Box) : ∀ n, IsFiniteMeasure (openArmJointVolume b n)
  | 0 => inferInstanceAs (IsFiniteMeasure (Measure.dirac ()))
  | n + 1 =>
    have := openArmJointVolume_isFinite b n
    inferInstanceAs (IsFiniteMeasure ((volume : Measure (Configuration b)).prod (openArmJointVolume b n)))

private def openArmElementaryKernel (b : Box) (d : {t : ℝ // 0 < t}) :
    Kernel (LabelledEndpoints b) (ConfigurationPath b.particles b.side) where
  toFun := wholePeriodElementaryPinnedMeasure b d
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have h := (freePinnedPathKernel b d.val).measurable_coe hs
    simp only [wholePeriodElementaryPinnedMeasure, Measure.smul_apply, smul_eq_mul]
    exact (measurable_bridgeEndpointKernel b d.val measurable_const).mul h

private theorem openArmElementaryKernel_isFinite (b : Box) (d : {t : ℝ // 0 < t}) :
    IsFiniteKernel (openArmElementaryKernel b d) := by
  obtain ⟨C, hTop, hC⟩ := bridgeEndpointKernel_bounded b d.property
    (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  refine ⟨C, hTop.lt_top, fun e ↦ ?_⟩
  have := isProbabilityMeasure_freePinnedPathLaw b d.property e
  change wholePeriodElementaryPinnedMeasure b d e Set.univ ≤ C
  rw [wholePeriodElementaryPinnedMeasure, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact hC e

private def openArmFlatPieceKernelData (b : Box) (last : {t : ℝ // 0 < t}) :
    (lengths : List {t : ℝ // 0 < t}) →
      {κ : Kernel (LabelledEndpoints b × OpenArmJointArray b lengths.length)
        (OpenArmPieceArray b lengths.length) // IsFiniteKernel κ}
  | [] =>
    have := openArmElementaryKernel_isFinite b last
    ⟨(openArmElementaryKernel b last).comap Prod.fst measurable_fst,
      Kernel.IsFiniteKernel.comap (openArmElementaryKernel b last) measurable_fst⟩
  | first :: tail =>
    let J := LabelledEndpoints b × OpenArmJointArray b (tail.length + 1)
    let a (p : J) : LabelledEndpoints b := (p.1.1, p.2.1)
    let c (p : J) : LabelledEndpoints b × OpenArmJointArray b tail.length := ((p.2.1, p.1.2), p.2.2)
    have ha : Measurable a := measurable_fst.fst.prodMk measurable_snd.fst
    have hc : Measurable c := (measurable_snd.fst.prodMk measurable_fst.snd).prodMk measurable_snd.snd
    have := openArmElementaryKernel_isFinite b first
    let κ := (openArmElementaryKernel b first).comap a ha
    have : IsFiniteKernel κ := Kernel.IsFiniteKernel.comap _ ha
    let η := openArmFlatPieceKernelData b last tail
    have := η.property
    let κ' := η.val.comap c hc
    have : IsFiniteKernel κ' := Kernel.IsFiniteKernel.comap _ hc
    ⟨κ ×ₖ κ', Kernel.IsFiniteKernel.prod _ _⟩

/-- At fixed outer and internal endpoints, the independent product of
heat-scaled pinned path kernels for all consecutive pieces. -/
def openArmFlatPieceKernel (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t}) :
    Kernel (LabelledEndpoints b × OpenArmJointArray b lengths.length) (OpenArmPieceArray b lengths.length) :=
  (openArmFlatPieceKernelData b last lengths).val

instance (b : Box) (last : {t : ℝ // 0 < t}) (lengths : List {t : ℝ // 0 < t}) :
    IsFiniteKernel (openArmFlatPieceKernel b last lengths) :=
  (openArmFlatPieceKernelData b last lengths).property

theorem openArmFlatPieceKernel_nil_apply (b : Box) (last : {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    openArmFlatPieceKernel b last [] (e, ()) = wholePeriodElementaryPinnedMeasure b last e := rfl

theorem openArmFlatPieceKernel_cons_apply (b : Box) (last first : {t : ℝ // 0 < t})
    (tail : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) (y : Configuration b)
    (z : OpenArmJointArray b tail.length) :
    openArmFlatPieceKernel b last (first :: tail) (e, (y, z)) =
      (wholePeriodElementaryPinnedMeasure b first (e.1, y)).prod
        (openArmFlatPieceKernel b last tail ((y, e.2), z)) := by
  unfold openArmFlatPieceKernel
  rw [openArmFlatPieceKernelData]
  have := openArmElementaryKernel_isFinite b first
  have := (openArmFlatPieceKernelData b last tail).property
  let J := LabelledEndpoints b × OpenArmJointArray b (tail.length + 1)
  let a (p : J) : LabelledEndpoints b := (p.1.1, p.2.1)
  let c (p : J) : LabelledEndpoints b × OpenArmJointArray b tail.length := ((p.2.1, p.1.2), p.2.2)
  have ha : Measurable a := measurable_fst.fst.prodMk measurable_snd.fst
  have hc : Measurable c := (measurable_snd.fst.prodMk measurable_fst.snd).prodMk measurable_snd.snd
  let κ := (openArmElementaryKernel b first).comap a ha
  let η := (openArmFlatPieceKernelData b last tail).val.comap c hc
  have : IsFiniteKernel κ := Kernel.IsFiniteKernel.comap (openArmElementaryKernel b first) ha
  have : IsFiniteKernel η := Kernel.IsFiniteKernel.comap (openArmFlatPieceKernelData b last tail).val hc
  exact Kernel.prod_apply κ η (e, (y, z))

set_option maxHeartbeats 700000 in
private theorem lintegral_openArmPinnedChain_flatten (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b)
    {f : OpenArmJointArray b lengths.length × OpenArmPieceArray b lengths.length → ℝ≥0∞}
    (hf : Measurable f) :
    lintegral_openArmPinnedChain b last lengths e (f ∘ openArmChainFlatten b lengths.length) =
      ∫⁻ z, ∫⁻ a, f (z, a) ∂openArmFlatPieceKernel b last lengths (e, z) ∂openArmJointVolume b lengths.length := by
  induction lengths generalizing e with
  | nil =>
      change bridgeEndpointKernel b last.val (fun _ ↦ 1) e *
          (∫⁻ ω, f ((), ω) ∂freePinnedPathLaw b last.val e) =
        ∫⁻ z : Unit, ∫⁻ a, f (z, a) ∂openArmFlatPieceKernel b last [] (e, z) ∂Measure.dirac ()
      rw [lintegral_dirac' _ (measurable_of_countable _), openArmFlatPieceKernel_nil_apply]
      change bridgeEndpointKernel b last.val (fun _ ↦ 1) e *
          (∫⁻ ω : ConfigurationPath b.particles b.side, f ((), ω) ∂freePinnedPathLaw b last.val e) =
        ∫⁻ ω : ConfigurationPath b.particles b.side, f ((), ω)
          ∂bridgeEndpointKernel b last.val (fun _ ↦ 1) e • freePinnedPathLaw b last.val e
      rw [lintegral_smul_measure, smul_eq_mul]
  | cons first tail ih =>
      let J := OpenArmJointArray b tail.length
      let P := OpenArmPieceArray b tail.length
      let Path := ConfigurationPath b.particles b.side
      let K := openArmFlatPieceKernel b last (first :: tail)
      let K' := openArmFlatPieceKernel b last tail
      let M := openArmJointVolume b tail.length
      let g (z : Configuration b × J) := ∫⁻ a, f (z, a) ∂K (e, z)
      let q (z : Configuration b × J) : LabelledEndpoints b × OpenArmJointArray b (tail.length + 1) := (e, z)
      have hq : Measurable q := measurable_const.prodMk measurable_id
      let κ := K.comap q hq
      have : IsFiniteKernel K := inferInstanceAs (IsFiniteKernel (openArmFlatPieceKernel b last (first :: tail)))
      have : IsFiniteKernel κ := Kernel.IsFiniteKernel.comap K hq
      have hg : Measurable g := hf.lintegral_kernel_prod_right' (κ := κ)
      change lintegral_openArmPinnedChain b last (first :: tail) e _ =
        ∫⁻ z, g z ∂(volume : Measure (Configuration b)).prod M
      rw [lintegral_prod g hg.aemeasurable, lintegral_openArmPinnedChain]
      apply lintegral_congr
      intro y
      let ν := wholePeriodElementaryPinnedMeasure b first (e.1, y)
      let B (p : Path × J) := ∫⁻ a, f ((y, p.2), (p.1, a)) ∂K' ((y, e.2), p.2)
      let T (p : Path × J) : LabelledEndpoints b × J := ((y, e.2), p.2)
      have hT : Measurable T := measurable_const.prodMk measurable_snd
      let η := K'.comap T hT
      have : IsFiniteKernel K' := inferInstanceAs (IsFiniteKernel (openArmFlatPieceKernel b last tail))
      have : IsFiniteKernel η := Kernel.IsFiniteKernel.comap K' hT
      have hB : Measurable B := by
        have hF : Measurable (fun p : (Path × J) × P ↦ f ((y, p.1.2), (p.1.1, p.2))) :=
          hf.comp ((measurable_const.prodMk measurable_fst.snd).prodMk
            (measurable_fst.fst.prodMk measurable_snd))
        exact hF.lintegral_kernel_prod_right' (κ := η)
      have hν : IsFiniteMeasure ν := wholePeriodElementaryPinnedMeasure_isFinite b first (e.1, y)
      calc
        _ = ∫⁻ ω, lintegral_openArmPinnedChain b last tail (y, e.2)
              (fun p ↦ f (openArmChainFlatten b (tail.length + 1) (y, (ω, p)))) ∂ν := by
            unfold ν wholePeriodElementaryPinnedMeasure
            rw [lintegral_smul_measure, smul_eq_mul]
            rfl
        _ = ∫⁻ ω, ∫⁻ z, B (ω, z) ∂M ∂ν := by
            apply lintegral_congr
            intro ω
            have hTest : Measurable (fun a : J × P ↦ f ((y, a.1), (ω, a.2))) :=
              hf.comp ((measurable_const.prodMk measurable_fst).prodMk
                (measurable_const.prodMk measurable_snd))
            exact ih (y, e.2) hTest
        _ = ∫⁻ z, ∫⁻ ω, B (ω, z) ∂ν ∂M := lintegral_lintegral_swap hB.aemeasurable
        _ = _ := by
            apply lintegral_congr
            intro z
            change (∫⁻ ω, B (ω, z) ∂ν) = ∫⁻ a, f ((y, z), a) ∂K (e, (y, z))
            rw [show K (e, (y, z)) = ν.prod (K' ((y, e.2), z)) from
              openArmFlatPieceKernel_cons_apply b last first tail e y z]
            have hfz : Measurable (fun p : Path × P ↦ f ((y, z), p)) := hf.comp measurable_prodMk_left
            exact (lintegral_prod (μ := ν) (ν := K' ((y, e.2), z)) _ hfz.aemeasurable).symm

/-- Exact flattened pinned-chain law. All internal positions are
integrated against product volume before integrating the independent
elementary pinned paths with their actual heat densities. -/
theorem lintegral_openArmCutPinnedMeasure_flatten (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b)
    {f : OpenArmJointArray b lengths.length × OpenArmPieceArray b lengths.length → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p, f (openArmChainFlatten b lengths.length p) ∂openArmCutPinnedMeasure b last lengths e) =
      ∫⁻ z, ∫⁻ a, f (z, a) ∂openArmFlatPieceKernel b last lengths (e, z) ∂openArmJointVolume b lengths.length :=
  (lintegral_openArmCutPinnedMeasure b last lengths e (hf.comp (measurable_openArmChainFlatten b lengths.length))).trans
    (lintegral_openArmPinnedChain_flatten b last lengths e hf)

end
end BoseEinstein
