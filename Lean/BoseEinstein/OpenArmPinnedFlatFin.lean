import BoseEinstein.OpenArmPinnedFlatChain

/-! # Finite joint and piece indices for the flattened pinned arm -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Number the strict internal joints consecutively starting at zero. -/
def openArmJointCoordinates (b : Box) : (n : ℕ) → OpenArmJointArray b n ≃ᵐ (Fin n → Configuration b)
  | 0 => (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → Configuration b) Unit).symm
  | n + 1 =>
    ((MeasurableEquiv.refl (Configuration b)).prodCongr (openArmJointCoordinates b n)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Configuration b) 0).symm

theorem measurePreserving_openArmJointCoordinates (b : Box) (n : ℕ) :
    MeasurePreserving (openArmJointCoordinates b n) (openArmJointVolume b n)
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (Configuration b))) := by
  induction n with
  | zero =>
      exact (measurePreserving_pi_empty (fun _ : Fin 0 ↦ (volume : Measure (Configuration b)))).symm _
  | succ n ih =>
      exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦
        (volume : Measure (Configuration b))) 0).symm _).comp ((MeasurePreserving.id _).prod ih)

/-- Number the elementary pinned paths consecutively, including the
last path beyond the last internal joint. -/
def openArmPieceCoordinates (b : Box) :
    (n : ℕ) → OpenArmPieceArray b n ≃ᵐ (Fin (n + 1) → ConfigurationPath b.particles b.side)
  | 0 => (MeasurableEquiv.funUnique (Fin 1) (ConfigurationPath b.particles b.side)).symm
  | n + 1 =>
    ((MeasurableEquiv.refl (ConfigurationPath b.particles b.side)).prodCongr
      (openArmPieceCoordinates b n)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ConfigurationPath b.particles b.side) 0).symm

/-- At fixed joint positions, the physical pinned measure of one
elementary piece in its numbered slot. -/
def openArmFlatPieceMeasureAt (b : Box) (last : {t : ℝ // 0 < t}) :
    (lengths : List {t : ℝ // 0 < t}) → LabelledEndpoints b → OpenArmJointArray b lengths.length →
      Fin (lengths.length + 1) → Measure (ConfigurationPath b.particles b.side)
  | [], e, _, _ => wholePeriodElementaryPinnedMeasure b last e
  | first :: tail, e, z, i =>
    Fin.cases (wholePeriodElementaryPinnedMeasure b first (e.1, z.1))
      (fun j ↦ openArmFlatPieceMeasureAt b last tail (z.1, e.2) z.2 j) i

theorem openArmFlatPieceMeasureAt_isFinite (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) (z : OpenArmJointArray b lengths.length)
    (i : Fin (lengths.length + 1)) : IsFiniteMeasure (openArmFlatPieceMeasureAt b last lengths e z i) := by
  induction lengths generalizing e with
  | nil => exact wholePeriodElementaryPinnedMeasure_isFinite b last e
  | cons first tail ih =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact wholePeriodElementaryPinnedMeasure_isFinite b first (e.1, z.1)
      · exact ih (z.1, e.2) z.2 j

/-- The flat path kernel is exactly the finite product of its elementary
heat-scaled pinned factors in numbered coordinates. -/
theorem measurePreserving_openArmPieceCoordinates (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b) (z : OpenArmJointArray b lengths.length) :
    MeasurePreserving (openArmPieceCoordinates b lengths.length)
      (openArmFlatPieceKernel b last lengths (e, z))
      (Measure.pi (openArmFlatPieceMeasureAt b last lengths e z)) := by
  induction lengths generalizing e with
  | nil =>
      cases z
      rw [openArmFlatPieceKernel_nil_apply]
      exact (measurePreserving_funUnique (wholePeriodElementaryPinnedMeasure b last e) (Fin 1)).symm _
  | cons first tail ih =>
      let μ := openArmFlatPieceMeasureAt b last (first :: tail) e z
      have (i : Fin ((first :: tail).length + 1)) : IsFiniteMeasure (μ i) :=
        openArmFlatPieceMeasureAt_isFinite b last (first :: tail) e z i
      change MeasurePreserving (openArmPieceCoordinates b (tail.length + 1))
        (openArmFlatPieceKernel b last (first :: tail) (e, (z.1, z.2))) (Measure.pi μ)
      rw [openArmFlatPieceKernel_cons_apply]
      exact ((measurePreserving_piFinSuccAbove μ 0).symm _).comp ((MeasurePreserving.id _).prod (ih (z.1, e.2) z.2))

/-- Both integrated joint coordinates and conditional pinned pieces can
be written as finite arrays in the chronological arm order. -/
theorem lintegral_openArmCutPinnedMeasure_fin (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (e : LabelledEndpoints b)
    {f : (Fin lengths.length → Configuration b) ×
      (Fin (lengths.length + 1) → ConfigurationPath b.particles b.side) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p, let a := openArmChainFlatten b lengths.length p
      f (openArmJointCoordinates b lengths.length a.1, openArmPieceCoordinates b lengths.length a.2)
      ∂openArmCutPinnedMeasure b last lengths e) =
      ∫⁻ y : Fin lengths.length → Configuration b,
        let z := (openArmJointCoordinates b lengths.length).symm y
        ∫⁻ a, f (y, a) ∂Measure.pi (openArmFlatPieceMeasureAt b last lengths e z)
        ∂Measure.pi (fun _ ↦ (volume : Measure (Configuration b))) := by
  let E := openArmJointCoordinates b lengths.length
  let F := openArmPieceCoordinates b lengths.length
  let g (p : OpenArmJointArray b lengths.length × OpenArmPieceArray b lengths.length) := f (E p.1, F p.2)
  have hg : Measurable g := hf.comp (E.measurable.prodMap F.measurable)
  change (∫⁻ p, g (openArmChainFlatten b lengths.length p) ∂openArmCutPinnedMeasure b last lengths e) = _
  rw [lintegral_openArmCutPinnedMeasure_flatten b last lengths e hg]
  let H (z : OpenArmJointArray b lengths.length) :=
    ∫⁻ a, g (z, a) ∂openArmFlatPieceKernel b last lengths (e, z)
  let q (z : OpenArmJointArray b lengths.length) := (e, z)
  have hq : Measurable q := measurable_const.prodMk measurable_id
  let κ := (openArmFlatPieceKernel b last lengths).comap q hq
  have hH : Measurable H := hg.lintegral_kernel_prod_right' (κ := κ)
  let hE := measurePreserving_openArmJointCoordinates b lengths.length
  have hChange : (∫⁻ z, H z ∂openArmJointVolume b lengths.length) =
      ∫⁻ y, H (E.symm y) ∂Measure.pi (fun _ : Fin lengths.length ↦ (volume : Measure (Configuration b))) :=
    ((hE.symm E).lintegral_comp hH).symm
  change (∫⁻ z, H z ∂openArmJointVolume b lengths.length) = _
  rw [hChange]
  apply lintegral_congr
  intro y
  have hPay : Measurable (fun a ↦ f (y, a)) := hf.comp measurable_prodMk_left
  have hF := measurePreserving_openArmPieceCoordinates b last lengths e (E.symm y)
  change (∫⁻ a, f (E (E.symm y), F a) ∂openArmFlatPieceKernel b last lengths (e, E.symm y)) = _
  rw [E.apply_symm_apply]
  exact hF.lintegral_comp hPay

end
end BoseEinstein
