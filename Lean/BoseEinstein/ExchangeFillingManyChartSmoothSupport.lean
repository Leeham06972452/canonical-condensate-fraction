import BoseEinstein.ExchangeFillingManyChartSmoothSlices
import BoseEinstein.ExchangeFillingHardSphereClearanceWave
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Pointwise Dirichlet support of the actual smooth grouped output. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical Topology ENNReal
noncomputable section

open private outputTaggedProject_zero from BoseEinstein.ExchangeFillingManyChartSmoothSlices
open private exchangeFillingHardSphere_tsupport from BoseEinstein.ExchangeFillingHardSphereClearanceWave

variable {C I : Type} [Fintype C] [Fintype I] [DecidableEq I] [MeasurableSpace C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "Coord" => Fin 3 → ℝ
local notation "η" => fun s : S ↦ (volume : Measure (Tori s))
local notation "nativeVolume" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "B[" k "," s "]" => Box.mk ((Subtype.val k) s) (outputSpeciesSide L M s)

private theorem isOpenQuotientMap_localTorusPositionProject (L : SideLength) :
    IsOpenQuotientMap (localTorusPositionProject L) := by
  change IsOpenQuotientMap (Pi.map fun _ : Fin 3 ↦ fun x : ℝ ↦ (x : AddCircle L.val))
  exact IsOpenQuotientMap.piMap (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)

set_option maxHeartbeats 1200000 in
omit [MeasurableSpace C] in
/-- Fixed Cartesian occupancy is continuous on its product of physical tori. -/
theorem continuous_physicalGroupedOutputValue (k : Occ) {V : (I → Point) → ℂ} (hV : OutputBranchSmooth V) :
    Continuous (physicalGroupedOutputValue k V) := by
  let Q := Pi.map fun s : S ↦ Pi.map fun _ : Fin (k.val s) ↦ localTorusPositionProject (outputSpeciesSide L M s)
  have hQ : IsOpenQuotientMap Q := IsOpenQuotientMap.piMap (fun s ↦ IsOpenQuotientMap.piMap
    (fun _ ↦ isOpenQuotientMap_localTorusPositionProject (outputSpeciesSide L M s)))
  apply hQ.isQuotientMap.continuous_iff.2
  let a := physicalGroupedNativeLabel k
  let Z (x : ∀ s : S, Fin (k.val s) → Coord) (i : I) : Coord := x (a.symm i).1 (a.symm i).2
  have hZ : Continuous Z := continuous_pi fun i ↦ (continuous_apply (a.symm i).2).comp (continuous_apply (a.symm i).1)
  have hEq (x : ∀ s : S, Fin (k.val s) → Coord) :
      (fun i ↦ outputTaggedProject (0 : Torus L) (0 : Torus M) (a.symm i).1 (Z x i)) =
        physicalGroupedNativeEmbedding k (Q x) := by
    funext i
    obtain ⟨q, rfl⟩ := a.surjective i
    change outputTaggedProject (0 : Torus L) (0 : Torus M) (a.symm (a q)).1 (Z x (a q)) =
      physicalGroupedNativeEmbedding k (Q x) (physicalGroupedNativeLabel k q)
    rw [outputTaggedProject_zero, physicalGroupedNativeEmbedding_apply_label]
    simp only [Z]
    rw [show a.symm (physicalGroupedNativeLabel k q) = q from a.symm_apply_apply q]
    rfl
  change Continuous (fun x ↦ (Real.sqrt (Fintype.card (ExchangeOccupationFiber k)) : ℂ) *
    V (physicalGroupedNativeEmbedding k (Q x)))
  simp_rw [← hEq]
  exact continuous_const.mul ((hV (fun i ↦ (a.symm i).1) 0 0).continuous.comp hZ)

set_option maxHeartbeats 1450000 in
/-- A native almost-everywhere pair clearance with strict margin gives
ordinary topological Dirichlet support for every grouped physical slice. -/
theorem tsupport_physicalGroupedArmValue_hardSphere (k : Occ) {V : (I → Point) → ℂ}
    (hV : OutputBranchSmooth V) {a d : ℝ} (had : a < d)
    (hCore : ∀ᵐ z ∂nativeVolume, V z = 0 ∨ ∀ i j : I, i ≠ j →
      ∀ x y : Torus L, z i = .inl x → z j = .inl y → d < torusDistance L x y)
    (y : ExchangeSectorSpectators (X := Tori) k.val none) :
    tsupport (fun x ↦ physicalGroupedArmValue k none V (x, y)) ⊆ hardSphereDomain B[k,none] a := by
  let b : Box := ⟨k.val (none : S), L⟩
  let f := physicalGroupedOutputValue k V
  let μ := exchangeSectorMeasure η k.val
  let _ : μ.IsOpenPosMeasure := by unfold μ exchangeSectorMeasure; infer_instance
  have hf : Continuous f := continuous_physicalGroupedOutputValue k hV
  refine exchangeFillingHardSphere_tsupport b had _ (fun x i j hij hNear ↦ ?_)
  let P (z : ExchangeSectorPositions Tori k.val) := torusDistance L (z none i) (z none j)
  have hPi : Continuous (fun z : ExchangeSectorPositions Tori k.val ↦ z none i) :=
    (continuous_apply i).comp (continuous_apply (none : S))
  have hPj : Continuous (fun z : ExchangeSectorPositions Tori k.val ↦ z none j) :=
    (continuous_apply j).comp (continuous_apply (none : S))
  have hP : Continuous P := by
    have h := (continuous_torusDistance L).comp (hPi.prodMk hPj)
    convert h using 1
    rfl
  let G := {z | P z < d}
  have hG : IsOpen G := isOpen_lt hP continuous_const
  have hF : f =ᵐ[μ.restrict G] (fun _ ↦ 0) := by
    apply (ae_restrict_iff' hG.measurableSet).2
    filter_upwards [(physicalGroupedNativeEmbedding_quasiMeasurePreserving k).ae hCore] with z hz hZG
    rcases hz with hZ | hZ
    · simp only [f, physicalGroupedOutputValue, hZ, mul_zero]
    · let e := physicalGroupedNativeLabel k
      have hn : e ⟨none, i⟩ ≠ e ⟨none, j⟩ := fun h ↦ hij.ne ((Sigma.mk.inj_iff.mp (e.injective h)).2.eq)
      have hi := physicalGroupedNativeEmbedding_apply_label k z ⟨none, i⟩
      have hj := physicalGroupedNativeEmbedding_apply_label k z ⟨none, j⟩
      have h := hZ _ _ hn (z none i) (z none j) hi hj
      exact (h.not_gt hZG).elim
  let q := (exchangeSectorArmSplit (X := Tori) k.val none).symm (x, y)
  have hq : q none = x := exchangeSectorArmSplit_symm_selected k.val none (x, y)
  have hqG : q ∈ G := by
    change torusDistance L (q none i) (q none j) < d
    rw [hq]
    exact hNear
  exact Measure.eqOn_open_of_ae_eq hF hG hf.continuousOn continuousOn_const hqG

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
