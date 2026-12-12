import BoseEinstein.ExchangeFillingManyChartLowerHardSphereInput
import BoseEinstein.ExchangeFillingManyChartSmoothSupport
import BoseEinstein.ExchangeFillingManyChartCanonicalSmoothCore

/-! The retained lower physical and auxiliary arms belong to one strict hard-sphere core. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical Topology ENNReal BigOperators
noncomputable section

open private exchangeFillingHardSphere_tsupport from BoseEinstein.ExchangeFillingHardSphereClearanceWave

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "S" => Option (C × Bool)
local notation "I" => Fin (m + 1)
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "Tori" => fun s : S ↦ Torus (outputSpeciesSide L M s)
local notation "Occ" => ExchangeOccupations S (Fintype.card I)
local notation "η" => fun s : S ↦ (volume : Measure (Tori s))
local notation "μ" => Measure.pi (fun _ : I ↦ pointVolume C L M)
local notation "B[" k "," s "]" => Box.mk ((Subtype.val k) s) (outputSpeciesSide L M s)

/-- The physical arm and every retained auxiliary arm of the lower exchange. -/
def IsLowerLiveSpecies (s : S) : Prop := ∀ c, s ≠ some (c, true)

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem livePairWeight_lowerLiveSpecies (s : S) (hs : IsLowerLiveSpecies s) (d : ℝ)
    (x y : Tori s) :
    livePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M)
      (outputPointOfSpecies L M ⟨s, (outputSpeciesTorusEquiv s).symm x⟩)
      (outputPointOfSpecies L M ⟨s, (outputSpeciesTorusEquiv s).symm y⟩) =
        hardCoreTorusPairWeight d (outputSpeciesSide L M s) x y := by
  rcases s with _ | ⟨c, b⟩
  · rfl
  · cases b with
    | false =>
      change (if c = c then hardCoreTorusPairWeight d M x y else 0) = hardCoreTorusPairWeight d M x y
      simp
    | true => exact (hs c rfl).elim

section Grouped

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀]
local notation "GOcc" => ExchangeOccupations S (Fintype.card I₀)
local notation "λ₀" => Measure.pi (fun _ : I₀ ↦ pointVolume C L M)

set_option maxHeartbeats 2200000 in
omit [MeasurableSingletonClass C] in
/-- A positive lower live-pair clearance yields strict smooth support for
every grouped live arm, including each actual auxiliary torus. -/
theorem tsupport_lowerLiveGroupedArmValue_hardSphere (k : GOcc) (s : S) (hs : IsLowerLiveSpecies s)
    {V : (I₀ → Point) → ℂ} (hV : OutputBranchSmooth V) {a d : ℝ} (had : a < d)
    (hCore : ∀ᵐ z ∂λ₀, ∀ i j : I₀, i ≠ j →
      livePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M) (z i) (z j) ≠ 0 → V z = 0)
    (y : ExchangeSectorSpectators (X := Tori) k.val s) :
    tsupport (fun x ↦ physicalGroupedArmValue k s V (x, y)) ⊆ hardSphereDomain B[k,s] a := by
  let b : Box := B[k,s]
  let f := physicalGroupedOutputValue k V
  let ν := exchangeSectorMeasure η k.val
  let _ : ν.IsOpenPosMeasure := by unfold ν exchangeSectorMeasure; infer_instance
  have hf : Continuous f := continuous_physicalGroupedOutputValue k hV
  refine exchangeFillingHardSphere_tsupport b had _ (fun x i j hij hNear ↦ ?_)
  let P (z : ExchangeSectorPositions Tori k.val) := torusDistance b.side (z s i) (z s j)
  have hPi : Continuous (fun z : ExchangeSectorPositions Tori k.val ↦ z s i) :=
    (continuous_apply i).comp (continuous_apply s)
  have hPj : Continuous (fun z : ExchangeSectorPositions Tori k.val ↦ z s j) :=
    (continuous_apply j).comp (continuous_apply s)
  have hP : Continuous P := by
    have h := (continuous_torusDistance (outputSpeciesSide L M s)).comp (hPi.prodMk hPj)
    convert h using 1
    rfl
  let G := {z | P z < d}
  have hG : IsOpen G := isOpen_lt hP continuous_const
  have hF : f =ᵐ[ν.restrict G] (fun _ ↦ 0) := by
    apply (ae_restrict_iff' hG.measurableSet).2
    filter_upwards [(physicalGroupedNativeEmbedding_quasiMeasurePreserving k).ae hCore] with z hz hZG
    let e := physicalGroupedNativeLabel k
    have hn : e ⟨s, i⟩ ≠ e ⟨s, j⟩ := fun h ↦ hij.ne ((Sigma.mk.inj_iff.mp (e.injective h)).2.eq)
    have hNear : hardCoreTorusPairWeight d b.side (z s i) (z s j) ≠ 0 := by
      have h : torusDistance b.side (z s i) (z s j) ≤ d := (show P z < d from hZG).le
      simp [hardCoreTorusPairWeight, h]
    have hi := physicalGroupedNativeEmbedding_apply_label k z ⟨s, i⟩
    have hj := physicalGroupedNativeEmbedding_apply_label k z ⟨s, j⟩
    have hEq := congrArg₂ (livePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M)) hi hj
    have hWeight : livePairWeight (hardCoreTorusPairWeight d L) (hardCoreTorusPairWeight d M)
        (physicalGroupedNativeEmbedding k z (e ⟨s, i⟩)) (physicalGroupedNativeEmbedding k z (e ⟨s, j⟩)) ≠ 0 := by
      rw [hEq, livePairWeight_lowerLiveSpecies s hs]
      exact hNear
    have hMass := hz _ _ hn hWeight
    simp only [f, physicalGroupedOutputValue, hMass, mul_zero]
  let q := (exchangeSectorArmSplit (X := Tori) k.val s).symm (x, y)
  have hq : q s = x := exchangeSectorArmSplit_symm_selected k.val s (x, y)
  have hqG : q ∈ G := by
    change torusDistance b.side (q s i) (q s j) < d
    rw [hq]
    exact hNear
  exact Measure.eqOn_open_of_ae_eq hF hG hf.continuousOn continuousOn_const hqG

end Grouped

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- A smooth native core with the actual Dirichlet conditions on all retained arms. -/
def manyChartLowerHardSphereBosonicCore (a : SideLength) : Set ((I → Point) → ℂ) :=
  {V ∈ manyChartSmoothBosonicCore | ∀ (k : Occ) (s : S), IsLowerLiveSpecies s →
    ∀ y : ExchangeSectorSpectators (X := Tori) k.val s,
      tsupport (fun x ↦ physicalGroupedArmValue k s V (x, y)) ⊆ hardSphereDomain B[k,s] a.val}

variable (k : Option C → ℕ)
local notation "Labels" => Σ s, Fin (k s)

set_option maxHeartbeats 1500000 in
/-- Every actual smooth lower exchange of independently interacting core tests
lands in the simultaneous retained Dirichlet core. -/
theorem lowerJointValue_mem_manyChartLowerHardSphereBosonicCore (E : Labels ≃ I) {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    {a : SideLength} (ha : a.val < min (K / 2) (2 * r))
    (f : ∀ s, SmoothTest (inputSpeciesBox L M k s) (.hardSphere a)) :
    F.jointValue (F.lowerScreenAngle H K r) (symmetricProductValueAt L M k E f) ∈ manyChartLowerHardSphereBosonicCore a := by
  let U := symmetricProductValueAt L M k E f
  have hSmooth := F.lowerJointValue_mem_manyChartSmoothBosonicCore k E hK hF hr hrL f
  obtain ⟨d, hda, hd, hMargin⟩ := exists_nativeHardSphereProduct_support_margin k f ha
  have hOutput := F.canonicalLower_joint_hardCore_ae hK hr hF (hd.trans (min_le_left _ _)) (hd.trans (min_le_right _ _))
    (List.finRange (m + 1)) (List.nodup_finRange _) List.mem_finRange U (measurable_symmetricProductValueAt L M k E f)
    (k none) (symmetricProductValueAt_fixedPhysicalNumber L M k E f)
    (Eventually.of_forall (symmetricProductValueAt_liveHardCore k E f hMargin))
  exact ⟨hSmooth, fun q s hs y ↦ tsupport_lowerLiveGroupedArmValue_hardSphere q s hs hSmooth.1 hda hOutput y⟩

/-- The single closed kinetic graph of the genuine lower exchange enforces
Dirichlet form conditions simultaneously on the physical arm and on every live auxiliary. -/
theorem exists_lowerSymmetricProduct_liveHardSphereCore_kinetic (E : Labels ≃ I) {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    {a : SideLength} (ha : a.val < min (K / 2) (2 * r))
    (u : ∀ s, Jet (inputSpeciesBox L M k s))
    (hu : ∀ s, u s ∈ formDomain (inputSpeciesBox L M k s) (.hardSphere a))
    (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    let θ := F.lowerScreenAngle H K r (ι := I)
    ∃ e : I × Fin 3 → Lp ℂ 2 μ,
      (F.jointIsometry θ (F.measurable_lowerScreenAngle H K r) (F.lowerScreenAngle_physical_zero H K r)
        (symmetricProductJetAt L M k E u).1, e) ∈ closure (outputDirectionalJets (manyChartLowerHardSphereBosonicCore a)) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ s, ∑ q : Direction (inputSpeciesBox L M k s), ‖(u s).2 q‖ ^ 2) +
        ∑ q, ∫ x, (F.kineticWeight θ q x).toReal * ‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2
          ∂(Measure.pi fun _ : I ↦ inputVolume C L M) :=
  F.exists_lowerSymmetricProduct_totalOutputKinetic k E hK hF hr hrL u hu hNorm _
    (F.lowerJointValue_mem_manyChartLowerHardSphereBosonicCore k E hK hF hr hrL ha)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
