import BoseEinstein.WarmTransportSegmentDiameterReadout

/-! Joint physical site failure transfers to the original two-cut law. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OAI.HardSphere
open scoped Classical

open private measurable_card_filtered_dynamic from BoseEinstein.OpenArmPhysicalFreezeTests

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "X" => Torus b.side
local notation "Q" => Bool × Fin b.particles
local notation "Z" => LabelledEndpoints b × WholePeriodPathArray b
local notation "t" => s.halfTime.val
local notation "pos" => fun (z : Z) (a : Q) ↦ wholePeriodVertexPosition b s.first (Prod.fst z) a
local notation "path" => fun (z : Z) (a : Q) ↦ Prod.snd z a

/-- The observed canonical endpoints and elementary paths supply the four
local conditions used by the lifted whole-period freezing law. -/
def WarmTransportCanonicalSitePass (r reg clearance : ℝ) (cap visitors : ℕ) (z : Z) (x : X) : Prop :=
  ((Finset.univ : Finset Q).filter (fun a ↦ a.1 = false ∧ torusDistance b.side x (pos z a) < 200 * r)).card ≤ cap ∧
  ((Finset.univ : Finset Q).filter (fun a ↦ pathVisitsBall b.side (200 * r) x 0 (path z a))).card ≤ visitors ∧
  (∀ a : Q, pathVisitsBall b.side (200 * r) x 0 (path z a) →
    path z a ∉ goodSiteExactProjectedIrregular b.side t reg) ∧
  ∀ a c : Q, a ≠ c → a.1 = c.1 → torusDistance b.side x (pos z a) < 200 * r →
    torusDistance b.side x (pos z c) < 200 * r → clearance < torusDistance b.side (pos z a) (pos z c)

variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "pass" => s.WarmTransportCanonicalSitePass r reg clearance cap visitors

private theorem measurable_warmTransportCanonicalVertex (a : Q) : Measurable (fun z : Z ↦ pos z a) := by
  rcases a with ⟨d, i⟩
  cases d
  · have hp : Measurable (fun z : Z ↦ z.1.1) := measurable_fst.fst
    exact (measurable_pi_apply i).comp hp
  · have hp : Measurable (fun z : Z ↦ z.1.2) := measurable_fst.snd
    have hRead : Measurable (fun z : Z ↦ z.1.2 (s.first i)) := (measurable_pi_apply (s.first i)).comp hp
    simpa only [wholePeriodVertexPosition, ite_true, relabelConfiguration_apply] using hRead

private theorem measurable_warmTransportCanonicalPiece (a : Q) : Measurable (fun z : Z ↦ path z a) :=
  (measurable_pi_apply a).comp (measurable_snd : Measurable (Prod.snd : Z → WholePeriodPathArray b))

set_option maxHeartbeats 1000000 in
private theorem measurableSet_warmTransportCanonicalVertexNear (x : X) (a : Q) :
    MeasurableSet {z : Z | torusDistance b.side x (pos z a) < 200 * r} := by
  have hPair : Measurable (fun z : Z ↦ (x, pos z a)) :=
    measurable_const.prodMk (s.measurable_warmTransportCanonicalVertex a)
  let D : Set (Torus b.side × Torus b.side) := {p | torusDistance b.side p.1 p.2 < 200 * r}
  have hD : MeasurableSet D := (isOpen_lt (BoseEinstein.continuous_torusDistance b.side) continuous_const).measurableSet
  exact hPair hD

private theorem measurableSet_warmTransportCanonicalPieceVisits (x : X) (a : Q) :
    MeasurableSet {z : Z | pathVisitsBall b.side (200 * r) x 0 (path z a)} :=
  measurable_warmTransportCanonicalPiece a ((pathVisitsBall_isClosed b.side (200 * r) x (0 : Fin 1)).measurableSet)

private theorem measurableSet_warmTransportCanonicalAnchorCap (x : X) :
    MeasurableSet {z : Z | ((Finset.univ : Finset Q).filter
      (fun a ↦ a.1 = false ∧ torusDistance b.side x (pos z a) < 200 * r)).card ≤ cap} := by
  let near (z : Z) (a : Q) := torusDistance b.side x (pos z a) < 200 * r
  have hNear (a : Q) : MeasurableSet {z : Z | near z a} := s.measurableSet_warmTransportCanonicalVertexNear r x a
  change MeasurableSet {z : Z | ((Finset.univ : Finset Q).filter (fun a ↦ a.1 = false ∧ near z a)).card ≤ cap}
  have hCount := measurable_card_filtered_dynamic (fun _ : Z ↦ (Finset.univ : Finset Q))
    (fun z a ↦ a.1 = false ∧ near z a) (fun _ ↦ MeasurableSet.const _)
    (fun a ↦ (MeasurableSet.const _).inter (hNear a))
  convert measurableSet_le hCount (measurable_const : Measurable (fun _ : Z ↦ cap)) using 1
  ext z
  simp only [mem_ofPred_eq]
  apply Iff.of_eq
  congr 1
  congr 1
  exact @Finset.filter_congr_decidable Q Finset.univ (fun a ↦ a.1 = false ∧ near z a) _
    (fun a ↦ Classical.propDecidable (a.1 = false ∧ near z a))

private theorem measurableSet_warmTransportCanonicalVisitorCap (x : X) :
    MeasurableSet {z : Z | ((Finset.univ : Finset Q).filter
      (fun a ↦ pathVisitsBall b.side (200 * r) x 0 (path z a))).card ≤ visitors} := by
  let visits (z : Z) (a : Q) := pathVisitsBall b.side (200 * r) x 0 (path z a)
  exact measurableSet_le (measurable_card_filtered_dynamic (fun _ : Z ↦ (Finset.univ : Finset Q)) visits
    (fun _ ↦ MeasurableSet.const _) (measurableSet_warmTransportCanonicalPieceVisits r x)) measurable_const

private theorem measurableSet_warmTransportCanonicalSiteRegular (x : X) :
    MeasurableSet {z : Z | ∀ a : Q, pathVisitsBall b.side (200 * r) x 0 (path z a) →
      path z a ∉ goodSiteExactProjectedIrregular b.side t reg} := by
  let visits (z : Z) (a : Q) := pathVisitsBall b.side (200 * r) x 0 (path z a)
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro a
  rw [show {z : Z | visits z a → path z a ∉ goodSiteExactProjectedIrregular b.side t reg} =
    {z : Z | visits z a}ᶜ ∪ (fun z : Z ↦ path z a) ⁻¹' (goodSiteExactProjectedIrregular b.side t reg)ᶜ by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]]
  exact (measurableSet_warmTransportCanonicalPieceVisits r x a).compl.union
    ((measurable_warmTransportCanonicalPiece a) (measurableSet_goodSiteExactProjectedIrregular b.side t reg).compl)

set_option maxHeartbeats 1000000 in
private theorem measurableSet_warmTransportCanonicalSiteSeparated (x : X) :
    MeasurableSet {z : Z | ∀ a c : Q, a ≠ c → a.1 = c.1 → torusDistance b.side x (pos z a) < 200 * r →
      torusDistance b.side x (pos z c) < 200 * r → clearance < torusDistance b.side (pos z a) (pos z c)} := by
  let near (z : Z) (a : Q) := torusDistance b.side x (pos z a) < 200 * r
  have hNear (a : Q) : MeasurableSet {z : Z | near z a} := s.measurableSet_warmTransportCanonicalVertexNear r x a
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro c
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro _
  change MeasurableSet {z : Z | near z a → near z c → clearance < torusDistance b.side (pos z a) (pos z c)}
  rw [show {z : Z | near z a → near z c → clearance < torusDistance b.side (pos z a) (pos z c)} =
    {z : Z | near z a}ᶜ ∪ ({z : Z | near z c}ᶜ ∪ {z : Z | clearance < torusDistance b.side (pos z a) (pos z c)}) by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]]
  refine (hNear a).compl.union ((hNear c).compl.union ?_)
  have hPair : Measurable (fun z : Z ↦ (pos z a, pos z c)) :=
    (s.measurable_warmTransportCanonicalVertex a).prodMk (s.measurable_warmTransportCanonicalVertex c)
  let D : Set (Torus b.side × Torus b.side) := {p | clearance < torusDistance b.side p.1 p.2}
  have hD : MeasurableSet D := (isOpen_lt continuous_const (BoseEinstein.continuous_torusDistance b.side)).measurableSet
  exact hPair hD

theorem measurableSet_warmTransportCanonicalSitePass (x : X) : MeasurableSet {z : Z | pass z x} :=
  (s.measurableSet_warmTransportCanonicalAnchorCap r cap x).inter
    ((measurableSet_warmTransportCanonicalVisitorCap r visitors x).inter
      ((s.measurableSet_warmTransportCanonicalSiteRegular r reg x).inter
        (s.measurableSet_warmTransportCanonicalSiteSeparated r clearance x)))

variable [Fintype s.Exposed] [Fintype s.Exterior]

set_option maxHeartbeats 1500000 in
/-- A failure at every tested site under the physical freeze law is bounded
by the ordinary canonical joint site failure event under the exact original
two-cut measure. -/
theorem measure_joint_warmTransportPhysicalSiteFailure_le (v : Interaction) {I : Type*} (S : Finset I)
    (center : I → X) (hSide : ∀ d, goodSiteOscillationCutoff reg d < b.side.val / 2) :
    s.fullyLiftedFreezeMeasure v {p | ∀ i ∈ S, ¬ s.WarmTransportPhysicalSitePass r reg clearance cap visitors p (center i)} ≤
      fixedTwoCutLoopMeasure b v t s.first s.second {p | ∀ i ∈ S,
        ¬ pass (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second p) (center i)} := by
  let D : Set Z := {z | ∀ i ∈ S, ¬ pass z (center i)}
  have hD : MeasurableSet D := by
    simp only [D, Set.ofPred_forall]
    exact MeasurableSet.biInter S.countable_toSet (fun i _ ↦
      (s.measurableSet_warmTransportCanonicalSitePass r reg clearance cap visitors (center i)).compl)
  have hMap : (s.fullyLiftedFreezeMeasure v).map s.reconstructPhysicalFreeze =
      (fixedTwoCutLoopMeasure b v t s.first s.second).map (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) :=
    (s.map_fixedTwoCutLoopMeasure_eq_fullyLiftedFreeze v).symm
  calc
    _ ≤ s.fullyLiftedFreezeMeasure v (s.reconstructPhysicalFreeze ⁻¹' D) := by
      apply measure_mono
      intro p hp i hi h
      exact hp i hi (s.warmTransportPhysicalSitePass_of_reconstructed r reg clearance cap visitors p (center i) hSide
        h.1 h.2.1 h.2.2.1 h.2.2.2)
    _ = _ := by
      rw [← Measure.map_apply s.measurable_reconstructPhysicalFreeze hD, hMap,
        Measure.map_apply (measurable_fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) hD]
      rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
