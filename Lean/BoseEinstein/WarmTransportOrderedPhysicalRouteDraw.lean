import BoseEinstein.WarmTransportOrderedTerminalIntensity
import BoseEinstein.WarmTransportMeasuredGoodRoute

/-! The proposed warm path with the manuscript's terminal and interior
label choices on the held physical environment. -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

open private deletionEndpointSampler_apply from BoseEinstein.DeletionTransportEndpointSampler

noncomputable section

section Uniform

variable {E I : Type*} [MeasurableSpace E] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  (S : E → Finset I) (hS : ∀ i, MeasurableSet {e | i ∈ S e}) (fallback : I)

private def warmUniformLabelWeight (i : I) (e : E) : ℝ := if i ∈ S e then 1 else 0

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] in
include hS in
private theorem measurable_warmUniformLabelWeight (i : I) : Measurable (warmUniformLabelWeight S i) :=
  measurable_const.ite (hS i) measurable_const

omit [MeasurableSpace E] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] in
private theorem warmUniformLabelWeight_nonneg (i : I) (e : E) :
    0 ≤ warmUniformLabelWeight S i e := by
  unfold warmUniformLabelWeight
  split_ifs <;> norm_num

omit [MeasurableSpace E] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem deletionLabelWeight_warmUniformLabelWeight (e : E) :
    deletionLabelWeight (warmUniformLabelWeight S) e = ((S e).card : ℝ) := by
  unfold deletionLabelWeight warmUniformLabelWeight
  rw [← Finset.sum_filter]
  simp

local notation "det" => fun i : I ↦ Kernel.const E (Measure.dirac i)

/-- Choose uniformly from the current measurable finite set of labels. -/
def warmUniformLabelKernel : Kernel E I :=
  deletionEndpointSampler det (det fallback) (warmUniformLabelWeight S) (measurable_warmUniformLabelWeight S hS)

instance isMarkovKernel_warmUniformLabelKernel : IsMarkovKernel (warmUniformLabelKernel S hS fallback) :=
  isMarkovKernel_deletionEndpointSampler det (det fallback) (warmUniformLabelWeight S) _
    (warmUniformLabelWeight_nonneg S)

theorem warmUniformLabelKernel_singleton (e : E) (h : (S e).Nonempty) (i : I) :
    warmUniformLabelKernel S hS fallback e {i} =
      if i ∈ S e then ((S e).card : ℝ≥0∞)⁻¹ else 0 := by
  have hCard : ((S e).card : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  rw [warmUniformLabelKernel, deletionEndpointSampler_apply, deletionLabelWeight_warmUniformLabelWeight,
    ite_eq_right hCard]
  have hDet (j : I) : (det j) e {i} = if j = i then 1 else 0 := by
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_singleton i)]
    by_cases he : j = i <;> simp [he]
  simp only [hDet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hi : i ∈ S e <;> simp [warmUniformLabelWeight, hi, ENNReal.ofReal_inv_of_pos, h.card_pos]

end Uniform

namespace OpenArmWholePeriodStitch

open OpenArmFreezeContext OAI.HardSphere GoodSiteRouting

set_option quotPrecheck false
variable {b : Box} {k m base depth : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "S" => Child (base ^ depth)
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "measLabels" => s.measurableSet_mem_warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "term" => s.warmTransportOrderedTerminalLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill

variable (α : ℝ) (home region : Child (base ^ depth) → Set (Torus b.side)) (hHome : ∀ j, MeasurableSet (home j))
  (j₁ j₂ : Child (base ^ depth))

/-- A site at either endpoint uses its terminal hit weight. Every other
site uses the uniform law on held original labels with that home. -/
def warmTransportOrderedSiteLabelKernel (j : S) : Kernel Held (Fin (m + 1)) :=
  if j = j₁ ∨ j = j₂ then term α (home j) (region j) (hHome j)
  else warmUniformLabelKernel (labels (home j)) (measLabels (home j) (hHome j)) 0

local notation "siteDraw" => s.warmTransportOrderedSiteLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill
  α home region hHome j₁ j₂

theorem isMarkovKernel_warmTransportOrderedSiteLabelKernel (hα : 0 ≤ α) (j : S) :
    IsMarkovKernel (siteDraw j) := by
  unfold warmTransportOrderedSiteLabelKernel
  split_ifs
  · exact s.isMarkovKernel_warmTransportOrderedTerminalLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill
      hα _ _ _
  · infer_instance

theorem warmTransportOrderedSiteLabelKernel_interior (j : S) (h₁ : j ≠ j₁) (h₂ : j ≠ j₂)
    (a : Held) (h : (labels (home j) a).Nonempty) (i : Fin (m + 1)) :
    siteDraw j a {i} = if i ∈ labels (home j) a then ((labels (home j) a).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [warmTransportOrderedSiteLabelKernel, ite_eq_right (not_or.mpr ⟨h₁, h₂⟩)]
  convert warmUniformLabelKernel_singleton (labels (home j)) (measLabels (home j) (hHome j)) 0 a h i using 1
  congr 1

variable (hb : 4 ≤ base) (obstacle : Finset (Child base) → Option (Obstacle base))
  (hObstacle : ∀ D u, Safe (obstacle D) u → u ∉ D) (x y : ℕ → Child base)
  (Good : s.WarmTransportOrderedHeld t mark hRoot → (j : ℕ) → Child (base ^ j) → Prop)
  (hGood : ∀ j (u : Child (base ^ j)), MeasurableSet {a | Good a j u})

local notation "route" => warmMeasuredGoodRoute (depth := depth) hb obstacle hObstacle x y Good hGood

/-- Draw the actual good-site route, then the independent physical
labels. Its route part retains the explicit rejection outcome. -/
def warmTransportOrderedPhysicalRouteDraw (hα : 0 ≤ α) :
    Kernel Held (WarmRouteOutput base depth x y × (S → Fin (m + 1))) :=
  letI := isMarkovKernel_warmMeasuredGoodRoute (depth := depth) hb obstacle hObstacle x y Good hGood
  letI : ∀ j : S, IsMarkovKernel ((siteDraw j).comap
      (Prod.fst : Held × WarmRouteOutput base depth x y → Held) measurable_fst) :=
    fun j ↦ by
      let := s.isMarkovKernel_warmTransportOrderedSiteLabelKernel t mark hRoot hFrozen
        v r reg clearance cap visitors fill α home region hHome j₁ j₂ hα j
      infer_instance
  warmTransportRouteLabelDraw route (fun j ↦ (siteDraw j).comap Prod.fst measurable_fst)

local notation "draw" => s.warmTransportOrderedPhysicalRouteDraw t mark hRoot hFrozen v r reg clearance cap visitors fill
  α home region hHome j₁ j₂ hb obstacle hObstacle x y Good hGood

theorem isMarkovKernel_warmTransportOrderedPhysicalRouteDraw (hα : 0 ≤ α) : IsMarkovKernel (draw hα) := by
  unfold warmTransportOrderedPhysicalRouteDraw
  infer_instance

/-- Exact joint mass of an actual route and an ordered label assignment. -/
theorem warmTransportOrderedPhysicalRouteDraw_singleton (hα : 0 ≤ α)
    (a : Held) (p : WarmRouteOutput base depth x y) (i : S → Fin (m + 1)) :
    draw hα a {(p, i)} = (route a {p}) * ∏ j, siteDraw j a {i j} := by
  unfold warmTransportOrderedPhysicalRouteDraw
  rw [warmTransportRouteLabelDraw_singleton]
  rfl

end OpenArmWholePeriodStitch
end
end BoseEinstein
