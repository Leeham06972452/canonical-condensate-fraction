import BoseEinstein.WarmTransportOrderedPhysicalRouteDraw

/-! A positive proposed path and its held label assignment determine
the injective ordered list of original physical marks used by transport. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set SimpleGraph OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private deletionEndpointSampler_apply from BoseEinstein.DeletionTransportEndpointSampler

noncomputable section
set_option quotPrecheck false

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "X" => Torus b.side
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "term" => s.warmTransportOrderedTerminalLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill
local notation "weight" => s.warmTransportOrderedEndpointLabelWeight t mark hRoot hFrozen v r reg clearance cap visitors fill

/-- The normalized terminal draw gives mass only to physical home labels
when the terminal intensity is positive. -/
theorem mem_warmTransportOrderedHomeLabels_of_terminalLabel_pos
    {α : ℝ} (home U : Set X) (hHome : MeasurableSet home) (a : Held)
    (hMass : 0 < deletionLabelWeight (weight α home U) a) (i : Fin (m + 1))
    (h : 0 < term α home U hHome a {i}) : i ∈ labels home a := by
  by_contra hi
  have hz : weight α home U i a = 0 := by
    simp [warmTransportOrderedEndpointLabelWeight, warmTransportEndpointLabelWeight, hi]
  unfold warmTransportOrderedTerminalLabelKernel at h
  rw [deletionEndpointSampler_apply, ite_eq_right hMass.ne'] at h
  have hDet (j : Fin (m + 1)) :
      (Kernel.const Held (Measure.dirac j)) a {i} = if j = i then 1 else 0 := by
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_singleton i)]
    by_cases he : j = i <;> simp [he]
  simp only [hDet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hz, zero_div, ENNReal.ofReal_zero, lt_self_iff_false] at h

variable {base depth : ℕ}
local notation "Site" => Child (base ^ depth)

variable (α : ℝ) (home region : Child (base ^ depth) → Set (Torus b.side)) (hHome : ∀ j, MeasurableSet (home j))
  (j₁ j₂ : Child (base ^ depth))

local notation "siteDraw" => s.warmTransportOrderedSiteLabelKernel t mark hRoot hFrozen v r reg clearance cap visitors fill
  α home region hHome j₁ j₂

/-- Every positive label atom on a usable site has that physical home. -/
theorem mem_warmTransportOrderedHomeLabels_of_siteLabel_pos (a : Held) (j : Site)
    (hEnd : j = j₁ ∨ j = j₂ → 0 < deletionLabelWeight (weight α (home j) (region j)) a)
    (hInt : j ≠ j₁ → j ≠ j₂ → (labels (home j) a).Nonempty)
    (i : Fin (m + 1)) (h : 0 < siteDraw j a {i}) :
    i ∈ labels (home j) a := by
  by_cases hTerminal : j = j₁ ∨ j = j₂
  · rw [warmTransportOrderedSiteLabelKernel, ite_eq_left hTerminal] at h
    exact s.mem_warmTransportOrderedHomeLabels_of_terminalLabel_pos t mark hRoot hFrozen v r reg clearance
      cap visitors fill (home j) (region j) (hHome j) a (hEnd hTerminal) i h
  · obtain ⟨h₁, h₂⟩ := not_or.mp hTerminal
    rw [s.warmTransportOrderedSiteLabelKernel_interior t mark hRoot hFrozen v r reg clearance cap visitors fill
      α home region hHome j₁ j₂ j h₁ h₂ a (hInt h₁ h₂) i] at h
    by_contra hi
    simp [hi] at h

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
/-- Disjoint physical homes and the simple path property make the
selected label map injective. -/
theorem injective_warmTransportPhysicalRouteLabels {a₁ a₂ : Site} (p : (periodicGrid (base ^ depth)).Path a₁ a₂)
    (a : Held) (assign : Site → Fin (m + 1))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (home i) (home j))
    (hAssign : ∀ j ∈ p.val.support, assign j ∈ labels (home j) a) :
    Function.Injective (fun i : Fin (p.val.length + 1) ↦ assign (p.val.getVert i)) := by
  intro i j h
  apply Fin.ext
  apply p.property.getVert_injOn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt)
  by_contra hne
  have hI := hAssign (p.val.getVert i) (p.val.getVert_mem_support i)
  have hJ := hAssign (p.val.getVert j) (p.val.getVert_mem_support j)
  simp only [warmTransportOrderedHomeLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hI hJ
  change assign (p.val.getVert i) = assign (p.val.getVert j) at h
  rw [← h] at hJ
  exact Set.disjoint_left.mp (hDisjoint _ _ hne) hI hJ

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
/-- The physical moving set produced by the sampled ordered route. -/
def warmTransportPhysicalRouteMarks {a₁ a₂ : Site} (p : (periodicGrid (base ^ depth)).Path a₁ a₂)
    (a : Held) (assign : Site → Fin (m + 1))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (home i) (home j))
    (hAssign : ∀ j ∈ p.val.support, assign j ∈ labels (home j) a) :
    Fin (p.val.length + 1) ↪ s.Active :=
  (⟨fun i ↦ assign (p.val.getVert i),
    s.injective_warmTransportPhysicalRouteLabels t mark hRoot hFrozen home p a assign hDisjoint hAssign⟩ :
      Fin (p.val.length + 1) ↪ Fin (m + 1)).trans mark



omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
theorem warmTransportPhysicalRouteMarks_support_subset {a₁ a₂ : Site}
    (p : (periodicGrid (base ^ depth)).Path a₁ a₂) (a : Held) (assign : Site → Fin (m + 1))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (home i) (home j))
    (hAssign : ∀ j ∈ p.val.support, assign j ∈ labels (home j) a) :
    deletionOrderedRouteSupport
        (s.warmTransportPhysicalRouteMarks t mark hRoot hFrozen home p a assign hDisjoint hAssign) ⊆
      deletionOrderedRouteSupport mark := by
  intro j hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
  apply Finset.mem_map.mpr
  exact ⟨assign (p.val.getVert i), Finset.mem_univ _, rfl⟩

variable (hb : 4 ≤ base) (obstacle : Finset (Child base) → Option (Obstacle base))
  (hObstacle : ∀ D u, Safe (obstacle D) u → u ∉ D) (x y : ℕ → Child base)
  (Good : s.WarmTransportOrderedHeld t mark hRoot → (j : ℕ) → Child (base ^ j) → Prop)
  (hGood : ∀ j (u : Child (base ^ j)), MeasurableSet {a | Good a j u})

local notation "draw" => s.warmTransportOrderedPhysicalRouteDraw t mark hRoot hFrozen v r reg clearance cap visitors fill
  α home region hHome j₁ j₂ hb obstacle hObstacle x y Good hGood

/-- The positive joint path/label atoms produce actual retained labels
at every visited site. -/
theorem warmTransportOrderedPhysicalRouteDraw_assign_support (hα : 0 ≤ α)
    (a : Held) (p : (periodicGrid (base ^ depth)).Path (ancestor x depth) (ancestor y depth))
    (assign : Site → Fin (m + 1))
    (hEnd : ∀ j, j = j₁ ∨ j = j₂ → 0 < deletionLabelWeight (weight α (home j) (region j)) a)
    (hInt : ∀ j ∈ p.val.support, j ≠ j₁ → j ≠ j₂ → (labels (home j) a).Nonempty)
    (h : 0 < draw hα a {(WarmRouteOutput.route p, assign)}) :
    ∀ j ∈ p.val.support, assign j ∈ labels (home j) a := by
  intro j hj
  rw [s.warmTransportOrderedPhysicalRouteDraw_singleton t mark hRoot hFrozen v r reg clearance cap visitors fill
    α home region hHome j₁ j₂ hb obstacle hObstacle x y Good hGood hα] at h
  have hPos : 0 < siteDraw j a {assign j} := by
    by_contra hZero
    have hz : siteDraw j a {assign j} = 0 := le_antisymm (le_of_not_gt hZero) bot_le
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero] at h
    exact (lt_irrefl _) h
  exact s.mem_warmTransportOrderedHomeLabels_of_siteLabel_pos t mark hRoot hFrozen v r reg clearance cap visitors fill
    α home region hHome j₁ j₂ a j (hEnd j) (hInt j hj) (assign j) hPos

end
end BoseEinstein.OpenArmWholePeriodStitch
