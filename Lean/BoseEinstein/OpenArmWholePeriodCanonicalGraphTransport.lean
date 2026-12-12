import BoseEinstein.OpenArmWholePeriodCanonicalSideTransport

/-! The actual bounded-degree cutoff graph in stable physical anchor coordinates. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private armStart armEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "eA" => s.canonicalFibrePhysicalArmEquiv D a c hFree
local notation "eV" => s.canonicalFibreExposedEquiv D a c hFree
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "eR" => s.canonicalFibreSurvivorEquiv D t hFree hFrozen hSelected a c
local notation "V" => MeasurableEquiv.piCongrLeft (fun _ : (s').Exposed ↦ Torus b.side) eV

/-- Transport the two incident arms of each physical edge. -/
def canonicalFibreMutualEdgeEquiv : s.MutualEdge F ≃ (s').MutualEdge F where
  toFun := Sym2.map eR
  invFun := Sym2.map (eR).symm
  left_inv o := o.inductionOn fun j i ↦ by erw [Sym2.map_mk, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv o := o.inductionOn fun j i ↦ by erw [Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

local notation "eE" => s.canonicalFibreMutualEdgeEquiv D t hFree hFrozen hSelected a c

theorem canonicalFibreMutualEdgeEquiv_ends (e : s.MutualEdge F) :
    (eE e).toFinset = e.toFinset.map (eR).toEmbedding := by
  ext j
  change j ∈ (Sym2.map eR e).toFinset ↔ _
  constructor
  · intro hj
    obtain ⟨i, hi, hji⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hj)
    exact Finset.mem_map.mpr ⟨i, Sym2.mem_toFinset.mpr hi, hji⟩
  · intro hj
    obtain ⟨i, hi, hji⟩ := Finset.mem_map.mp hj
    exact Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨i, Sym2.mem_toFinset.mp hi, hji⟩)

private theorem freezePins_anchor_canonicalFibre (z : s.ExposedArray) (j : s.Arm) :
    ((s').freezePins (eA j) (V z)).1 0 = (s.freezePins j z).1 0 := by
  rw [s.canonicalFibrePhysicalArm_freezePins D a c hFree z j, s.freezePins_eq_exposed]

private theorem observedFreezeAnchor_canonicalFibre (z : s.ExposedArray) (j : R) :
    (s').observedFreezeAnchor F (V z) (eR j) = s.observedFreezeAnchor F z j := by
  unfold observedFreezeAnchor
  erw [s.canonicalFibreSurvivorEquiv_arm D t hFree hFrozen hSelected a c j]
  exact s.freezePins_anchor_canonicalFibre D hFree a c z (s.freezeArmIndex j.val)

private theorem freezeAnchorNeighbors_card_canonicalFibre (r : ℝ) (z : s.ExposedArray) (j : R) :
    ((s').freezeAnchorNeighbors F r (V z) (eR j)).card = (s.freezeAnchorNeighbors F r z j).card := by
  have hMap : (s.freezeAnchorNeighbors F r z j).map (eA).toEmbedding = (s').freezeAnchorNeighbors F r (V z) (eR j) := by
    ext p
    obtain ⟨q, rfl⟩ := (eA).surjective p
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    unfold freezeAnchorNeighbors
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [s.observedFreezeAnchor_canonicalFibre D t hFree hFrozen hSelected a c z j, s.freezePins_anchor_canonicalFibre D hFree a c z q]
  rw [← hMap, Finset.card_map]

private theorem mem_freezeCutoffEdges_mk (u : OpenArmWholePeriodStitch b k) (F₀ : Finset u.Active) (r : ℝ)
    (cap : ℕ) (z : u.ExposedArray) (i j : RemainingArm F₀) :
    s(i,j) ∈ u.freezeCutoffEdges F₀ r cap z ↔ i ≠ j ∧
      torusDistance b.side (u.observedFreezeAnchor F₀ z i) (u.observedFreezeAnchor F₀ z j) ≤ 21 * r ∧
      (u.freezeAnchorNeighbors F₀ r z i).card ≤ cap ∧ (u.freezeAnchorNeighbors F₀ r z j).card ≤ cap := by
  rw [u.mem_freezeCutoffEdges, Sym2.mk_isDiag_iff]
  have h : s((s(i,j) : Sym2 (RemainingArm F₀)).out.1, (s(i,j) : Sym2 (RemainingArm F₀)).out.2) = s(i,j) := Quot.out_eq _
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [h₁, h₂]
  · simp only [h₁, h₂, torusDistance_comm b.side (u.observedFreezeAnchor F₀ z j) (u.observedFreezeAnchor F₀ z i)]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm

/-- The physical cutoff graph itself is the image of the same bounded
anchor graph in the original coordinates. -/
theorem canonicalFibreFreezeCutoffEdges_map (r : ℝ) (cap : ℕ) (z : s.ExposedArray) :
    (s.freezeCutoffEdges F r cap z).map (eE).toEmbedding = (s').freezeCutoffEdges F r cap (V z) := by
  ext p
  obtain ⟨e, rfl⟩ := (eE).surjective p
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  induction e using Sym2.inductionOn with
  | hf i j =>
    change s(i,j) ∈ s.freezeCutoffEdges F r cap z ↔ s(eR i, eR j) ∈ (s').freezeCutoffEdges F r cap (V z)
    erw [mem_freezeCutoffEdges_mk s F r cap z i j, mem_freezeCutoffEdges_mk (s') F r cap (V z) (eR i) (eR j)]
    rw [s.observedFreezeAnchor_canonicalFibre D t hFree hFrozen hSelected a c z i,
      s.observedFreezeAnchor_canonicalFibre D t hFree hFrozen hSelected a c z j,
      s.freezeAnchorNeighbors_card_canonicalFibre D t hFree hFrozen hSelected a c r z i,
      s.freezeAnchorNeighbors_card_canonicalFibre D t hFree hFrozen hSelected a c r z j]
    exact and_congr ((eR).injective.ne_iff.symm) Iff.rfl

/-- The same graph appears in the actual split-root densities. -/
theorem canonicalFibreOpenRootObservedCutoff_map (r : ℝ) (cap : ℕ) (x : Torus b.side) (z : Z) :
    (s.openRootObservedCutoff t.root x r cap F z).map (eE).toEmbedding = (s').openRootObservedCutoff (t').root x r cap F (L z) := by
  let u := (s.splitRootExposed t.root).symm (x, z.1.1)
  let eI := s.canonicalFibreMarkEquiv D a c hFree
  let V₀ := MeasurableEquiv.piCongrLeft (fun _ : (s').RootRemovedExposed (eI t.root) ↦ Torus b.side)
    (s.canonicalFibreRootRemovedExposedEquiv D a c hFree t.root)
  change (s.freezeCutoffEdges F r cap u).map (eE).toEmbedding =
    (s').freezeCutoffEdges F r cap (((s').splitRootExposed (eI t.root)).symm (x, V₀ z.1.1))
  erw [← s.canonicalFibreExposed_insertRoot D a c hFree t.root x z.1.1]
  exact s.canonicalFibreFreezeCutoffEdges_map D t hFree hFrozen hSelected a c r cap u

end
end BoseEinstein.OpenArmWholePeriodStitch
