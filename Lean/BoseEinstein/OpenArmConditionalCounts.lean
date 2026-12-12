import BoseEinstein.OpenArmConditionalComponents
import OAI.Analysis.HardSphere.Geometry.BadGraph

/-!
# Counting connected families of interaction edges

At a fixed root and support size, the interaction graph bounds the
number of connected supports. For each support, only vertices in that
support can contribute candidate edges. The two counts give a bound
exponential in the number of incident arms, with a degree-dependent base.
-/

namespace BoseEinstein

open scoped Classical BigOperators

noncomputable section

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The graph of pairs of distinct arms joined by an interaction edge. -/
def openArmInteractionGraph (ends : E → Finset V) (edges : Finset E) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ e ∈ edges, a ∈ ends e ∧ b ∈ ends e
  symm := ⟨fun _ _ ⟨hne, e, he, ha, hb⟩ ↦ ⟨hne.symm, e, he, hb, ha⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Connected edge families incident to a root and with a specified
number of incident arms. -/
def openArmRootedEdgeFamilies (ends : E → Finset V) (edges : Finset E) (r : V) (j : ℕ) :
    Finset (Finset E) :=
  edges.powerset.filter fun F ↦ OpenArmConnected ends F ∧ r ∈ openArmSupport ends F ∧
    (openArmSupport ends F).card = j

omit [DecidableEq E] in
private theorem openArmInteractionGraph_degree_le [Fintype V]
    (ends : E → Finset V) (edges : Finset E) (hEnds : ∀ e ∈ edges, (ends e).card = 2)
    (Δ : ℕ) (hDegree : ∀ a, (edges.filter fun e ↦ a ∈ ends e).card ≤ Δ) (a : V) :
    (openArmInteractionGraph ends edges).degree a ≤ Δ := by
  let G := openArmInteractionGraph ends edges
  let B := edges.filter fun e ↦ a ∈ ends e
  let others (e : E) := (ends e).erase a
  have hNeighbor : G.neighborFinset a ⊆ B.biUnion others := by
    intro b hb
    have hAdj : G.Adj a b := (G.mem_neighborFinset a b).mp hb
    obtain ⟨hne, e, he, hae, hbe⟩ := hAdj
    exact Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he, hae⟩, Finset.mem_erase.mpr ⟨hne.symm, hbe⟩⟩
  have hOthers (e : E) (he : e ∈ B) : (others e).card = 1 := by
    obtain ⟨heE, hae⟩ := Finset.mem_filter.mp he
    dsimp only [others]
    rw [Finset.card_erase_of_mem hae, hEnds e heE]
  calc
    _ ≤ (B.biUnion others).card := Finset.card_le_card hNeighbor
    _ ≤ ∑ e ∈ B, (others e).card := Finset.card_biUnion_le
    _ = B.card := by simp [Finset.sum_congr rfl hOthers]
    _ ≤ Δ := hDegree a

omit [DecidableEq E] in
private theorem openArm_reachable_in_support_graph
    (ends : E → Finset V) {edges F : Finset E} (hF : F ⊆ edges) {a b : V}
    (h : OpenArmReach ends F a b) :
    (OAI.HardSphere.Lattice.badGraph (openArmInteractionGraph ends edges)
      (openArmSupport ends F)).Reachable a b := by
  induction h with
  | refl => exact .refl _
  | @tail u v _ hStep ih =>
    obtain ⟨e, he, hu, hv⟩ := hStep
    by_cases huv : u = v
    · simpa only [huv] using ih
    · apply ih.trans
      apply SimpleGraph.Adj.reachable
      exact ⟨Finset.mem_biUnion.mpr ⟨e, he, hu⟩, Finset.mem_biUnion.mpr ⟨e, he, hv⟩,
        huv, e, hF he, hu, hv⟩

private def openArmEdgesOn (ends : E → Finset V) (edges : Finset E) (S : Finset V) :
    Finset E :=
  edges.filter fun e ↦ ends e ⊆ S

private theorem openArmEdgesOn_card_le
    (ends : E → Finset V) (edges : Finset E) (hEnds : ∀ e ∈ edges, (ends e).card = 2)
    (Δ : ℕ) (hDegree : ∀ a, (edges.filter fun e ↦ a ∈ ends e).card ≤ Δ) (S : Finset V) :
    (openArmEdgesOn ends edges S).card ≤ Δ * S.card := by
  let incident (a : V) := edges.filter fun e ↦ a ∈ ends e
  have hSub : openArmEdgesOn ends edges S ⊆ S.biUnion incident := by
    intro e he
    obtain ⟨heE, hES⟩ := Finset.mem_filter.mp he
    have hNonempty : (ends e).Nonempty :=
      Finset.card_pos.mp (by rw [hEnds e heE]; decide)
    obtain ⟨a, ha⟩ := hNonempty
    exact Finset.mem_biUnion.mpr ⟨a, hES ha, Finset.mem_filter.mpr ⟨heE, ha⟩⟩
  calc
    _ ≤ (S.biUnion incident).card := Finset.card_le_card hSub
    _ ≤ ∑ a ∈ S, (incident a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ S, Δ := Finset.sum_le_sum fun a _ ↦ hDegree a
    _ = _ := by simp [Nat.mul_comm]

set_option maxHeartbeats 800000 in
/-- A degree bound of `Δ` gives at most `(2 ^ (2 * Δ)) ^ j` connected
edge families incident to a specified arm with support of cardinality
`j`. -/
theorem openArmRootedEdgeFamilies_card_le [Fintype V]
    (ends : E → Finset V) (edges : Finset E) (hEnds : ∀ e ∈ edges, (ends e).card = 2)
    (Δ : ℕ) (hDegree : ∀ a, (edges.filter fun e ↦ a ∈ ends e).card ≤ Δ)
    (r : V) (j : ℕ) :
    (openArmRootedEdgeFamilies ends edges r j).card ≤ ((2 : ℕ) ^ (2 * Δ)) ^ j := by
  let G := openArmInteractionGraph ends edges
  let supports := OAI.HardSphere.Lattice.rootedAnimals G r j
  let allowed (S : Finset V) := (openArmEdgesOn ends edges S).powerset
  have hSub : openArmRootedEdgeFamilies ends edges r j ⊆ supports.biUnion allowed := by
    intro F hF
    obtain ⟨hFE, hConnected, hr, hj⟩ : F ⊆ edges ∧ OpenArmConnected ends F ∧
        r ∈ openArmSupport ends F ∧ (openArmSupport ends F).card = j := by
      simpa [openArmRootedEdgeFamilies] using hF
    let S := openArmSupport ends F
    refine Finset.mem_biUnion.mpr ⟨S, ?_, Finset.mem_powerset.mpr ?_⟩
    · simp only [supports, OAI.HardSphere.Lattice.rootedAnimals, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hr, hj, fun a ha ↦
        openArm_reachable_in_support_graph ends hFE (hConnected.2 r hr a ha)⟩
    · intro e he
      exact Finset.mem_filter.mpr ⟨hFE he, fun a ha ↦
        Finset.mem_biUnion.mpr ⟨e, he, ha⟩⟩
  have hAllowed (S : Finset V) (hS : S ∈ supports) : (allowed S).card ≤ 2 ^ (Δ * j) := by
    obtain ⟨_, hCard, _⟩ :
        r ∈ S ∧ S.card = j ∧ ∀ a ∈ S, (OAI.HardSphere.Lattice.badGraph G S).Reachable r a := by
      simpa [supports, OAI.HardSphere.Lattice.rootedAnimals] using hS
    show ((openArmEdgesOn ends edges S).powerset).card ≤ _
    rw [Finset.card_powerset, ← hCard]
    exact Nat.pow_le_pow_right (by decide) (openArmEdgesOn_card_le ends edges hEnds Δ hDegree S)
  have hSupports : supports.card ≤ (2 ^ Δ) ^ j :=
    OAI.HardSphere.Lattice.rootedAnimals_card_le G Δ
      (openArmInteractionGraph_degree_le ends edges hEnds Δ hDegree) r j
  calc
    _ ≤ (supports.biUnion allowed).card := Finset.card_le_card hSub
    _ ≤ ∑ S ∈ supports, (allowed S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ supports, 2 ^ (Δ * j) := Finset.sum_le_sum hAllowed
    _ = supports.card * 2 ^ (Δ * j) := by simp
    _ ≤ (2 ^ Δ) ^ j * 2 ^ (Δ * j) := Nat.mul_le_mul_right _ hSupports
    _ = _ := by rw [pow_mul 2 Δ j, ← mul_pow, ← pow_add, two_mul]

end
end BoseEinstein
