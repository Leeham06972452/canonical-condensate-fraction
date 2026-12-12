import BoseEinstein.PairedPinnedGroupSplit
import BoseEinstein.VacancyGroupAcceptanceFamily
import BoseEinstein.VacancyConfinedGroups

/-!
# Separating the confined groups from the remaining labels
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private def activeOutsideLabelEquiv {g : ℕ} (n : Fin g → ℕ) (S : Finset (Fin g)) :
    ((Σ i : {i // i ∈ S}, Fin (n i)) ⊕ (Σ i : {i // i ∉ S}, Fin (n i))) ≃ Σ i, Fin (n i) where
  toFun := Sum.elim (fun p ↦ ⟨p.1.val, p.2⟩) (fun p ↦ ⟨p.1.val, p.2⟩)
  invFun p := if h : p.1 ∈ S then .inl ⟨⟨p.1, h⟩, p.2⟩ else .inr ⟨⟨p.1, h⟩, p.2⟩
  left_inv := by
    rintro (⟨⟨i, h⟩, j⟩ | ⟨⟨i, h⟩, j⟩) <;> simp [h]
  right_inv := by
    rintro ⟨i, j⟩
    by_cases h : i ∈ S <;> simp [h]

/-- The number of labels in all groups outside the confined set. -/
def outsideGroupLabelCount {g : ℕ} (n : Fin g → ℕ) (S : Finset (Fin g)) : ℕ :=
  Fintype.card (Σ i : {i // i ∉ S}, Fin (n i))

def outsideGroupLabelEquiv {g : ℕ} (n : Fin g → ℕ) (S : Finset (Fin g)) :
    Fin (outsideGroupLabelCount n S) ≃ Σ i : {i // i ∉ S}, Fin (n i) :=
  (Fintype.equivFin _).symm

private def confinedAndExteriorLabels (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) (S : Finset (Fin g)) :
    ((Σ i : {i // i ∈ S}, Fin (n i)) ⊕ Fin (outsideGroupLabelCount n S)) ≃ Fin b.particles :=
  ((Equiv.sumCongr (Equiv.refl _) (outsideGroupLabelEquiv n S)).trans (activeOutsideLabelEquiv n S)).trans e

/-- Join the paths of all unconfined groups into their exterior configuration. -/
def outsideGroupPath (L : SideLength) {g : ℕ} (n : Fin g → ℕ) (S : Finset (Fin g))
    (Y : ∀ i : {i // i ∉ S}, ConfigurationPath (n i) L) :
    ConfigurationPath (outsideGroupLabelCount n S) L := by
  let e := outsideGroupLabelEquiv n S
  exact ⟨fun t j ↦ Y (e j).1 t (e j).2,
    continuous_pi (fun j ↦ (continuous_apply (e j).2).comp (Y (e j).1).continuous)⟩

theorem continuous_outsideGroupPath (L : SideLength) {g : ℕ} (n : Fin g → ℕ) (S : Finset (Fin g)) :
    Continuous (outsideGroupPath L n S) := by
  let e := outsideGroupLabelEquiv n S
  refine ContinuousMap.continuous_of_continuous_uncurry (outsideGroupPath L n S) ?_
  change Continuous (fun p : (∀ i : {i // i ∉ S}, ConfigurationPath (n i) L) × Time ↦
    fun j : Fin (outsideGroupLabelCount n S) ↦ p.1 (e j).1 p.2 (e j).2)
  exact continuous_pi (fun j ↦ (continuous_apply (e j).2).comp
    (((continuous_apply (e j).1).comp continuous_fst).eval continuous_snd))

/-- Both branches of a group stay within its confinement ball. -/
def pairedGroupConfinement (b : Box) (R : ℝ) (z : Torus b.side) :
    Set (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
  let A := pathsPositionsIn b {x | torusDistance b.side x z < R}
  A ×ˢ A

theorem measurableSet_pairedGroupConfinement (b : Box) (R : ℝ) (z : Torus b.side) :
    MeasurableSet (pairedGroupConfinement b R z) := by
  have h := measurableSet_pathsPositionsIn b (isOpen_lt (continuous_torusDistance_right b.side z)
    (continuous_const (y := R)))
  exact h.prod h

set_option maxHeartbeats 1500000 in
/-- After the confinement indicators are fixed, admissibility of the
two full paths is exactly the exterior test and the separate confined
group tests. -/
theorem pairedPathAllowed_iff_confinedGroupAcceptance (b : Box) {g : ℕ} (n : Fin g → ℕ)
    (e : (Σ i, Fin (n i)) ≃ Fin b.particles) (S : Finset (Fin g))
    (a : ℝ) (R : Fin g → ℝ) (z : Fin g → Torus b.side)
    (hSep : ∀ i j, i ∈ S → j ∈ S → i ≠ j → R i + R j + a ≤ torusDistance b.side (z i) (z j))
    (ω : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :
    let X := pairedPinnedGroupSplit b n e ω
    let Y := (outsideGroupPath b.side n S (fun i ↦ (X i).1),
      outsideGroupPath b.side n S (fun i ↦ (X i).2))
    (∀ i ∈ S, X i ∈ pairedGroupConfinement (b.withParticles (n i)) (R i) (z i)) →
    ((ω.1 ∈ staysAllowed b.particles b.side a ∧ ω.2 ∈ staysAllowed b.particles b.side a) ↔
      (Y.1 ∈ staysAllowed (outsideGroupLabelCount n S) b.side a ∧
       Y.2 ∈ staysAllowed (outsideGroupLabelCount n S) b.side a) ∧
        ∀ i : {i // i ∈ S}, X i ∈ pairedConfinedGroupAcceptance
          (b.withParticles (n i)) a (R i) (z i) Y) := by
  intro X Y hConf
  let E := confinedAndExteriorLabels b n e S
  let ns (i : {i // i ∈ S}) := n i
  let Rs (i : {i // i ∈ S}) := R i
  let zs (i : {i // i ∈ S}) := z i
  have hSep' (i j : {i // i ∈ S}) (h : i ≠ j) :
      Rs i + Rs j + a ≤ torusDistance b.side (zs i) (zs j) :=
    hSep i j i.property j.property (fun hEq ↦ h (Subtype.ext hEq))
  have hL := staysAllowed_confined_groups_iff b ns E a Rs zs hSep' ω.1
  have hR := staysAllowed_confined_groups_iff b ns E a Rs zs hSep' ω.2
  have h₀ : (ω.1 ∈ staysAllowed b.particles b.side a ∧
      ∀ i : {i // i ∈ S}, (X i).1 ∈ pathsPositionsIn (b.withParticles (n i))
        {w | torusDistance b.side w (z i) < R i}) ↔
    Y.1 ∈ staysAllowed (outsideGroupLabelCount n S) b.side a ∧
      ∀ i : {i // i ∈ S}, (X i).1 ∈ confinedVacancyGroupAcceptance (b.withParticles (n i)) a (R i) (z i) Y.1 :=
    hL
  have h₁ : (ω.2 ∈ staysAllowed b.particles b.side a ∧
      ∀ i : {i // i ∈ S}, (X i).2 ∈ pathsPositionsIn (b.withParticles (n i))
        {w | torusDistance b.side w (z i) < R i}) ↔
    Y.2 ∈ staysAllowed (outsideGroupLabelCount n S) b.side a ∧
      ∀ i : {i // i ∈ S}, (X i).2 ∈ confinedVacancyGroupAcceptance (b.withParticles (n i)) a (R i) (z i) Y.2 :=
    hR
  constructor
  · rintro ⟨hω₀, hω₁⟩
    obtain ⟨hY₀, hX₀⟩ := h₀.mp ⟨hω₀, fun i ↦ (hConf i i.property).1⟩
    obtain ⟨hY₁, hX₁⟩ := h₁.mp ⟨hω₁, fun i ↦ (hConf i i.property).2⟩
    exact ⟨⟨hY₀, hY₁⟩, fun i ↦ ⟨hX₀ i, hX₁ i⟩⟩
  · rintro ⟨⟨hY₀, hY₁⟩, hX⟩
    exact ⟨(h₀.mpr ⟨hY₀, fun i ↦ (hX i).1⟩).1, (h₁.mpr ⟨hY₁, fun i ↦ (hX i).2⟩).1⟩

end
end BoseEinstein
