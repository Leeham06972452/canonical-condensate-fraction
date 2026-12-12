import BoseEinstein.VacancyActiveGroups
import BoseEinstein.VacancyFiberFamilies

/-!
# Admissibility classes at fixed group confinement indicators
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The label partition includes the groups at candidate sites and may
also include an exterior group. Only site groups can be selected for confinement. -/
structure VacancyGroups (b : Box) where
  groups : ℕ
  labelCount : Fin groups → ℕ
  labels : (Σ i, Fin (labelCount i)) ≃ Fin b.particles
  sites : Finset (Fin groups)
  radius : Fin groups → ℝ
  center : Fin groups → Torus b.side

namespace VacancyGroups

variable {b : Box}

abbrev PathPair (b : Box) :=
  ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side

abbrev GroupPair (G : VacancyGroups b) (i : Fin G.groups) := PathPair (b.withParticles (G.labelCount i))

abbrev Exterior (G : VacancyGroups b) (S : Finset (Fin G.groups)) := ∀ i : {i // i ∉ S}, G.GroupPair i

def split (G : VacancyGroups b) := pairedPinnedGroupSplit b G.labelCount G.labels

def flagSplit (G : VacancyGroups b) (S : Finset (Fin G.groups)) :=
  G.split.trans (splitConfinedGroups G.GroupPair S)

def confinement (G : VacancyGroups b) (i : Fin G.groups) : Set (G.GroupPair i) :=
  pairedGroupConfinement (b.withParticles (G.labelCount i)) (G.radius i) (G.center i)

def flags (G : VacancyGroups b) (X : ∀ i, G.GroupPair i) : Finset (Fin G.groups) := by
  classical
  exact G.sites.filter (fun i ↦ X i ∈ G.confinement i)

theorem mem_flags (G : VacancyGroups b) (X : ∀ i, G.GroupPair i) (i : Fin G.groups) :
    i ∈ G.flags X ↔ i ∈ G.sites ∧ X i ∈ G.confinement i := by
  classical
  exact Finset.mem_filter

theorem flags_subset (G : VacancyGroups b) (X : ∀ i, G.GroupPair i) : G.flags X ⊆ G.sites :=
  fun i hi ↦ ((G.mem_flags X i).mp hi).1

theorem measurableSet_flags_eq (G : VacancyGroups b) (S : Finset (Fin G.groups)) :
    MeasurableSet {ω : PathPair b | G.flags (G.split ω) = S} := by
  classical
  let D (i : Fin G.groups) := {ω : PathPair b | i ∈ G.sites ∧ (G.split ω) i ∈ G.confinement i}
  have hD (i : Fin G.groups) : MeasurableSet (D i) := by
    have hEval : Measurable (fun ω : PathPair b ↦ (G.split ω) i) :=
      (measurable_pi_apply i).comp G.split.measurable
    by_cases hi : i ∈ G.sites
    · have hMeas : MeasurableSet (G.confinement i) :=
        measurableSet_pairedGroupConfinement (b.withParticles (G.labelCount i)) (G.radius i) (G.center i)
      have hEq : D i = (fun ω ↦ (G.split ω) i) ⁻¹' G.confinement i := by
        ext ω
        simp only [D, mem_ofPred_eq, mem_preimage, hi, true_and]
      rw [hEq]
      exact hMeas.preimage hEval
    · simp [D, hi]
  have hEq : {ω : PathPair b | G.flags (G.split ω) = S} =
      ⋂ i, if i ∈ S then D i else (D i)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, Finset.ext_iff, G.mem_flags, mem_iInter]
    refine forall_congr' (fun i ↦ ?_)
    by_cases hi : i ∈ S <;> simp [D, hi]
  rw [hEq]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ S
  · simpa only [ite_eq_left hi] using hD i
  · simpa only [ite_eq_right hi] using (hD i).compl

/-- The full exterior consists of the labels of all groups outside the
fixed confinement set. -/
def exteriorPaths (G : VacancyGroups b) (S : Finset (Fin G.groups)) (Y : G.Exterior S) :
    PathPair (b.withParticles (outsideGroupLabelCount G.labelCount S)) :=
  (outsideGroupPath b.side G.labelCount S (fun i ↦ (Y i).1),
    outsideGroupPath b.side G.labelCount S (fun i ↦ (Y i).2))

theorem measurable_exteriorPaths (G : VacancyGroups b) (S : Finset (Fin G.groups)) :
    Measurable (G.exteriorPaths S) := by
  have h := (continuous_outsideGroupPath b.side G.labelCount S).measurable
  exact (h.comp (Measurable.of_eval (fun i ↦ (measurable_pi_apply i).fst))).prodMk
    (h.comp (Measurable.of_eval (fun i ↦ (measurable_pi_apply i).snd)))

def admissible (b : Box) (a : ℝ) : Set (PathPair b) :=
  staysAllowed b.particles b.side a ×ˢ staysAllowed b.particles b.side a

theorem measurableSet_admissible (b : Box) (a : ℝ) : MeasurableSet (admissible b a) :=
  (staysAllowed_open b.particles b.side a).measurableSet.prod
    (staysAllowed_open b.particles b.side a).measurableSet

def exteriorAcceptance (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups)) :
    Set (G.Exterior S) :=
  {Y | G.exteriorPaths S Y ∈ admissible (b.withParticles (outsideGroupLabelCount G.labelCount S)) a ∧
    ∀ i : {i // i ∉ S}, i.val ∈ G.sites → Y i ∉ G.confinement i}

theorem measurableSet_exteriorAcceptance (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups)) :
    MeasurableSet (G.exteriorAcceptance a S) := by
  classical
  let D (i : {i // i ∉ S}) := {Y : G.Exterior S | Y i ∉ G.confinement i}
  have hD (i : {i // i ∉ S}) : MeasurableSet (D i) :=
    ((measurableSet_pairedGroupConfinement (b.withParticles (G.labelCount i))
      (G.radius i) (G.center i)).preimage (measurable_pi_apply i)).compl
  have hEq : G.exteriorAcceptance a S =
      G.exteriorPaths S ⁻¹' admissible (b.withParticles (outsideGroupLabelCount G.labelCount S)) a ∩
        ⋂ i : {i // i ∉ S}, if i.val ∈ G.sites then D i else univ := by
    ext Y
    simp only [exteriorAcceptance, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    refine and_congr_right (fun _ ↦ forall_congr' (fun i ↦ ?_))
    by_cases hi : i.val ∈ G.sites <;> simp [D, hi]
  rw [hEq]
  refine ((measurableSet_admissible _ _).preimage (G.measurable_exteriorPaths S)).inter
    (MeasurableSet.iInter (fun i ↦ ?_))
  by_cases hi : i.val ∈ G.sites
  · simpa only [ite_eq_left hi] using hD i
  · simp [hi]

def acceptance (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups))
    (Y : G.Exterior S) (i : {i // i ∈ S}) : Set (G.GroupPair i) :=
  pairedConfinedGroupAcceptance (b.withParticles (G.labelCount i)) a (G.radius i) (G.center i)
    (G.exteriorPaths S Y)

def vacancy (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups))
    (Y : G.Exterior S) (i : {i // i ∈ S}) : Set (G.GroupPair i) :=
  pairedConfinedGroupVacancy (b.withParticles (G.labelCount i)) a (G.center i) (G.exteriorPaths S Y)

set_option maxHeartbeats 1100000 in
theorem measurableSet_acceptance_joint (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups))
    (i : {i // i ∈ S}) : MeasurableSet {p : G.Exterior S × G.GroupPair i | p.2 ∈ G.acceptance a S p.1 i} := by
  let n := outsideGroupLabelCount G.labelCount S
  let B := b.withParticles (G.labelCount i)
  let W := PathPair (b.withParticles n)
  let X := G.Exterior S × G.GroupPair i
  let F (p : X) : W × G.GroupPair i := (G.exteriorPaths S p.1, p.2)
  let P := {p : W × G.GroupPair i | p.2 ∈ pairedConfinedGroupAcceptance B a (G.radius i) (G.center i) p.1}
  have hF : Measurable F := ((G.measurable_exteriorPaths S).comp measurable_fst).prodMk measurable_snd
  have hP : MeasurableSet P := measurableSet_pairedConfinedGroupAcceptance_joint B n a (G.radius i) (G.center i)
  change MeasurableSet (F ⁻¹' P)
  exact hP.preimage hF

set_option maxHeartbeats 1100000 in
theorem measurableSet_vacancy_joint (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups))
    (i : {i // i ∈ S}) : MeasurableSet {p : G.Exterior S × G.GroupPair i | p.2 ∈ G.vacancy a S p.1 i} := by
  let n := outsideGroupLabelCount G.labelCount S
  let B := b.withParticles (G.labelCount i)
  let W := PathPair (b.withParticles n)
  let X := G.Exterior S × G.GroupPair i
  let F (p : X) : W × G.GroupPair i := (G.exteriorPaths S p.1, p.2)
  let P := {p : W × G.GroupPair i | p.2 ∈ pairedConfinedGroupVacancy B a (G.center i) p.1}
  have hF : Measurable F := ((G.measurable_exteriorPaths S).comp measurable_fst).prodMk measurable_snd
  have hP : MeasurableSet P := measurableSet_pairedConfinedGroupVacancy_joint B n a (G.center i)
  change MeasurableSet (F ⁻¹' P)
  exact hP.preimage hF

theorem acceptance_subset_confinement (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups))
    (Y : G.Exterior S) (i : {i // i ∈ S}) : G.acceptance a S Y i ⊆ G.confinement i :=
  fun _ hx ↦ ⟨hx.1.2.1, hx.2.2.1⟩

def admissibleClass (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups)) : Set (PathPair b) :=
  admissible b a ∩ {ω | G.flags (G.split ω) = S}

theorem measurableSet_admissibleClass (G : VacancyGroups b) (a : ℝ) (S : Finset (Fin G.groups)) :
    MeasurableSet (G.admissibleClass a S) :=
  (measurableSet_admissible b a).inter (G.measurableSet_flags_eq S)

def Separated (G : VacancyGroups b) (a : ℝ) : Prop :=
  ∀ i j, i ∈ G.sites → j ∈ G.sites → i ≠ j →
    G.radius i + G.radius j + a ≤ torusDistance b.side (G.center i) (G.center j)

set_option maxHeartbeats 1350000 in
/-- A confinement class becomes a product acceptance test over its
variable exterior and its separately confined groups. -/
theorem admissibleClass_eq_flagSplit_preimage (G : VacancyGroups b) {a : ℝ} (hSep : G.Separated a)
    (S : Finset (Fin G.groups)) (hS : S ⊆ G.sites) :
    G.admissibleClass a S = G.flagSplit S ⁻¹'
      {p | p.1 ∈ G.exteriorAcceptance a S ∧ p.2 ∈ univ.pi (G.acceptance a S p.1)} := by
  ext ω
  let X := G.split ω
  let Y : G.Exterior S := fun i ↦ X i
  have hAllowed := pairedPathAllowed_iff_confinedGroupAcceptance b G.labelCount G.labels S
    a G.radius G.center (fun i j hi hj hij ↦ hSep i j (hS hi) (hS hj) hij) ω
  change (∀ i ∈ S, X i ∈ G.confinement i) →
    (ω ∈ admissible b a ↔
      G.exteriorPaths S Y ∈ admissible (b.withParticles (outsideGroupLabelCount G.labelCount S)) a ∧
        ∀ i : {i // i ∈ S}, X i ∈ G.acceptance a S Y i) at hAllowed
  change (ω ∈ admissible b a ∧ G.flags X = S) ↔
    Y ∈ G.exteriorAcceptance a S ∧ (fun i : {i // i ∈ S} ↦ X i) ∈ univ.pi (G.acceptance a S Y)
  constructor
  · rintro ⟨hω, hFlags⟩
    have hConf (i : Fin G.groups) (hi : i ∈ S) : X i ∈ G.confinement i :=
      ((G.mem_flags X i).mp (hFlags.symm ▸ hi)).2
    obtain ⟨hY, hX⟩ := (hAllowed hConf).mp hω
    refine ⟨⟨hY, fun i hi hx ↦ i.property ?_⟩, mem_univ_pi.mpr hX⟩
    exact hFlags ▸ (G.mem_flags X i).mpr ⟨hi, hx⟩
  · rintro ⟨⟨hY, hOut⟩, hIn⟩
    have hX := mem_univ_pi.mp hIn
    have hConf (i : Fin G.groups) (hi : i ∈ S) : X i ∈ G.confinement i :=
      G.acceptance_subset_confinement a S Y ⟨i, hi⟩ (hX ⟨i, hi⟩)
    refine ⟨(hAllowed hConf).mpr ⟨hY, hX⟩, ?_⟩
    ext i
    rw [G.mem_flags]
    refine ⟨?_, fun hi ↦ ⟨hS hi, hConf i hi⟩⟩
    rintro ⟨hi, hx⟩
    by_contra hn
    exact hOut ⟨i, hn⟩ hi hx

end VacancyGroups
end
end BoseEinstein
