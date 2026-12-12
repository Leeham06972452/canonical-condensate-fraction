import BoseEinstein.VacancyConfinementClass
import BoseEinstein.VacancyEndpointGroups

/-!
# Label coordinates for endpoint vacancy groups
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section
namespace VacancyGroups

variable {b : Box}

/-- The original particle labels belonging to a single group. -/
def groupLabels (G : VacancyGroups b) (i : Fin G.groups) : Fin (G.labelCount i) ↪ Fin b.particles where
  toFun j := G.labels ⟨i, j⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj_iff.mp (G.labels.injective h)).2

/-- The original particle labels of the unconfined groups. -/
def exteriorLabels (G : VacancyGroups b) (S : Finset (Fin G.groups)) :
    Fin (outsideGroupLabelCount G.labelCount S) ↪ Fin b.particles where
  toFun j :=
    let p := outsideGroupLabelEquiv G.labelCount S j
    G.labels ⟨p.1.val, p.2⟩
  inj' := by
    intro j k h
    let E := outsideGroupLabelEquiv G.labelCount S
    apply E.injective
    have hJK : (⟨(E j).1.val, (E j).2⟩ : Σ i, Fin (G.labelCount i)) =
        ⟨(E k).1.val, (E k).2⟩ := G.labels.injective h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp hJK
    exact Sigma.mk.inj_iff.mpr ⟨Subtype.ext h₁, h₂⟩

theorem groupIndex_groupLabels (G : VacancyGroups b) (i : Fin G.groups) (j : Fin (G.labelCount i)) :
    (G.labels.symm (G.groupLabels i j)).1 = i :=
  congrArg Sigma.fst (G.labels.symm_apply_apply ⟨i, j⟩)

theorem groupIndex_exteriorLabels_not_mem (G : VacancyGroups b) (S : Finset (Fin G.groups))
    (j : Fin (outsideGroupLabelCount G.labelCount S)) :
    (G.labels.symm (G.exteriorLabels S j)).1 ∉ S := by
  let p := outsideGroupLabelEquiv G.labelCount S j
  change (G.labels.symm (G.labels ⟨p.1.val, p.2⟩)).1 ∉ S
  rw [G.labels.symm_apply_apply]
  exact p.1.property

theorem exists_exteriorLabel_of_groupIndex_not_mem (G : VacancyGroups b) (S : Finset (Fin G.groups))
    (j : Fin b.particles) (hj : (G.labels.symm j).1 ∉ S) :
    ∃ k, G.exteriorLabels S k = j := by
  let p := G.labels.symm j
  let E := outsideGroupLabelEquiv G.labelCount S
  refine ⟨E.symm ⟨⟨p.1, hj⟩, p.2⟩, ?_⟩
  change G.labels ⟨(E (E.symm ⟨⟨p.1, hj⟩, p.2⟩)).1.val,
    (E (E.symm ⟨⟨p.1, hj⟩, p.2⟩)).2⟩ = j
  rw [E.apply_symm_apply]
  exact G.labels.apply_symm_apply j

theorem split_apply (G : VacancyGroups b) (ω : PathPair b) (i : Fin G.groups) :
    G.split ω i = (restrictConfigurationPath b (G.groupLabels i) ω.1,
      restrictConfigurationPath b (G.groupLabels i) ω.2) := rfl

theorem flagSplit_snd_apply (G : VacancyGroups b) (S : Finset (Fin G.groups))
    (ω : PathPair b) (i : {i // i ∈ S}) :
    (G.flagSplit S ω).2 i = G.split ω i := rfl

theorem exteriorPaths_flagSplit (G : VacancyGroups b) (S : Finset (Fin G.groups))
    (ω : PathPair b) :
    G.exteriorPaths S (G.flagSplit S ω).1 =
      (restrictConfigurationPath b (G.exteriorLabels S) ω.1,
        restrictConfigurationPath b (G.exteriorLabels S) ω.2) := rfl

/-- Index the endpoint-assignment fibers by a finite initial interval,
including the exterior fiber. -/
def endpointIndex (I : Type*) [Fintype I] : Fin (Fintype.card (Option I)) ≃ Option I :=
  (Fintype.equivFin (Option I)).symm

def ofEndpointAssignment {I : Type*} [Fintype I] (z : I → Torus b.side) (R : ℝ)
    (g : Fin b.particles → Option I) : VacancyGroups b := by
  classical
  let E := endpointIndex I
  exact {
    groups := Fintype.card (Option I)
    labelCount := fun i ↦ vacancyGroupLabelCount g (E i)
    labels := (Equiv.sigmaCongrLeft E).trans (vacancyGroupLabelEquiv g)
    sites := Finset.univ.filter (fun i ↦ E i ≠ none)
    radius := fun _ ↦ R
    center := fun i ↦ (E i).elim 0 z }

theorem mem_sites_ofEndpointAssignment {I : Type*} [Fintype I] (z : I → Torus b.side) (R : ℝ)
    (g : Fin b.particles → Option I) (i : Fin (Fintype.card (Option I))) :
    i ∈ (ofEndpointAssignment z R g).sites ↔ endpointIndex I i ≠ none := by
  classical
  change i ∈ Finset.univ.filter (fun j ↦ endpointIndex I j ≠ none) ↔ endpointIndex I i ≠ none
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem groupIndex_ofEndpointAssignment {I : Type*} [Fintype I] (z : I → Torus b.side) (R : ℝ)
    (g : Fin b.particles → Option I) (j : Fin b.particles) :
    endpointIndex I ((ofEndpointAssignment z R g).labels.symm j).1 = g j := by
  let G := ofEndpointAssignment z R g
  let p := G.labels.symm j
  have hp : g (G.labels p) = endpointIndex I p.1 :=
    vacancyGroupLabelEquiv_assignment g (endpointIndex I p.1) p.2
  rw [G.labels.apply_symm_apply] at hp
  exact hp.symm

theorem center_ofEndpointAssignment {I : Type*} [Fintype I] (z : I → Torus b.side) (R : ℝ)
    (g : Fin b.particles → Option I) {i : Fin (Fintype.card (Option I))} {v : I}
    (h : endpointIndex I i = some v) :
    (ofEndpointAssignment z R g).center i = z v := by
  change (endpointIndex I i).elim 0 z = z v
  rw [h]
  rfl

theorem separated_ofEndpointAssignment {I : Type*} [Fintype I] (z : I → Torus b.side) {a R : ℝ}
    (g : Fin b.particles → Option I)
    (hSep : ∀ i j, i ≠ j → R + R + a ≤ torusDistance b.side (z i) (z j)) :
    (ofEndpointAssignment z R g).Separated a := by
  intro i j hi hj hij
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ((mem_sites_ofEndpointAssignment z R g i).mp hi)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((mem_sites_ofEndpointAssignment z R g j).mp hj)
  have hne : u ≠ v := by
    intro h
    apply hij
    apply (endpointIndex I).injective
    exact hu.trans ((congrArg some h).trans hv.symm)
  change R + R + a ≤ torusDistance b.side ((ofEndpointAssignment z R g).center i)
    ((ofEndpointAssignment z R g).center j)
  rw [center_ofEndpointAssignment z R g hu, center_ofEndpointAssignment z R g hv]
  exact hSep u v hne

theorem near_iff_groupIndex_ofEndpointAssignment {I : Type*} [Fintype I]
    (z : I → Torus b.side) (R r : ℝ) (g : Fin b.particles → Option I)
    {X : Configuration b} (hX : X ∈ vacancyEndpointAssignmentRegion b z r g) :
    ∀ i ∈ (ofEndpointAssignment z R g).sites, ∀ j : Fin b.particles,
      torusDistance b.side ((ofEndpointAssignment z R g).center i) (X j) ≤ 2 * r ↔
        ((ofEndpointAssignment z R g).labels.symm j).1 = i := by
  intro i hi j
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ((mem_sites_ofEndpointAssignment z R g i).mp hi)
  rw [center_ofEndpointAssignment z R g hu]
  refine (hX j u).trans ?_
  rw [← groupIndex_ofEndpointAssignment z R g j, ← hu]
  exact (endpointIndex I).injective.eq_iff

end VacancyGroups
end
end BoseEinstein
