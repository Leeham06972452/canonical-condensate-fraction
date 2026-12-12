import BoseEinstein.BridgePartition
import BoseEinstein.RootConfiguration

/-!
# Splitting the coordinates at an open cycle

After opening the root, the remaining positions split into the intact
bath and the other vertices of the cycle. Restoring either root position
is insertion at index zero in the cycle block.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

private def skipCycleRoot (m n : ℕ) : Fin m ⊕ Fin n ↪ Fin m ⊕ Fin (n + 1) :=
  (Function.Embedding.refl (Fin m)).sumMap ⟨Fin.succ, Fin.succ_injective _⟩

private def keepOpenLabels {N m n : ℕ} (root : Fin N) (e : Fin m ⊕ Fin (n + 1) ≃ Fin N)
    (hr : e (.inr 0) = root) (j : Fin m ⊕ Fin n) : {i : Fin N // i ≠ root} :=
  ⟨e (skipCycleRoot m n j), by
    intro h
    have he := e.injective (h.trans hr.symm)
    cases j with
    | inl i =>
      cases he
    | inr i =>
      exact i.succ_ne_zero (Sum.inr.inj he)⟩

/-- The labels left after removing the root, with bath labels first. -/
def openLabelEquiv {N m n : ℕ} (root : Fin N) (e : Fin m ⊕ Fin (n + 1) ≃ Fin N)
    (hr : e (.inr 0) = root) : Fin m ⊕ Fin n ≃ {i : Fin N // i ≠ root} :=
  Equiv.ofBijective (keepOpenLabels root e hr) ⟨by
    intro i j h
    exact (skipCycleRoot m n).injective (e.injective (congrArg Subtype.val h)), by
    intro x
    have hx := e.apply_symm_apply x.val
    cases he : e.symm x.val with
    | inl i => exact ⟨.inl i, Subtype.ext ((congrArg e he).symm.trans hx)⟩
    | inr i =>
      have hi : i ≠ 0 := by
        intro hz
        exact x.property ((he ▸ hx).symm.trans (hz ▸ hr))
      obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hi
      exact ⟨.inr j, Subtype.ext ((congrArg e (he.trans (congrArg Sum.inr hj))).symm.trans hx)⟩⟩

@[simp] theorem openLabelEquiv_inl_val {N m n : ℕ} (root : Fin N)
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin N) (hr : e (.inr 0) = root) (i : Fin m) :
    (openLabelEquiv root e hr (.inl i)).val = e (.inl i) :=
  rfl

@[simp] theorem openLabelEquiv_inr_val {N m n : ℕ} (root : Fin N)
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin N) (hr : e (.inr 0) = root) (i : Fin n) :
    (openLabelEquiv root e hr (.inr i)).val = e (.inr i.succ) :=
  rfl

/-- Split a full configuration into the bath and cycle coordinates. -/
def splitCycleConfiguration (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles) :
    Configuration b ≃ᵐ Configuration (b.withParticles m) × Configuration (b.withParticles k) :=
  splitPi e

theorem measurePreserving_splitCycleConfiguration (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) :
    MeasurePreserving (splitCycleConfiguration b e) volume
      ((volume : Measure (Configuration (b.withParticles m))).prod
        (volume : Measure (Configuration (b.withParticles k)))) :=
  measurePreserving_splitPi volume e

theorem splitCycleConfiguration_fst (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (X : Configuration b) :
    (splitCycleConfiguration b e X).1 = restrictConfiguration b (fun i ↦ e (.inl i)) X :=
  funext (fun i ↦ splitPi_fst_apply e X i)

theorem splitCycleConfiguration_snd (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (X : Configuration b) :
    (splitCycleConfiguration b e X).2 = restrictConfiguration b (fun j ↦ e (.inr j)) X :=
  funext (fun j ↦ splitPi_snd_apply e X j)

/-- Split the coordinates other than the root into the bath and the remaining cycle labels. -/
def splitOpenCycleConfiguration (b : Box) (root : Fin b.particles) {m n : ℕ}
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles) (hr : e (.inr 0) = root) :
    BathConfiguration b root ≃ᵐ Configuration (b.withParticles m) × Configuration (b.withParticles n) :=
  splitPi (openLabelEquiv root e hr)

theorem measurePreserving_splitOpenCycleConfiguration (b : Box) (root : Fin b.particles) {m n : ℕ}
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles) (hr : e (.inr 0) = root) :
    MeasurePreserving (splitOpenCycleConfiguration b root e hr) volume
      ((volume : Measure (Configuration (b.withParticles m))).prod
        (volume : Measure (Configuration (b.withParticles n)))) :=
  measurePreserving_splitPi volume (openLabelEquiv root e hr)

theorem restrictConfiguration_mergeRoot_inl (b : Box) (root : Fin b.particles) {m n : ℕ}
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles) (hr : e (.inr 0) = root)
    (Y : BathConfiguration b root) (x : Torus b.side) :
    restrictConfiguration b (fun i ↦ e (.inl i)) ((splitRootConfiguration b root).symm (x, Y)) =
      (splitOpenCycleConfiguration b root e hr Y).1 := by
  funext i
  change (splitRootConfiguration b root).symm (x, Y) (e (.inl i)) =
    (splitPi (openLabelEquiv root e hr) Y).1 i
  rw [splitPi_fst_apply]
  exact mergeRootConfiguration_bath b root x Y (openLabelEquiv root e hr (.inl i))

theorem restrictConfiguration_mergeRoot_inr (b : Box) (root : Fin b.particles) {m n : ℕ}
    (e : Fin m ⊕ Fin (n + 1) ≃ Fin b.particles) (hr : e (.inr 0) = root)
    (Y : BathConfiguration b root) (x : Torus b.side) :
    restrictConfiguration b (fun j ↦ e (.inr j)) ((splitRootConfiguration b root).symm (x, Y)) =
      Fin.cons (α := fun _ : Fin (n + 1) ↦ Torus b.side) x
        (splitOpenCycleConfiguration b root e hr Y).2 := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · change (splitRootConfiguration b root).symm (x, Y) (e (.inr 0)) = _
    rw [hr, mergeRootConfiguration_root, Fin.cons_zero]
  · simp only [Fin.cons_succ]
    change (splitRootConfiguration b root).symm (x, Y) (e (.inr i.succ)) =
      (splitPi (openLabelEquiv root e hr) Y).2 i
    rw [splitPi_snd_apply]
    exact mergeRootConfiguration_bath b root x Y (openLabelEquiv root e hr (.inr i))

theorem restrictConfiguration_relabel (b : Box) {k : ℕ} (a : Fin k → Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin k))
    (h : ∀ i, σ (a i) = a (τ i)) (X : Configuration b) :
    restrictConfiguration b a (relabelConfiguration b σ X) =
      relabelConfiguration (b.withParticles k) τ (restrictConfiguration b a X) := by
  funext i
  simp only [restrictConfiguration, Function.comp_apply, relabelConfiguration_apply, h]

end
end BoseEinstein
