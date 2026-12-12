import BoseEinstein.OpenArmCanonicalSubperiodPairDeficits

/-! # Simplicity of the surviving subperiod pair graph -/

namespace BoseEinstein.CanonicalSubperiodPair

open OpenArmFreezeContext OAI.HardSphere

noncomputable section

variable {b : Box} (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

private theorem edge_eq_of_labels (e f : Edge τ σ F) (hD : e.1 = f.1)
    (hL : e.2.val.1 = f.2.val.1) (hR : e.2.val.2.1.val = f.2.val.2.1.val) : e = f := by
  rcases e with ⟨d, ⟨⟨i, ⟨⟨j, hij⟩, ⟨⟨⟩, ⟨⟩⟩⟩⟩, he⟩⟩
  rcases f with ⟨d', ⟨⟨i', ⟨⟨j', hij'⟩, ⟨⟨⟩, ⟨⟩⟩⟩⟩, hf⟩⟩
  dsimp at hD hL hR
  subst d' i' j'
  rfl

private theorem originalLabel_eq {d d' : Fin 2} {i j : Fin b.particles} (hd : d = d')
    (h : subperiodCanonicalAssignment τ σ d i = subperiodCanonicalAssignment τ σ d' j) : i = j := by
  subst d'
  exact (subperiodCanonicalAssignment τ σ d).injective h

/-- Each unordered pair of surviving arms has at most one original
same-half comparison. -/
theorem ends_injective : Function.Injective (ends τ σ F) := by
  intro e f h
  have hL : left τ σ F e = left τ σ F f ∨ left τ σ F e = right τ σ F f := by
    have hMem : left τ σ F e ∈ ends τ σ F e := by simp [ends]
    rw [h] at hMem
    simpa [ends] using hMem
  have hR : right τ σ F e = left τ σ F f ∨ right τ σ F e = right τ σ F f := by
    have hMem : right τ σ F e ∈ ends τ σ F e := by simp [ends]
    rw [h] at hMem
    simpa [ends] using hMem
  rcases hL with hLL | hLR <;> rcases hR with hRL | hRR
  · exact False.elim (left_ne_right τ σ F e (hLL.trans hRL.symm))
  · have hd : e.1 = f.1 := congrArg (fun j : RemainingArm F ↦ j.val.2) hLL
    exact edge_eq_of_labels τ σ F e f hd
      (originalLabel_eq τ σ hd (congrArg (fun j : RemainingArm F ↦ j.val.1) hLL))
      (originalLabel_eq τ σ hd (congrArg (fun j : RemainingArm F ↦ j.val.1) hRR))
  · have hd : e.1 = f.1 := congrArg (fun j : RemainingArm F ↦ j.val.2) hLR
    have h₁ : e.2.val.1 = f.2.val.2.1.val :=
      originalLabel_eq τ σ hd (congrArg (fun j : RemainingArm F ↦ j.val.1) hLR)
    have h₂ : e.2.val.2.1.val = f.2.val.1 :=
      originalLabel_eq τ σ hd (congrArg (fun j : RemainingArm F ↦ j.val.1) hRL)
    exact False.elim ((not_lt_of_gt f.2.val.2.1.property) (h₁ ▸ h₂ ▸ e.2.val.2.1.property))
  · exact False.elim (left_ne_right τ σ F e (hLR.trans hRR.symm))

end
end BoseEinstein.CanonicalSubperiodPair
