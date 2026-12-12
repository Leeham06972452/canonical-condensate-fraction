import BoseEinstein.GoodSiteWitnessSparsityProbability

namespace BoseEinstein.GoodSiteWitness

open GoodSiteRouting
open scoped Classical

/-- A single fine site is an admissible balanced periodic witness. -/
theorem balancedPeriodicSites_singleton {n L : ℕ} (hL : 0 < L)
    {R ζ : ℝ} (hζ : 0 ≤ ζ) {x : Position} (hx : ∀ i, x i < n * L) :
    BalancedPeriodicSites n L R ζ {x} := by
  let c : Child n := fun i ↦ ⟨x i / L, (Nat.div_lt_iff_lt_mul hL).2 (hx i)⟩
  refine ⟨Finset.singleton_nonempty x, ?_, ?_, ⟨{c}, ?_, ?_⟩, ?_⟩
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact hx
  · refine ⟨1, fun i hi ↦ ?_⟩
    rw [Finset.image_singleton, Finset.mem_singleton] at hi
    subst i
    have hFilter : ({x} : Finset Position).filter (fun y ↦ blockAt L y = blockAt L x) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨And.left, fun hy ↦ ⟨hy, congrArg (blockAt L) hy⟩⟩
    rw [hFilter, Finset.card_singleton]
  · intro i hi j hj hDifferent
    exact (hDifferent ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact ⟨c, Finset.mem_singleton_self c, rfl⟩
  · intro center r hr _
    have hCard : (({x} : Finset Position).filter (PeriodicBox (n * L) center r)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
    calc
      _ ≤ (1 : ℝ) := by exact_mod_cast hCard
      _ ≤ 54 * r ^ ζ := by
        have hPower : 1 ≤ r ^ ζ := Real.one_le_rpow hr hζ
        linarith only [hPower]

end BoseEinstein.GoodSiteWitness
