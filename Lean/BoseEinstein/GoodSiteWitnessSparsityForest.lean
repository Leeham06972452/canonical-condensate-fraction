import BoseEinstein.GoodSiteWitnessSparsity
import BoseEinstein.OpenArmConditionalBalance

/-!
# Balanced forests of bad-site witnesses

A prescribed block in each selected coarse cube gives a forest of the
same number of leaves in each coarse cube. Fine coordinates use the same
aligned hierarchy as the single-witness count.
-/

namespace BoseEinstein.GoodSiteWitness

open BadBlock GoodSiteRouting
open scoped Classical

variable {I : Type*} {b n J j : ℕ}

/-- One prescribed level-`j` block in each selected level-`J` cube. -/
structure Placement (I : Type*) (b n J j : ℕ) where
  coarse : I ↪ Child n
  block : I → Child (b ^ (J - j))

def Placement.base (P : Placement I b n J j) (a : I) : Position := fun i ↦
  ((P.coarse a) i).val * b ^ (J - j) + ((P.block a) i).val

def Placement.site (P : Placement I b n J j) (a : I) (p : Address (Child b) j) : Position :=
  place (P.base a) p

abbrev Branch (I : Type*) (j : ℕ) := I × Address Bool j

def Placement.leaf (P : Placement I b n J j) (w : I → Witness (Child b) j)
    (p : Branch I j) : Position :=
  P.site p.1 ((w p.1).address p.2)

theorem Placement.site_coarse (P : Placement I b n J j) (hj : j ≤ J) (a : I)
    (p : Address (Child b) j) :
    blockAt (b ^ J) (P.site a p) = fun i ↦ ((P.coarse a) i).val := by
  funext i
  have hpow : b ^ J = b ^ j * b ^ (J - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  change place (P.base a) p i / b ^ J = _
  rw [hpow, ← Nat.div_div_eq_div_mul, place_div]
  apply Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_left ((P.block a) i).isLt _

theorem Placement.site_lt (P : Placement I b n J j) (hb : 0 < b) (hj : j ≤ J) (a : I)
    (p : Address (Child b) j) (i : Axis) : P.site a p i < n * b ^ J := by
  apply Nat.lt_mul_of_div_lt
  · rw [show P.site a p i / b ^ J = ((P.coarse a) i).val from congrFun (P.site_coarse hj a p) i]
    exact ((P.coarse a) i).isLt
  · positivity

theorem Placement.leaf_injective (P : Placement I b n J j) (hj : j ≤ J)
    (w : I → Witness (Child b) j) (hw : ∀ a, (w a).Valid Separated) :
    Function.Injective (P.leaf w) := by
  rintro ⟨a, p⟩ ⟨c, q⟩ h
  have hac : a = c := by
    apply P.coarse.injective
    funext i
    apply Fin.ext
    have he := congrArg (fun z ↦ blockAt (b ^ J) z) h
    exact congrFun ((P.site_coarse hj a _).symm.trans (he.trans (P.site_coarse hj c _))) i
  subst c
  exact Prod.ext rfl ((w a).address_injective separated_ne (hw a) (place_injective _ h))

/-- The forest has at most `2 ^ m` leaves per aligned level-`m` block,
for every level up to the coarse scale. -/
theorem Placement.card_branches_blockAt_le [Fintype I] (P : Placement I b n J j)
    (w : I → Witness (Child b) j) (hw : ∀ a, (w a).Valid Separated)
    (hj : j ≤ J) {m : ℕ} (hm : m ≤ J) (q : Position) :
    {p | blockAt (b ^ m) (P.leaf w p) = q}.ncard ≤ 2 ^ m := by
  let S := {p | blockAt (b ^ m) (P.leaf w p) = q}
  change S.ncard ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hS
    have hFirst (p : Branch I j) (hp : p ∈ S) : p.1 = p₀.1 := by
      have hpow : b ^ J = b ^ m * b ^ (J - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
      apply P.coarse.injective
      funext i
      apply Fin.ext
      have he₁ := congrFun (P.site_coarse hj p.1 ((w p.1).address p.2)) i
      have he₂ := congrFun (P.site_coarse hj p₀.1 ((w p₀.1).address p₀.2)) i
      change blockAt (b ^ J) (P.leaf w p) i = _ at he₁
      change blockAt (b ^ J) (P.leaf w p₀) i = _ at he₂
      rw [← he₁, ← he₂]
      simp only [blockAt, hpow, ← Nat.div_div_eq_div_mul]
      exact congrArg (fun z : Position ↦ z i / b ^ (J - m)) (hp.trans hp₀.symm)
    refine (Set.ncard_le_ncard_of_injOn Prod.snd ?_ ?_).trans
      (GoodSiteWitness.card_branches_blockAt_le (w p₀.1) (hw p₀.1) (P.base p₀.1) q m)
    · intro p hp
      change blockAt (b ^ m) (P.site p₀.1 ((w p₀.1).address p.2)) = q
      rw [← hFirst p hp]
      exact hp
    · intro p hp p' hp' h
      exact Prod.ext ((hFirst p hp).trans (hFirst p' hp').symm) h
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

noncomputable def Placement.sites [Fintype I] (P : Placement I b n J j)
    (w : I → Witness (Child b) j) : Finset Position := Finset.univ.image (P.leaf w)

theorem Placement.card_sites [Fintype I] (P : Placement I b n J j) (hj : j ≤ J)
    (w : I → Witness (Child b) j) (hw : ∀ a, (w a).Valid Separated) :
    (P.sites w).card = Fintype.card I * 2 ^ j := by
  rw [Placement.sites, Finset.card_image_of_injective _ (P.leaf_injective hj w hw)]
  simp

theorem Placement.card_sites_blockAt_le [Fintype I] (P : Placement I b n J j)
    (w : I → Witness (Child b) j) (hw : ∀ a, (w a).Valid Separated)
    (hj : j ≤ J) {m : ℕ} (hm : m ≤ J) (q : Position) :
    ((P.sites w).filter (fun z ↦ blockAt (b ^ m) z = q)).card ≤ 2 ^ m := by
  rw [Placement.sites, Finset.filter_image, Finset.card_image_of_injective _ (P.leaf_injective hj w hw)]
  simpa only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_univ,
    true_and] using P.card_branches_blockAt_le w hw hj hm q

theorem Placement.sites_balanced [Fintype I] (P : Placement I b n J j) (hj : j ≤ J)
    (w : I → Witness (Child b) j) (hw : ∀ a, (w a).Valid Separated) :
    OpenArmBalanced (P.sites w) (blockAt (b ^ J)) := by
  refine ⟨2 ^ j, ?_⟩
  intro q hq
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨⟨a, p⟩, _, rfl⟩ := Finset.mem_image.mp hz
  let f (p : Address Bool j) := P.leaf w (a, p)
  have hf : Function.Injective f := fun p p' h ↦ congrArg Prod.snd (P.leaf_injective hj w hw h)
  have hset :
      ((P.sites w).filter (fun z ↦ blockAt (b ^ J) z = blockAt (b ^ J) (P.leaf w (a, p)))) =
        Finset.univ.image f := by
    ext z
    rw [Finset.mem_filter, Placement.sites, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨a', p'⟩, _, rfl⟩, h⟩
      have haa : a' = a := by
        apply P.coarse.injective
        funext i
        apply Fin.ext
        exact congrFun ((P.site_coarse hj a' _).symm.trans (h.trans (P.site_coarse hj a _))) i
      subst a'
      exact ⟨p', Finset.mem_univ _, rfl⟩
    · rintro ⟨p', _, rfl⟩
      exact ⟨⟨(a, p'), Finset.mem_univ _, rfl⟩,
        (P.site_coarse hj a _).trans (P.site_coarse hj a _).symm⟩
  rw [hset, Finset.card_image_of_injective _ hf]
  simp

end BoseEinstein.GoodSiteWitness
