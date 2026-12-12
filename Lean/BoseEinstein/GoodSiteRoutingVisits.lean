import BoseEinstein.GoodSiteRoutingPortals

/-!
# Counting a visit to a child

For a portal leg whose first segment is normal to the entry face, visiting
a fixed child after a detour is possible only if two independent transverse
indices fall into prescribed intervals of width five.
-/

namespace BoseEinstein.GoodSiteRouting

variable {b : ℕ}

abbrev Portal (b : ℕ) := Fin b × Fin b

private def bandIndex (center x : Fin b) (h : Nat.dist x.val center.val ≤ 2) : Fin 5 :=
  ⟨x.val - (center.val - 2), by rw [Nat.dist] at h; omega⟩

private theorem bandIndex_injective (center x y : Fin b)
    (hx : Nat.dist x.val center.val ≤ 2) (hy : Nat.dist y.val center.val ≤ 2)
    (h : bandIndex center x hx = bandIndex center y hy) : x = y := by
  apply Fin.ext
  have he := congrArg Fin.val h
  change x.val - (center.val - 2) = y.val - (center.val - 2) at he
  rw [Nat.dist] at hx hy
  omega

private theorem two_coordinate_card {X : Type*} [Fintype X] (q : X → Fin 5 → Fin b)
    (hq : Function.Injective q) {i j : Fin 5} (hij : i ≠ j) (u v : Fin b) :
    {x | Nat.dist (q x i).val u.val ≤ 2 ∧ Nat.dist (q x j).val v.val ≤ 2}.ncard ≤ 25 * b ^ 3 := by
  classical
  let D := {x | Nat.dist (q x i).val u.val ≤ 2 ∧ Nat.dist (q x j).val v.val ≤ 2}
  let free := (Finset.univ.erase i).erase j
  let encode (x : D) : Fin 5 × Fin 5 × (↑free → Fin b) :=
    (bandIndex u (q x.val i) x.property.1, bandIndex v (q x.val j) x.property.2,
      fun k ↦ q x.val k.val)
  have hencode : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    apply hq
    funext k
    by_cases hi : k = i
    · subst k
      exact bandIndex_injective u _ _ x.property.1 y.property.1 (congrArg Prod.fst hxy)
    by_cases hj : k = j
    · subst k
      exact bandIndex_injective v _ _ x.property.2 y.property.2 (congrArg (fun p ↦ p.2.1) hxy)
    · let a : free := ⟨k, by simp [free, hi, hj]⟩
      exact congrArg (fun p ↦ p.2.2 a) hxy
  have hfree : free.card = 3 := by
    dsimp [free]
    rw [Finset.card_erase_of_mem (by simp [hij.symm]), Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hinj := Fintype.card_le_of_injective encode hencode
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [Fintype.card_prod, Fintype.card_fun, D, hfree, ← Nat.mul_assoc] using hinj

private def sampleIndices (e : Equiv.Perm Axis) (x : Portal b × Child b) : Fin 5 → Fin b :=
  ![x.1.1, x.1.2, x.2 (e 0), x.2 (e 1), x.2 (e 2)]

private theorem sampleIndices_injective (e : Equiv.Perm Axis) :
    Function.Injective (sampleIndices (b := b) e) := by
  intro x y h
  apply Prod.ext
  · exact Prod.ext (congrFun h 0) (congrFun h 1)
  · funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    fin_cases j
    · exact congrFun h 2
    · exact congrFun h 3
    · exact congrFun h 4

/-- Out of the `b ^ 5` unrestricted portal/waypoint pairs, at most `75 * b ^ 3`
can produce a vertex with the fixed child's detour-adjusted trace. -/
theorem single_leg_visit_card (e : Equiv.Perm Axis) (side : Fin b) (c : Child b) :
    {x : Portal b × Child b | NearAxisTrace e (faceChild e side x.1) x.2 c}.ncard ≤ 75 * b ^ 3 := by
  let q := sampleIndices (b := b) e
  let S (i j : Fin 5) (u v : Fin b) :=
    {x | Nat.dist (q x i).val u.val ≤ 2 ∧ Nat.dist (q x j).val v.val ≤ 2}
  let S₁ := S 0 1 (c (e 1)) (c (e 2))
  let S₂ := S 2 1 (c (e 0)) (c (e 2))
  let S₃ := S 2 3 (c (e 0)) (c (e 1))
  have hsym (x y : ℕ) : Nat.dist x y = Nat.dist y x := by rw [Nat.dist, Nat.dist, add_comm]
  have hsub : {x : Portal b × Child b | NearAxisTrace e (faceChild e side x.1) x.2 c} ⊆
      S₁ ∪ (S₂ ∪ S₃) := by
    rintro ⟨u, w⟩ ⟨d, hd, hdist⟩
    have hdist' (i : Axis) := (hsym (d i).val (c i).val).le.trans (hdist i)
    rcases hd with h | h | h
    · left
      exact ⟨by simpa [h.1, q, sampleIndices] using hdist' (e 1),
        by simpa [h.2, q, sampleIndices] using hdist' (e 2)⟩
    · right; left
      exact ⟨by simpa [h.1, q, sampleIndices] using hdist' (e 0),
        by simpa [h.2, q, sampleIndices] using hdist' (e 2)⟩
    · right; right
      exact ⟨by simpa [h.1, q, sampleIndices] using hdist' (e 0),
        by simpa [h.2, q, sampleIndices] using hdist' (e 1)⟩
  have hq : Function.Injective q := sampleIndices_injective e
  have h₁ : S₁.ncard ≤ 25 * b ^ 3 := two_coordinate_card q hq (by decide) _ _
  have h₂ : S₂.ncard ≤ 25 * b ^ 3 := two_coordinate_card q hq (by decide) _ _
  have h₃ : S₃.ncard ≤ 25 * b ^ 3 := two_coordinate_card q hq (by decide) _ _
  calc
    _ ≤ (S₁ ∪ (S₂ ∪ S₃)).ncard := Set.ncard_le_ncard hsub
    _ ≤ S₁.ncard + (S₂.ncard + S₃.ncard) := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ _ := by omega

/-- The uniformly sampled safe inputs are two portal choices and one waypoint. -/
abbrev RoutingInputs (b : ℕ) := Portal b × (Portal b × Child b)

private theorem lift_leg_card (A : Set (Portal b × Child b)) (f : RoutingInputs b → Portal b × Child b)
    (g : RoutingInputs b → Portal b) (hf : Function.Injective (fun x ↦ (f x, g x))) :
    (f ⁻¹' A).ncard ≤ A.ncard * b ^ 2 := by
  have h := Set.ncard_le_ncard_of_injOn (fun x ↦ (f x, g x))
    (t := A ×ˢ (Set.univ : Set (Portal b))) (s := f ⁻¹' A)
    (fun _ hx ↦ ⟨hx, Set.mem_univ _⟩) hf.injOn
  simpa [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, pow_two] using h

/-- The uniform probability of any visit event with the specified support
control is at most `1200 / b ^ 2`, written as an inequality of counts. -/
theorem safe_visit_card (hb : 4 ≤ b) (S₁ S₂ : Set (Portal b)) (W : Set (Child b))
    (hS₁ : b ^ 2 - 8 ≤ S₁.ncard) (hS₂ : b ^ 2 - 8 ≤ S₂.ncard)
    (hW : b ^ 3 - 8 ≤ W.ncard) (e₁ e₂ : Equiv.Perm Axis) (s₁ s₂ : Fin b)
    (c : Child b) (E : Set (RoutingInputs b))
    (hE : ∀ x ∈ E, NearAxisTrace e₁ (faceChild e₁ s₁ x.1) x.2.2 c ∨
      NearAxisTrace e₂ (faceChild e₂ s₂ x.2.1) x.2.2 c) :
    E.ncard * b ^ 2 ≤ 1200 * (S₁ ×ˢ (S₂ ×ˢ W)).ncard := by
  let A₁ := {x : Portal b × Child b | NearAxisTrace e₁ (faceChild e₁ s₁ x.1) x.2 c}
  let A₂ := {x : Portal b × Child b | NearAxisTrace e₂ (faceChild e₂ s₂ x.1) x.2 c}
  let f₁ (x : RoutingInputs b) := (x.1, x.2.2)
  let f₂ (x : RoutingInputs b) := (x.2.1, x.2.2)
  have h₁ : (f₁ ⁻¹' A₁).ncard ≤ 75 * b ^ 3 * b ^ 2 :=
    (lift_leg_card A₁ f₁ (fun x ↦ x.2.1) (fun x y h ↦
      Prod.ext (congrArg (fun p ↦ p.1.1) h)
        (Prod.ext (congrArg Prod.snd h) (congrArg (fun p ↦ p.1.2) h)))).trans
      (Nat.mul_le_mul_right _ (single_leg_visit_card e₁ s₁ c))
  have h₂ : (f₂ ⁻¹' A₂).ncard ≤ 75 * b ^ 3 * b ^ 2 :=
    (lift_leg_card A₂ f₂ (fun x ↦ x.1) (fun x y h ↦
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))).trans
      (Nat.mul_le_mul_right _ (single_leg_visit_card e₂ s₂ c))
  have hsub : E ⊆ (f₁ ⁻¹' A₁) ∪ (f₂ ⁻¹' A₂) := hE
  have hcount : E.ncard ≤ 150 * b ^ 5 := by
    calc
      _ ≤ ((f₁ ⁻¹' A₁) ∪ (f₂ ⁻¹' A₂)).ncard := Set.ncard_le_ncard hsub
      _ ≤ (f₁ ⁻¹' A₁).ncard + (f₂ ⁻¹' A₂).ncard := Set.ncard_union_le _ _
      _ ≤ (75 * b ^ 3 * b ^ 2) + (75 * b ^ 3 * b ^ 2) := Nat.add_le_add h₁ h₂
      _ = _ := by ring
  have hb₂ : 16 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
  have hb₃ : 16 ≤ b ^ 3 := (by decide : 16 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hb 3)
  have hA : b ^ 2 ≤ 2 * S₁.ncard := by omega
  have hB : b ^ 2 ≤ 2 * S₂.ncard := by omega
  have hC : b ^ 3 ≤ 2 * W.ncard := by omega
  have htotal : b ^ 2 * (b ^ 2 * b ^ 3) ≤ 8 * (S₁ ×ˢ (S₂ ×ˢ W)).ncard := by
    rw [Set.ncard_prod, Set.ncard_prod]
    calc
      _ ≤ (2 * S₁.ncard) * ((2 * S₂.ncard) * (2 * W.ncard)) := Nat.mul_le_mul hA (Nat.mul_le_mul hB hC)
      _ = _ := by ring
  calc
    _ ≤ (150 * b ^ 5) * b ^ 2 := Nat.mul_le_mul_right _ hcount
    _ = 150 * (b ^ 2 * (b ^ 2 * b ^ 3)) := by ring
    _ ≤ 150 * (8 * (S₁ ×ˢ (S₂ ×ˢ W)).ncard) := Nat.mul_le_mul_left _ htotal
    _ = _ := by ring

/-- Choosing two safe portals and a safe waypoint uniformly gives a finite
family of simple safe paths with the uniform visit bound. -/
theorem exists_sampled_safe_route (O : Option (Obstacle b)) (hb : 4 ≤ b)
    (S₁ S₂ : Set (Portal b)) (e₁ e₂ : Equiv.Perm Axis) (s₁ s₂ : Fin b)
    (hS₁ : b ^ 2 - 8 ≤ S₁.ncard) (hS₂ : b ^ 2 - 8 ≤ S₂.ncard)
    (h₁ : ∀ x ∈ S₁, Safe O (faceChild e₁ s₁ x)) (h₂ : ∀ x ∈ S₂, Safe O (faceChild e₂ s₂ x)) :
    let W := {x : Child b | Safe O x}
    let T := S₁ ×ˢ (S₂ ×ˢ W)
    ∃ route : ∀ x : T, (grid b).Path (faceChild e₁ s₁ x.val.1) (faceChild e₂ s₂ x.val.2.1),
      let walk (x : T) : (grid b).Walk (faceChild e₁ s₁ x.val.1) (faceChild e₂ s₂ x.val.2.1) := route x
      (∀ x, (walk x).length ≤ 378 * b ∧ ∀ c ∈ (walk x).support, Safe O c) ∧
      ∀ c : Child b, {x : T | c ∈ (walk x).support}.ncard * b ^ 2 ≤ 1200 * T.ncard := by
  classical
  dsimp only
  let W := {x : Child b | Safe O x}
  let T := S₁ ×ˢ (S₂ ×ˢ W)
  have hh (x : T) := exists_safe_path O (show 3 ≤ b by omega)
    (h₁ _ x.property.1) (h₂ _ x.property.2.1) x.property.2.2 e₁ e₂
  choose route hlen hsupport using hh
  let walk (x : T) : (grid b).Walk (faceChild e₁ s₁ x.val.1) (faceChild e₂ s₂ x.val.2.1) := route x
  refine ⟨route, fun x ↦ ⟨hlen x, fun c hc ↦ (hsupport x c hc).1⟩, fun c ↦ ?_⟩
  let E := {x : RoutingInputs b | ∃ h : x ∈ T, c ∈ (walk ⟨x, h⟩).support}
  have hsub : {x : T | c ∈ (walk x).support}.ncard ≤ E.ncard :=
    Set.ncard_le_ncard_of_injOn Subtype.val (fun x hx ↦ ⟨x.property, hx⟩) Subtype.val_injective.injOn
  have hE : ∀ x ∈ E, NearAxisTrace e₁ (faceChild e₁ s₁ x.1) x.2.2 c ∨
      NearAxisTrace e₂ (faceChild e₂ s₂ x.2.1) x.2.2 c :=
    fun _ ⟨h, hc⟩ ↦ (hsupport ⟨_, h⟩ c hc).2
  exact (Nat.mul_le_mul_right _ hsub).trans
    (safe_visit_card hb S₁ S₂ W hS₁ hS₂ (safe_children_card O) e₁ e₂ s₁ s₂ c E hE)

/-- Convert a finite visit count to the weighted sum for uniform sampling. -/
theorem uniform_visit_le {T : Type*} [Fintype T] (hT : 0 < Fintype.card T) (hb : 0 < b)
    (visits : T → Prop) [DecidablePred visits] {K : ℕ}
    (hcount : {x | visits x}.ncard * b ^ 2 ≤ K * Fintype.card T) :
    (∑ x : T, if visits x then (Fintype.card T : ℝ)⁻¹ else 0) ≤ (K : ℝ) / (b : ℝ) ^ 2 := by
  have hcard : (Finset.univ.filter visits).card = {x | visits x}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, ← div_eq_mul_inv]
  have hT' : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.mpr hT
  have hb' : 0 < (b : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hb) _
  exact (div_le_div_iff₀ hT' hb').2 (by exact_mod_cast hcount)

end BoseEinstein.GoodSiteRouting
