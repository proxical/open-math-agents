import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R1

/-!
# Eight fixed centers in a dense linear four-uniform hypergraph

The extraction follows @bennybuoy's outline in PR #69788. The four-color
averaging argument adapts @Dolcruz's first-moment proof in PR #47523.

After pruning, each vertex of a surviving block still has many neighbors on
blocks avoiding the forbidden set. Color the vertices and keep the rainbow
blocks. For each of the eight center positions, average its available neighbors
over the current family. Exclude the previous centers and the unique block
joining a vertex to its first center so that its two spokes are distinct.
-/

namespace PencilCenters
open Finset
open scoped Classical

/-- A pair of distinct vertices has at most one common edge. -/
theorem unique_edge {α β : Type*} [DecidableEq α] {E : Finset β} {v : β → Finset α}
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1)
    {p u : α} (ne : u ≠ p) {e f : β} (he : e ∈ E) (hf : f ∈ E)
    (pe : p ∈ v e) (ue : u ∈ v e) (pf : p ∈ v f) (uf : u ∈ v f) : e = f := by
  by_contra diff
  have sub : ({u,p} : Finset α) ⊆ v e ∩ v f :=
    insert_subset (mem_inter.mpr ⟨ue,uf⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨pe,pf⟩))
  have bound := (card_le_card sub).trans (linear e he f hf diff)
  rw [card_pair ne] at bound
  omega

/-- Deleting a forbidden set costs at most its cardinality among distinct representatives
of edges incident to `p`. -/
theorem rich_neighbors {α β : Type*} [DecidableEq α] (P B : Finset α) (E : Finset β) (v : β → Finset α)
    (four : ∀ e ∈ E, (v e).card = 4) (inside : ∀ e ∈ E, v e ⊆ P)
    (safe : ∀ e ∈ E, Disjoint (v e) B)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1)
    (p : α) (Z : Finset α) :
    ∃ R : Finset α, R ⊆ P \ B ∧ Disjoint R Z ∧
      (∀ u ∈ R, u ≠ p ∧ ∃ e ∈ E, p ∈ v e ∧ u ∈ v e) ∧
      (E.filter (fun e => p ∈ v e)).card ≤ R.card + Z.card := by
  classical
  let A := E.filter (fun e => p ∈ v e)
  have select (e : β) (he : e ∈ A) : ∃ u, u ∈ v e ∧ u ≠ p := by
    obtain ⟨eE,pe⟩ := mem_filter.mp he
    have pos : 0 < ((v e).erase p).card := by rw [card_erase_of_mem pe,four e eE]; decide
    obtain ⟨u,hu⟩ := card_pos.mp pos
    exact ⟨u,(mem_erase.mp hu).2,(mem_erase.mp hu).1⟩
  let choose (e : β) := if h : e ∈ A then (select e h).choose else p
  have spec (e : β) (he : e ∈ A) : choose e ∈ v e ∧ choose e ≠ p := by
    simpa only [choose, dif_pos he] using (select e he).choose_spec
  have inj : Set.InjOn choose (A : Set β) := by
    intro e he f hf h
    have ep := mem_filter.mp he
    have fp := mem_filter.mp hf
    exact unique_edge linear (spec e he).2 ep.1 fp.1 ep.2 (spec e he).1 fp.2 (h ▸ (spec f hf).1)
  let U := A.image choose
  refine ⟨U \ Z, ?_, (disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)), ?_, ?_⟩
  · intro u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    have eE := (mem_filter.mp he).1
    exact mem_sdiff.mpr ⟨inside e eE (spec e he).1, disjoint_left.mp (safe e eE) (spec e he).1⟩
  · intro u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    exact ⟨(spec e he).2,e,(mem_filter.mp he).1,(mem_filter.mp he).2,(spec e he).1⟩
  · have bound : U.card ≤ (U \ Z).card + Z.card := card_le_card_sdiff_add_card
    simpa only [U,card_image_of_injOn inj] using bound

/-- Available new neighbors that avoid a previously chosen pole on the same line. -/
noncomputable def candidates {α β : Type*} [DecidableEq α] (P B : Finset α) (W : Finset β) (v : β → Finset α)
    (p : α) (i : ℕ) (xs : List α) : Finset α :=
  (P \ B).filter fun u => u ∉ xs ∧ u ≠ p ∧ ∃ m ∈ W, p ∈ v m ∧ u ∈ v m ∧
    ∀ z, xs[i-1]? = some z → z ≠ p → z ∉ v m

/-- Besides previously chosen points, at most one four-point line must be excluded. -/
theorem candidate_bound {α β : Type*} [DecidableEq α] (P B : Finset α) (W : Finset β) (v : β → Finset α)
    (four : ∀ e ∈ W, (v e).card = 4) (inside : ∀ e ∈ W, v e ⊆ P)
    (safe : ∀ e ∈ W, Disjoint (v e) B)
    (linear : ∀ e ∈ W, ∀ f ∈ W, e ≠ f → (v e ∩ v f).card ≤ 1)
    (p : α) (i : ℕ) (xs : List α) :
    (W.filter (fun e => p ∈ v e)).card ≤ (candidates P B W v p i xs).card + xs.length + 4 := by
  classical
  let Bad (e : β) := e ∈ W ∧ p ∈ v e ∧ ∃ z, xs[i-1]? = some z ∧ z ≠ p ∧ z ∈ v e
  let extra : Finset α := if h : ∃ e, Bad e then v h.choose else ∅
  have small : extra.card ≤ 4 := by
    by_cases h : ∃ e, Bad e
    · simp only [extra, dif_pos h, four _ h.choose_spec.1, le_rfl]
    · simp [extra,h]
  have blocked {e : β} (bad : Bad e) : v e = extra := by
    have h : ∃ e, Bad e := ⟨e,bad⟩
    obtain ⟨ee,pe,z,iz,zp,ze⟩ := bad
    obtain ⟨fe,pf,z',iz',_,zf⟩ := h.choose_spec
    have eqz : z = z' := Option.some.inj (iz.symm.trans iz')
    subst z'
    have eqe := unique_edge linear zp ee fe pe ze pf zf
    simpa only [extra, dif_pos h] using congrArg v eqe
  let Z := xs.toFinset ∪ extra
  obtain ⟨R,insideR,away,repr,bound⟩ := rich_neighbors P B W v four inside safe linear p Z
  have smaller : R ⊆ candidates P B W v p i xs := by
    intro u hu
    obtain ⟨up,e,he,pe,ue⟩ := repr u hu
    have miss := disjoint_left.mp away hu
    apply mem_filter.mpr
    refine ⟨insideR hu, ?_, up, e, he, pe, ue, ?_⟩
    · intro used
      exact miss (mem_union_left _ (List.mem_toFinset.mpr used))
    · intro z iz zp ze
      exact miss (mem_union_right _ (blocked ⟨he,pe,z,iz,zp,ze⟩ ▸ ue))
  have hcard := card_le_card smaller
  have hunion : Z.card ≤ xs.toFinset.card + extra.card := card_union_le _ _
  have hx := List.toFinset_card_le xs
  omega

/-- Different blocks through a vertex can be injected into the other vertices of the blocks. -/
private theorem blocks_through_le {α β : Type*} [DecidableEq α]
    (P : Finset α) (E : Finset β) (v : β → Finset α)
    (block : ∀ e ∈ E, v e ⊆ P ∧ (v e).card = 4)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1) (p : α) :
    (E.filter (fun e => p ∈ v e)).card ≤ P.card := by
  obtain ⟨R, inside, _, _, bound⟩ := rich_neighbors P ∅ E v
    (fun e he => (block e he).2) (fun e he => (block e he).1)
    (fun _ _ => disjoint_bot_right) linear p ∅
  have small : R.card ≤ P.card := card_le_card (inside.trans sdiff_subset)
  simpa using bound.trans (by simpa using small)

/-- First remove blocks touching a forbidden vertex, then remove blocks meeting a vertex
whose degree inside the remaining family is too low. -/
theorem prune {α β : Type*} [DecidableEq α] (d C : ℕ) (P B : Finset α)
    (E : Finset β) (v : β → Finset α)
    (hN : 16 * d^2 * C + 1 ≤ P.card) (hB : B.card^2 ≤ C * P.card)
    (block : ∀ e ∈ E, v e ⊆ P ∧ (v e).card = 4)
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1)
    (dense : P.card^2 ≤ d * E.card) :
    ∃ W ⊆ E, (∀ e ∈ W, Disjoint (v e) B) ∧ ∃ H ⊆ W,
      P.card^2 ≤ 4 * d * H.card ∧
      ∀ e ∈ H, ∀ p ∈ v e, P.card ≤ 8 * d * (W.filter (fun f => p ∈ v f)).card := by
  classical
  let W := E.filter (fun e => Disjoint (v e) B)
  let star (F : Finset β) (p : α) := F.filter (fun e => p ∈ v e)
  let L := P.filter (fun p => 8 * d * (star W p).card < P.card)
  let H := W.filter (fun e => ∀ p ∈ v e, P.card ≤ 8 * d * (star W p).card)
  refine ⟨W, filter_subset _ _, fun _ he => (mem_filter.mp he).2, H, filter_subset _ _, ?_,
    fun _ he => (mem_filter.mp he).2⟩
  have cover₁ : E ⊆ W ∪ B.biUnion (star E) := by
    intro e he
    by_cases hh : Disjoint (v e) B
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hh⟩)
    · obtain ⟨p, hv, hb⟩ := not_disjoint_iff.mp hh
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hb, mem_filter.mpr ⟨he, hv⟩⟩)
  have drop₁ : E.card ≤ W.card + B.card * P.card := by
    calc E.card ≤ (W ∪ B.biUnion (star E)).card := card_le_card cover₁
         _ ≤ W.card + (B.biUnion (star E)).card := card_union_le _ _
         _ ≤ W.card + ∑ p ∈ B, (star E p).card := Nat.add_le_add_left card_biUnion_le _
         _ ≤ W.card + ∑ _p ∈ B, P.card := Nat.add_le_add_left
           (sum_le_sum (fun p _ => blocks_through_le P E v block linear p)) _
         _ = _ := by simp
  have sizeB : 4 * d * B.card ≤ P.card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc (4 * d * B.card)^2 = 16 * d^2 * B.card^2 := by ring
         _ ≤ 16 * d^2 * (C * P.card) := Nat.mul_le_mul_left _ hB
         _ = (16 * d^2 * C) * P.card := by ring
         _ ≤ P.card * P.card := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  have cover₂ : W ⊆ H ∪ L.biUnion (star W) := by
    intro e he
    by_cases hh : ∀ p ∈ v e, P.card ≤ 8 * d * (star W p).card
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hh⟩)
    · push Not at hh
      obtain ⟨p, hp, hlow⟩ := hh
      have hpP := (block _ (mem_filter.mp he).1).1 hp
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨p, mem_filter.mpr ⟨hpP, hlow⟩, mem_filter.mpr ⟨he, hp⟩⟩)
  have drop₂ : W.card ≤ H.card + ∑ p ∈ L, (star W p).card :=
    (card_le_card cover₂).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have low : 8 * d * (∑ p ∈ L, (star W p).card) ≤ P.card^2 := by
    calc _ = ∑ p ∈ L, 8 * d * (star W p).card := mul_sum _ _ _
         _ ≤ ∑ _p ∈ L, P.card := sum_le_sum (fun _ hp => (mem_filter.mp hp).2.le)
         _ = L.card * P.card := by simp
         _ ≤ P.card * P.card := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
         _ = _ := by ring
  have bound : 8 * P.card^2 ≤ 8 * d * (H.card + (∑ p ∈ L, (star W p).card) + B.card * P.card) := by
    have h := Nat.mul_le_mul_left d (drop₁.trans (Nat.add_le_add_right drop₂ _))
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 8 (dense.trans h)
  have anchors : 4 * d * B.card * P.card ≤ P.card^2 := by
    simpa only [sq] using Nat.mul_le_mul_right P.card sizeB
  nlinarith only [bound, anchors, low]

private def rainbow {α : Type*} (P B : Finset α) (c : P → Fin 4) : Prop :=
  ∀ i : Fin 4, ∃ p ∈ B, ∃ hp : p ∈ P, c ⟨p, hp⟩ = i

private theorem colorCount {α : Type*} {P B : Finset α} (hBP : B ⊆ P) (hB : B.card = 4) :
    3 * 4^P.card ≤ 32 * (univ.filter (rainbow P B)).card := by
  classical
  let C := (↑B ≃ Fin 4) × (↑(P \ B) → Fin 4)
  let extend (fg : C) (x : P) : Fin 4 :=
    if h : x.1 ∈ B then fg.1 ⟨x.1, h⟩ else fg.2 ⟨x.1, mem_sdiff.mpr ⟨x.2, h⟩⟩
  have inj : Function.Injective extend := by
    intro f g eq
    apply Prod.ext
    · apply Equiv.ext
      intro x
      simpa only [extend, dif_pos x.2] using congrFun eq ⟨x.1, hBP x.2⟩
    · funext x
      have hx := mem_sdiff.mp x.2
      simpa only [extend, dif_neg hx.2] using congrFun eq ⟨x.1, hx.1⟩
  have good (f : C) : rainbow P B (extend f) := by
    intro i
    obtain ⟨x, hx⟩ := f.1.surjective i
    exact ⟨x.1, x.2, hBP x.2, by simpa only [extend, dif_pos x.2] using hx⟩
  have low : Fintype.card C ≤ (univ.filter (rainbow P B)).card := by
    rw [← card_univ]
    exact card_le_card_of_injOn extend (fun f _ => mem_filter.mpr ⟨mem_univ _, good f⟩) inj.injOn
  have num : Fintype.card C = 24 * 4^(P.card - 4) := by
    let e : B ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hB)
    have ef : Fintype.card (↑B ≃ Fin 4) = 24 := by
      rw [Fintype.card_equiv e, Fintype.card_coe, hB]
      decide
    simp only [C, Fintype.card_prod, ef, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      card_sdiff_of_subset hBP, hB]
  have size : P.card = P.card - 4 + 4 := (Nat.sub_add_cancel (hB ▸ card_le_card hBP)).symm
  calc
    3 * 4^P.card = 32 * Fintype.card C := by
      rw [num]
      conv_lhs => rw [size, pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ low

/-- Four disjoint color classes retain at least the fraction 3/32 of all four-point blocks. -/
theorem fourPartsSharp {α β : Type*} (P : Finset α) (E : Finset β) (v : β → Finset α)
    (hsub : ∀ e ∈ E, v e ⊆ P) (hfour : ∀ e ∈ E, (v e).card = 4) :
    ∃ (U : Fin 4 → Finset α) (H : Finset β), (∀ i, U i ⊆ P) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧ H ⊆ E ∧ 3 * E.card ≤ 32 * H.card ∧
      ∀ e ∈ H, ∀ i, ∃ p ∈ U i, p ∈ v e := by
  classical
  let C : Finset (P → Fin 4) := univ
  let good (c : P → Fin 4) (e : β) := rainbow P (v e) c
  have total : 3 * 4^P.card * E.card ≤ 32 * ∑ c ∈ C, (E.filter (good c)).card := by
    have swap : (∑ c ∈ C, (E.filter (good c)).card) =
        ∑ e ∈ E, (C.filter (fun c => good c e)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := E) good
    rw [swap, mul_sum]
    calc
      _ = ∑ _ ∈ E, 3 * 4^P.card := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun e he => colorCount (hsub e he) (hfour e he)
  have witness : ∃ c ∈ C, 3 * E.card ≤ 32 * (E.filter (good c)).card := by
    by_contra! h
    have emptyColor : C.Nonempty := ⟨fun _ => 0, mem_univ _⟩
    have upper := sum_lt_sum_of_nonempty emptyColor h
    rw [← mul_sum, sum_const, Nat.nsmul_eq_mul, show C.card = 4^P.card by simp [C]] at upper
    have reorder : 4^P.card * (3 * E.card) = 3 * 4^P.card * E.card := by ring
    omega
  obtain ⟨c, _, bound⟩ := witness
  let U (i : Fin 4) := P.filter (fun p => ∃ hp : p ∈ P, c ⟨p,hp⟩ = i)
  refine ⟨U, E.filter (good c), fun _ => filter_subset .., ?_, filter_subset .., bound, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro p hpi hpj
    obtain ⟨_, hi, ci⟩ := mem_filter.mp hpi
    obtain ⟨_, hj, cj⟩ := mem_filter.mp hpj
    exact hij (ci.symm.trans cj)
  · intro e he i
    obtain ⟨p, hb, hp, eq⟩ := (mem_filter.mp he).2 i
    exact ⟨p, mem_filter.mpr ⟨hp, hp, eq⟩, hb⟩

/-- Pin one center while retaining at least a fraction `1/D` of the blocks. -/
theorem single_pin {α β : Type*} (P : Finset α) (H : Finset β) (R : β → Finset α)
    (D : ℕ) (hP : 0 < P.card) (_hD : 0 < D)
    (hR : ∀ e ∈ H, R e ⊆ P) (hsize : ∀ e ∈ H, P.card ≤ D * (R e).card) :
    ∃ u ∈ P, ∃ G ⊆ H, H.card ≤ D * G.card ∧ ∀ e ∈ G, u ∈ R e := by
  classical
  let incid (e : β) (u : α) := u ∈ R e
  have full (e : β) (he : e ∈ H) : P.bipartiteAbove incid e = R e := by
    ext u
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hR e he h, h⟩⟩
  have average : ∑ _u ∈ P, H.card ≤ ∑ u ∈ P, D * (H.bipartiteBelow incid u).card := by
    calc
      ∑ _u ∈ P, H.card = ∑ _e ∈ H, P.card := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ H, D * (P.bipartiteAbove incid e).card :=
        sum_le_sum fun e he => (full e he).symm ▸ hsize e he
      _ = ∑ u ∈ P, D * (H.bipartiteBelow incid u).card := by
        rw [← mul_sum, ← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incid]
  obtain ⟨u, hu, hcount⟩ := exists_le_of_sum_le (card_pos.mp hP) average
  exact ⟨u, hu, H.bipartiteBelow incid u, filter_subset _ _, hcount,
    fun e he => (mem_filter.mp he).2⟩

/-- Iteratively pin eight distinct centers while keeping a common dense family of blocks. -/
theorem eight_pins {α β : Type*} (P : Finset α) (H : Finset β)
    (R : ℕ → List α → β → Finset α) (D : ℕ)
    (hP : 0 < P.card) (hH : 0 < H.card) (hD : 0 < D)
    (hR : ∀ i < 8, ∀ xs : List α, xs.length = i → ∀ e ∈ H, R i xs e ⊆ P)
    (fresh : ∀ i < 8, ∀ xs : List α, xs.length = i → ∀ e ∈ H, ∀ u ∈ R i xs e, u ∉ xs)
    (rich : ∀ i < 8, ∀ xs : List α, xs.length = i → ∀ e ∈ H, P.card ≤ D * (R i xs e).card) :
    ∃ (xs : List α) (len : xs.length = 8), xs.Nodup ∧ ∃ G ⊆ H,
      H.card ≤ D^8 * G.card ∧ ∀ e ∈ G, ∀ (j : ℕ) (hj : j < 8),
        xs[j]'(by omega) ∈ R j (xs.take j) e := by
  have iter (n : ℕ) (hn : n ≤ 8) :
      ∃ (xs : List α) (len : xs.length = n), xs.Nodup ∧ ∃ G ⊆ H,
        H.card ≤ D^n * G.card ∧ ∀ e ∈ G, ∀ (j : ℕ) (hj : j < n),
          xs[j]'(by omega) ∈ R j (xs.take j) e := by
    induction n with
    | zero =>
      exact ⟨[], rfl, List.nodup_nil, H, Subset.rfl, by simp, by simp⟩
    | succ n ih =>
      have hn8 : n < 8 := by omega
      obtain ⟨xs, len, distinct, A, hAH, hsize, ready⟩ := ih (by omega)
      obtain ⟨u, _, G, hGA, hcount, hpin⟩ :=
        single_pin P A (R n xs) D hP hD (fun e he => hR n hn8 xs len e (hAH he))
          (fun e he => rich n hn8 xs len e (hAH he))
      have bound : H.card ≤ D^(n+1) * G.card := calc
        H.card ≤ D^n * A.card := hsize
        _ ≤ D^n * (D * G.card) := Nat.mul_le_mul_left _ hcount
        _ = _ := by rw [pow_succ, Nat.mul_assoc]
      have hnG : G.Nonempty := by
        apply card_pos.mp
        by_contra! hz
        have hz' : G.card = 0 := by omega
        have hzH : H.card ≤ 0 := by simpa only [hz', Nat.mul_zero] using bound
        omega
      obtain ⟨a, ha⟩ := hnG
      have hu := fresh n hn8 xs len a (hAH (hGA ha)) u (hpin a ha)
      refine ⟨xs ++ [u], by simp [len], ?_, G, fun _ he => hAH (hGA he), bound, ?_⟩
      · rw [List.nodup_append_comm]
        simpa using And.intro hu distinct
      · intro e he j hj
        by_cases hjn : j < n
        · rw [List.getElem_append_left (by omega), List.take_append_of_le_length (by omega)]
          exact ready e (hGA he) j hjn
        · have hj' : j = xs.length := by omega
          subst j
          rw [List.take_append_length, List.getElem_append_right (by omega)]
          simpa [len] using hpin e he
  exact iter 8 (by decide)

/-- The two consecutive pins in each color have distinct clean witness edges. -/
theorem finishPins {α β : Type*} [DecidableEq α]
    (P B : Finset α) (W E J G : Finset β) (v : β → Finset α)
    (X : Fin 4 → Finset α) (p : β → Fin 4 → α)
    (hWE : W ⊆ E) (clean : ∀ e ∈ W, Disjoint (v e) B)
    (hGJ : G ⊆ J) (hG : G.Nonempty) (hX : ∀ i, X i ⊆ P \ B)
    (Xdis : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hp : ∀ e ∈ J, ∀ i, p e i ∈ X i ∧ p e i ∈ v e)
    (xs : List α) (len : xs.length = 8) (nodup : xs.Nodup)
    (pins : ∀ e ∈ G, ∀ j (hj : j < 8), xs[j]'(by omega) ∈
      candidates P B W v (p e ⟨j/2%4, by omega⟩) j (xs.take j)) :
    ∃ (u : (Fin 4 × Bool) ↪ α) (U : Fin 4 → Finset α),
      (∀ t, u t ∈ P \ B) ∧ (∀ i, U i ⊆ P \ B) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, ∀ q ∈ U i, ∃ m : Bool → β, m false ≠ m true ∧
        ∀ j, m j ∈ E ∧ Disjoint (v (m j)) B ∧
          u (i,j) ≠ q ∧ u (i,j) ∈ v (m j) ∧ q ∈ v (m j)) ∧
      (∀ e ∈ G, ∀ i, ∃ q ∈ U i, q ∈ v e) := by
  classical
  let pos (t : Fin 4 × Bool) := 2 * t.1.val + t.2.toNat
  have inRange (t : Fin 4 × Bool) : pos t < 8 := by
    dsimp [pos]
    have := t.1.isLt
    have := t.2.toNat_le
    omega
  let u : (Fin 4 × Bool) ↪ α :=
    { toFun := fun t => xs[pos t]'(by have := inRange t; omega)
      inj' := by
        rintro ⟨i,b⟩ ⟨j,c⟩ h
        have eq := nodup.getElem_inj_iff.mp h
        cases b <;> cases c <;> simp [pos] at eq ⊢ <;> first | exact Fin.ext (by omega) | omega }
  have spec {e} (he : e ∈ G) (i : Fin 4) (b : Bool) :
      u (i,b) ∈ candidates P B W v (p e i) (pos (i,b)) (xs.take (pos (i,b))) := by
    have valseq : (⟨pos (i,b) / 2 % 4, by omega⟩ : Fin 4) = i := by
      apply Fin.ext
      dsimp [pos]
      have := i.isLt
      have := b.toNat_le
      omega
    change xs[pos (i,b)]'(by have := inRange (i,b); omega) ∈ _
    simpa only [valseq] using pins e he (pos (i,b)) (inRange _)
  let U (i : Fin 4) := G.image (fun e => p e i)
  have Usub (i : Fin 4) : U i ⊆ X i := by
    rintro q hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    exact (hp e (hGJ he) i).1
  refine ⟨u, U, ?_, fun i => (Usub i).trans (hX i), ?_, ?_, ?_⟩
  · rintro ⟨i,b⟩
    obtain ⟨e, he⟩ := hG
    exact (mem_filter.mp (spec he i b)).1
  · intro i j hij
    exact (Xdis hij).mono (Usub i) (Usub j)
  · intro i q hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    obtain ⟨_, _, ne₀, m₀, hm₀, p₀, u₀, _⟩ := mem_filter.mp (spec he i false)
    obtain ⟨_, _, ne₁, m₁, hm₁, p₁, u₁, skip⟩ := mem_filter.mp (spec he i true)
    have prev : (xs.take (pos (i,true)))[pos (i,true)-1]? = some (u (i,false)) := by
      change (xs.take (2*i.val + 1))[2*i.val + 1-1]? = some xs[2*i.val + 0]
      simp only [Nat.add_sub_cancel, Nat.add_zero, List.getElem?_take_of_succ]
      exact List.getElem?_eq_getElem (by omega)
    have neq : m₀ ≠ m₁ := by
      rintro rfl
      exact skip _ prev ne₀ u₀
    refine ⟨fun b => if b then m₁ else m₀, neq, ?_⟩
    intro j
    cases j
    · exact ⟨hWE hm₀, clean _ hm₀, ne₀, u₀, p₀⟩
    · exact ⟨hWE hm₁, clean _ hm₁, ne₁, u₁, p₁⟩
  · intro e he i
    exact ⟨p e i, mem_image_of_mem _ he, (hp e (hGJ he) i).2⟩

/-- A dense linear four-uniform hypergraph contains a dense four-partite family in
which each part is seen from its own two centers. The estimate is uniform over
the forbidden set once the given size threshold is reached. -/
theorem eight_centers {α β : Type*} [DecidableEq α] (d C : ℕ) (hd : 0 < d)
    (P B : Finset α) (E : Finset β) (v : β → Finset α)
    (hn : max (16*d^2*C + 1) (176*d) ≤ P.card) (hB : B.card^2 ≤ C * P.card)
    (hv : ∀ e ∈ E, v e ⊆ P ∧ (v e).card = 4)
    (hl : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1)
    (hdense : P.card^2 ≤ d * E.card) :
    ∃ u : (Fin 4 × Bool) ↪ α, ∃ U : Fin 4 → Finset α,
      (∀ t, u t ∈ P \ B) ∧ (∀ i, U i ⊆ P \ B) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, ∀ p ∈ U i, ∃ m : Bool → β, m false ≠ m true ∧
        ∀ j, m j ∈ E ∧ Disjoint (v (m j)) B ∧
          u (i, j) ≠ p ∧ u (i, j) ∈ v (m j) ∧ p ∈ v (m j)) ∧
      ∃ G ⊆ E, P.card^2 ≤ (44*d*(16*d)^8) * G.card ∧
        ∀ e ∈ G, ∀ i, ∃ p ∈ U i, p ∈ v e := by
  classical
  obtain ⟨n₁, n₂⟩ := max_le_iff.mp hn
  have pos : 0 < P.card := by omega
  obtain ⟨W, hWE, clean, H, hHW, hcount, hdegree⟩ :=
    prune d C P B E v n₁ hB hv hl hdense
  have inW : ∀ e ∈ W, v e ⊆ P \ B := by
    intro e he p hp
    exact mem_sdiff.mpr ⟨(hv e (hWE he)).1 hp, disjoint_left.mp (clean e he) hp⟩
  obtain ⟨X, J, hX, disj, hJH, hcolor, meets⟩ :=
    fourPartsSharp (P \ B) H v (fun e he => inW e (hHW he))
      (fun e he => (hv e (hWE (hHW he))).2)
  obtain ⟨a, _ha⟩ := card_pos.mp pos
  let p (e : β) (i : Fin 4) := if he : e ∈ J then (meets e he i).choose else a
  have hp (e : β) (he : e ∈ J) (i : Fin 4) : p e i ∈ X i ∧ p e i ∈ v e := by
    simpa only [p, dif_pos he] using (meets e he i).choose_spec
  let slot (i : ℕ) : Fin 4 := ⟨i / 2 % 4, by omega⟩
  let R (i : ℕ) (xs : List α) (e : β) := candidates P B W v (p e (slot i)) i xs
  have posJ : 0 < J.card := by
    by_contra! hz
    have hzero : H.card = 0 := by omega
    rw [hzero, Nat.mul_zero] at hcount
    have := Nat.pow_pos pos (n := 2)
    omega
  have rich (i : ℕ) (hi : i < 8) (xs : List α) (hlen : xs.length = i)
      (e : β) (he : e ∈ J) : P.card ≤ (16*d) * (R i xs e).card := by
    let q := p e (slot i)
    have degree := hdegree e (hJH he) q (hp e he (slot i)).2
    have cost := candidate_bound P B W v (fun f hf => (hv f (hWE hf)).2)
      (fun f hf => (hv f (hWE hf)).1) clean
      (fun f hf g hg => hl f (hWE hf) g (hWE hg)) q i xs
    have bound : (W.filter (fun f => q ∈ v f)).card ≤ (R i xs e).card + 11 := by
      change _ ≤ (candidates P B W v q i xs).card + 11
      omega
    have density := degree.trans (Nat.mul_le_mul_left (8*d) bound)
    nlinarith only [density, n₂]
  obtain ⟨xs, len, nd, G, hGJ, hmass, pins⟩ := eight_pins P J R (16*d) pos posJ
    (by positivity)
    (by
      intro i _ xs _ e _ u hu
      exact (mem_sdiff.mp (mem_filter.mp hu).1).1)
    (by
      intro i _ xs _ e _ u hu
      exact (mem_filter.mp hu).2.1)
    rich
  have hG : G.Nonempty := by
    apply card_pos.mp
    by_contra! h
    have hz : G.card = 0 := by omega
    rw [hz, Nat.mul_zero] at hmass
    omega
  obtain ⟨u, U, hu, hU, hdj, hrays, hfinal⟩ :=
    finishPins P B W E J G v X p hWE clean hGJ hG hX (by intro i j hij; exact disj i j hij) hp xs len nd pins
  refine ⟨u, U, hu, hU, hdj, hrays, G, hGJ.trans (hJH.trans (hHW.trans hWE)), ?_, hfinal⟩
  calc
    P.card^2 ≤ 4*d * H.card := hcount
    _ ≤ 4*d * (11 * J.card) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 4*d * (11 * ((16*d)^8 * G.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmass)
    _ = _ := by ring

end PencilCenters

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1.H1 := by
  intro d C hd
  refine ⟨44*d*(16*d)^8, by positivity, max (16*d^2*C+1) (176*d), ?_⟩
  intro α β _ P B E v hn _ hB hv hl dense
  exact PencilCenters.eight_centers d C hd P B E v hn hB hv hl dense
