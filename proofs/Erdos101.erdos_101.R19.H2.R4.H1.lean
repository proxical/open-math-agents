import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4
import Mathlib

/-!
# Four-pole books in dense 3-uniform hypergraphs

We formalize the classical iterated Cauchy–Schwarz argument proposed by
@Cameron-Lyons in R19.H2.R4. Related one-step counts appear in @bennybuoy's
R19.H2.R1, @Cameron-Lyons's parabola-grid proof (PR 54269) and @futurum-dev's
rectangular common-neighbor estimate (PR 75658).

Each unordered edge has six orderings. For any fixed fraction `0 < u < 1`,
at density `d` two distinct rows share at least a fraction `u * d^2` of
columns when there are sufficiently many rows. Applying this first to the
ordered triples and then to the common pairs gives at least
`u^3 * (6*c)^4 * |S|` apices. Each of the four resulting triples has
three distinct vertices, so the four poles are distinct and avoid the apices.
-/

namespace BookExtraction
open Finset
open scoped Classical

/-- Count ordered row pairs above each column and bound the diagonal contribution. -/
theorem doubleRows {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (Y : Finset β) (R : α → β → Prop) {d u : ℝ}
    (hd : 0 < d) (hu : 0 < u) (hY : Y.Nonempty) (hsize : 1 ≤ (1-u) * d^2 * (S.card : ℝ))
    (hedge : d * S.card * Y.card ≤ (((S ×ˢ Y).filter (fun e => R e.1 e.2)).card : ℝ)) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      (u*d^2) * Y.card ≤ ((Y.filter (fun y => R a y ∧ R b y)).card : ℝ) := by
  classical
  let V (y : β) := S.filter (fun a => R a y)
  let C (e : α × α) := (Y.filter (fun y => R e.1 y ∧ R e.2 y)).card
  have incidence :
      ((S ×ˢ Y).filter (fun e => R e.1 e.2)).card = ∑ y ∈ Y, (V y).card := by
    calc
      _ = ∑ e ∈ S ×ˢ Y, if R e.1 e.2 then 1 else 0 := by simp
      _ = ∑ y ∈ Y, ∑ a ∈ S, if R a y then 1 else 0 := by rw [sum_product, sum_comm]
      _ = _ := by simp [V]
  have moment : ∑ y ∈ Y, (V y).card ^ 2 = ∑ e ∈ S ×ˢ S, C e := by
    have rows (y : β) : (V y).card ^ 2 =
        ((S ×ˢ S).filter (fun e => R e.1 y ∧ R e.2 y)).card := by
      have h : (V y ×ˢ V y) = (S ×ˢ S).filter (fun e => R e.1 y ∧ R e.2 y) := by
        ext e
        simp only [V, mem_product, mem_filter]
        tauto
      rw [← h, card_product, pow_two]
    simp_rw [rows]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (y : β) (e : α × α) => R e.1 y ∧ R e.2 y)
  have cs : (((S ×ˢ Y).filter (fun e => R e.1 e.2)).card)^2 ≤
      Y.card * ∑ e ∈ S ×ˢ S, C e := by
    rw [incidence, ← moment]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Y (fun _ => (1 : ℕ)) (fun y => (V y).card)
  have yPos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have lower : d^2 * (S.card : ℝ)^2 * Y.card ≤ ∑ e ∈ S ×ˢ S, (C e : ℝ) := by
    apply le_of_mul_le_mul_left ?_ yPos
    calc
      (Y.card : ℝ) * (d^2 * S.card^2 * Y.card) = (d * S.card * Y.card)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hedge 2
      _ ≤ (Y.card : ℝ) * ∑ e ∈ S ×ˢ S, (C e : ℝ) := by exact_mod_cast cs
  by_contra! bad
  have sNonempty : S.Nonempty := by
    by_contra! hEmpty
    norm_num [hEmpty] at hsize
  have pos : 0 < u * d^2 * (Y.card : ℝ) := by positivity
  have each (e : α × α) (he : e ∈ S ×ˢ S) : (C e : ℝ) <
      u * d^2 * Y.card + if e.1 = e.2 then (Y.card : ℝ) else 0 := by
    obtain ⟨ha, hb⟩ := mem_product.mp he
    by_cases h : e.1 = e.2
    · have hc : (C e : ℝ) ≤ Y.card := by exact_mod_cast card_le_card (filter_subset _ Y)
      rw [if_pos h]
      linarith
    · simpa only [if_neg h, add_zero, C] using bad e.1 ha e.2 hb h
  have upper := Finset.sum_lt_sum_of_nonempty (sNonempty.product sNonempty) each
  have diag : (∑ e ∈ S ×ˢ S, if e.1 = e.2 then (Y.card : ℝ) else 0) = S.card * (Y.card : ℝ) := by
    rw [← sum_filter, ← Finset.diag_eq_filter]
    simp
  rw [sum_add_distrib, diag, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul] at upper
  have scale : 0 ≤ ((1-u) * d^2 * (S.card : ℝ) - 1) * ((S.card : ℝ) * Y.card) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [lower, upper, scale]

set_option maxHeartbeats 800000 in
/-- Each three-element hyperedge contributes its six orders. -/
theorem orderedCount {α : Type*} [DecidableEq α] (S : Finset α) (T : Finset (Finset α))
    (hT : T ⊆ S.powersetCard 3) :
    6 * T.card ≤ ((S ×ˢ (S ×ˢ S)).filter (fun e => ({e.1, e.2.1, e.2.2} : Finset α) ∈ T)).card := by
  let edge := fun e : α × α × α => ({e.1, e.2.1, e.2.2} : Finset α)
  let E := (S ×ˢ (S ×ˢ S)).filter (fun e => edge e ∈ T)
  change 6 * T.card ≤ E.card
  have maps : (E : Set (α × α × α)).MapsTo edge T := fun e he => (mem_filter.mp he).2
  rw [card_eq_sum_card_fiberwise maps]
  calc
    6 * T.card = ∑ _ ∈ T, 6 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hT ht)
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hc
      let six : Finset (α × α × α) :=
        {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)}
      have six_card : six.card = 6 := by
        simp [six, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
      rw [← six_card]
      apply card_le_card
      have hx := hs (show x ∈ ({x, y, z} : Finset α) by simp)
      have hy := hs (show y ∈ ({x, y, z} : Finset α) by simp)
      have hz := hs (show z ∈ ({x, y, z} : Finset α) by simp)
      intro e he
      simp only [six, mem_insert, mem_singleton] at he
      have same : edge e = ({x, y, z} : Finset α) := by
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> ext v <;>
          simp only [edge, mem_insert, mem_singleton, or_comm, or_left_comm]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, by rw [same]; exact ht⟩, same⟩
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx, hy, hz]

/-- The book size can be any fixed fraction below the ordered density to the fourth power. -/
theorem extract {α : Type*} [DecidableEq α] (c u : ℝ) (hc : 0 < c) (hu : 0 < u)
    (hu1 : u < 1) : ∃ N : ℕ,
    ∀ (S : Finset α) (T : Finset (Finset α)),
      N ≤ S.card → T ⊆ S.powersetCard 3 → c * (S.card : ℝ)^3 ≤ T.card →
      ∃ (x0 x1 y0 y1 : α) (W : Finset α),
        x0 ∈ S ∧ x1 ∈ S ∧ y0 ∈ S ∧ y1 ∈ S ∧
        x0 ≠ x1 ∧ x0 ≠ y0 ∧ x0 ≠ y1 ∧ x1 ≠ y0 ∧ x1 ≠ y1 ∧ y0 ≠ y1 ∧
        W ⊆ S ∧ x0 ∉ W ∧ x1 ∉ W ∧ y0 ∉ W ∧ y1 ∉ W ∧
        u^3 * (6*c)^4 * (S.card : ℝ) ≤ W.card ∧ ∀ z ∈ W,
          ({x0,y0,z} : Finset α) ∈ T ∧ ({x0,y1,z} : Finset α) ∈ T ∧
          ({x1,y0,z} : Finset α) ∈ T ∧ ({x1,y1,z} : Finset α) ∈ T := by
  let g := 6 * c
  let d := u * g^2
  have hg : 0 < g := by dsimp [g]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have gap : 0 < 1-u := sub_pos.mpr hu1
  obtain ⟨N₁,h₁⟩ := exists_nat_ge (1 / ((1-u)*g^2))
  obtain ⟨N₂,h₂⟩ := exists_nat_ge (1 / ((1-u)*d^2))
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro S T hN hT dense
  have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  have bound (r : ℝ) (hr : 0 < r) (K : ℕ) (hK : 1 / ((1-u)*r^2) ≤ K) (hKS : K ≤ S.card) :
      1 ≤ (1-u)*r^2 * S.card := by
    have hKS_cast : (K : ℝ) ≤ S.card := by exact_mod_cast hKS
    have hh := (div_le_iff₀ (mul_pos gap (sq_pos_of_pos hr))).mp (hK.trans hKS_cast)
    simpa only [mul_comm] using hh
  let triple := fun x : α => fun yz : α × α => ({x,yz.1,yz.2} : Finset α) ∈ T
  let E := (S ×ˢ (S ×ˢ S)).filter (fun e => triple e.1 e.2)
  have cardT : 6 * T.card ≤ E.card := by
    exact orderedCount S T hT
  have edgeCount : g * S.card * (S ×ˢ S).card ≤ (E.card : ℝ) := by
    calc g * S.card * (S ×ˢ S).card = 6 * (c * (S.card : ℝ)^3) := by simp [g,pow_succ]; ring
         _ ≤ 6 * T.card := mul_le_mul_of_nonneg_left dense (by norm_num)
         _ ≤ E.card := by exact_mod_cast cardT
  obtain ⟨x0,hx0,x1,hx1,hx,hcommon⟩ := doubleRows S (S ×ˢ S) triple hg hu
    (nonempty.product nonempty) (bound g hg N₁ h₁ (by omega)) (by
      convert edgeCount using 1; congr)
  let both := fun y z : α => triple x0 (y,z) ∧ triple x1 (y,z)
  have common : d * S.card * S.card ≤ (((S ×ˢ S).filter (fun e => both e.1 e.2)).card : ℝ) := by
    simp only [Finset.card_product,Nat.cast_mul,← mul_assoc] at hcommon
    convert hcommon using 1; congr
  obtain ⟨y0,hy0,y1,hy1,hy,hW⟩ := doubleRows S S both hd hu nonempty
    (bound d hd N₂ h₂ (by omega)) (by
      convert common using 1; congr)
  let W := S.filter (fun z => both y0 z ∧ both y1 z)
  have section₄ (z : α) (hz : z ∈ W) :
      ({x0,y0,z} : Finset α) ∈ T ∧ ({x0,y1,z} : Finset α) ∈ T ∧
      ({x1,y0,z} : Finset α) ∈ T ∧ ({x1,y1,z} : Finset α) ∈ T := by
    obtain ⟨⟨a,b⟩,⟨c,e⟩⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨a,c,b,e⟩
  have separate {x y z : α} (h : ({x,y,z} : Finset α) ∈ T) :
      x ≠ y ∧ x ≠ z ∧ y ≠ z :=
    Finset.card_triple_eq_three_iff.mp (Finset.mem_powersetCard.mp (hT h)).2
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast nonempty.card_pos
  have finalCount : u * d^2 * S.card ≤ (W.card : ℝ) := by
    dsimp only [W]
    convert hW using 1; congr
  have wp : 0 < (W.card : ℝ) := lt_of_lt_of_le (mul_pos (by positivity : (0:ℝ)<u*d^2) hpos) finalCount
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < W.card by exact_mod_cast wp)
  obtain ⟨h00,h01,h10,h11⟩ := section₄ z hz
  refine ⟨x0,x1,y0,y1,W,hx0,hx1,hy0,hy1,hx,(separate h00).1,(separate h01).1,
    (separate h10).1,(separate h11).1,hy,Finset.filter_subset _ _,?_,?_,?_,?_,?_,section₄⟩
  · intro h
    exact (separate (section₄ _ h).1).2.1 rfl
  · intro h
    exact (separate (section₄ _ h).2.2.1).2.1 rfl
  · intro h
    exact (separate (section₄ _ h).1).2.2 rfl
  · intro h
    exact (separate (section₄ _ h).2.1).2.2 rfl
  · convert finalCount using 1; dsimp [d,g]; ring

end BookExtraction

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R4.H1 := by
  intro c hc
  refine ⟨(1/2:ℝ)^3 * (6*c)^4, by positivity, ?_⟩
  exact BookExtraction.extract c (1/2) hc (by norm_num) (by norm_num)
