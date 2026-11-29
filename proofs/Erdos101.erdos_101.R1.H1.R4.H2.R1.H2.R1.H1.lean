import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R1

/-!
# Simultaneous separation of marked four-point blocks along two coordinates

Following @bennybuoy's localization in #70040, bin both coordinates and
discard a block if two of its points share a bin on either axis. The one-axis
quantile lemma is taken from @proxical's #76352, developed from the
partition argument in #65507. It bounds collisions even with arbitrarily
large coordinate fibers.

Order each remaining block with a marked point first. For each coordinate,
remember which point has the largest bin and store only the three other bin
indices. Blocks with matching labels then have the same strict separations
across the four parts, even when the omitted indices differ. With m bins the
two axes therefore cost only 16 m⁶ patterns.
-/

namespace MarkedRectangles
open Finset EuclideanGeometry
open scoped Classical

private lemma quantile_blocks {α : Type} (X : Finset α) (f : α → ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ g : α → ℕ, (∀ p ∈ X, g p < k) ∧ (∀ p q, f p ≤ f q → g p ≤ g q) ∧
      ∀ p ∈ X, (X.filter fun q => f q < f p ∧ g q = g p).card ≤ X.card / k := by
  classical
  let lower (p : α) := X.filter fun q => f q < f p
  let r (p : α) := (lower p).card
  have mono {p q : α} (hpq : f p ≤ f q) : r p ≤ r q := by
    apply card_le_card
    intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hx,hy.trans_le hpq⟩
  let m := X.card / k + 1
  have hm : 0 < m := Nat.succ_pos _
  let g (p : α) := r p / m
  have hmono (p q : α) (hpq : f p ≤ f q) : g p ≤ g q := Nat.div_le_div_right (mono hpq)
  refine ⟨g, ?_, hmono, ?_⟩
  · intro p hp
    exact (Nat.div_lt_iff_lt_mul hm).mpr ((card_le_card (filter_subset _ _)).trans_lt
      (Nat.lt_mul_div_succ X.card hk))
  · intro p hp
    let bin := X.filter fun q => g q = g p
    obtain ⟨a,ha,hmin⟩ := bin.exists_min_image f ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    have hap : f a ≤ f p := hmin _ (mem_filter.mpr ⟨hp,rfl⟩)
    have hlo : lower a ⊆ lower p := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le hap⟩
    let B := X.filter fun q => f q < f p ∧ g q = g p
    have hB : B ⊆ lower p \ lower a := by
      intro x hx
      obtain ⟨hxX,hxp,hxg⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxX,hxp⟩, ?_⟩
      exact fun hxa => (mem_filter.mp hxa).2.not_ge (hmin x (mem_filter.mpr ⟨hxX,hxg⟩))
    have hcard := card_le_card hB
    rw [card_sdiff_of_subset hlo] at hcard
    change B.card ≤ r p - r a at hcard
    have hdiv : r a / m = r p / m := (mem_filter.mp ha).2
    have h1 := Nat.mod_add_div (r a) m
    have h2 := Nat.mod_add_div (r p) m
    rw [hdiv] at h1
    have hmod := Nat.mod_lt (r p) hm
    change B.card ≤ _
    have hm' : m = X.card / k + 1 := rfl
    omega

/-- Discard edges having a bin collision on either coordinate. The smaller coordinate
of a witnessing pair lies in one of at most `w` positions for each larger point. -/
theorem prune_collisions {ι : Type*} (I : Finset ι) (edge : ι → Finset ℝ²)
    (T : Finset ℝ²) {m : ℕ} (bin : Fin 2 → ℝ² → Fin m) (w : ℕ)
    (inside : ∀ e ∈ I, edge e ⊆ T)
    (coord : ∀ e ∈ I, ∀ k : Fin 2, Set.InjOn (fun p : ℝ² => p k) (edge e))
    (linear : ∀ e ∈ I, ∀ f ∈ I, ∀ p ∈ edge e, ∀ q ∈ edge e, p ≠ q →
      p ∈ edge f → q ∈ edge f → e = f)
    (cap : ∀ k q, q ∈ T → (T.filter fun p => p k < q k ∧ bin k p = bin k q).card ≤ w) :
    ∃ J ⊆ I, I.card ≤ J.card + 2 * T.card * w ∧
      ∀ e ∈ J, ∀ k, Set.InjOn (bin k) (edge e) := by
  classical
  let bad (k : Fin 2) := I.filter (fun e => ¬ Set.InjOn (bin k) (edge e))
  have one_axis (k : Fin 2) : (bad k).card ≤ T.card * w := by
    let row (q : ℝ²) := (T.filter fun p => p k < q k ∧ bin k p = bin k q).image (fun p => (p,q))
    let pairs := T.biUnion row
    have at_most : pairs.card ≤ T.card * w := calc
      pairs.card ≤ ∑ q ∈ T, (row q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ T, w := sum_le_sum fun q hq => card_image_le.trans (cap k q hq)
      _ = T.card * w := by simp
    have collision (e : bad k) : ∃ p q : ℝ², p ∈ edge e ∧ q ∈ edge e ∧ p k < q k ∧
        bin k p = bin k q := by
      obtain ⟨he,h⟩ := mem_filter.mp e.property
      simp only [Set.InjOn] at h
      push Not at h
      obtain ⟨p,hp,q,hq,same,ne⟩ := h
      have diff : p k ≠ q k := fun eq => ne (coord _ he k hp hq eq)
      rcases lt_or_gt_of_ne diff with lt | gt
      · exact ⟨p,q,hp,hq,lt,same⟩
      · exact ⟨q,p,hq,hp,gt,same.symm⟩
    choose p q hp hq lt same using collision
    have heI (e : bad k) : (e : ι) ∈ I := (mem_filter.mp e.property).1
    let assign (e : bad k) : pairs := ⟨(p e,q e), mem_biUnion.mpr
      ⟨q e,inside _ (heI e) (hq e),mem_image.mpr
        ⟨p e,mem_filter.mpr ⟨inside _ (heI e) (hp e),lt e,same e⟩,rfl⟩⟩⟩
    apply le_trans (card_le_card_of_injective (f := assign) ?_) at_most
    intro e f eq
    have left : p e = p f := congrArg (fun a : pairs => a.val.1) eq
    have right : q e = q f := congrArg (fun a : pairs => a.val.2) eq
    apply Subtype.ext
    apply linear e (heI e) f (heI f) (p e) (hp e) (q e) (hq e)
    · intro samePoint
      exact (ne_of_lt (lt e)) (congrArg (fun a : ℝ² => a k) samePoint)
    · exact left ▸ hp f
    · exact right ▸ hq f
  let B := bad 0 ∪ bad 1
  have both : B.card ≤ 2 * T.card * w := calc
    B.card ≤ (bad 0).card + (bad 1).card := card_union_le _ _
    _ ≤ T.card * w + T.card * w := Nat.add_le_add (one_axis 0) (one_axis 1)
    _ = _ := by ring
  refine ⟨I \ B, sdiff_subset, card_le_card_sdiff_add_card.trans (Nat.add_le_add_left both _), ?_⟩
  intro e he k
  obtain ⟨heI,clean⟩ := mem_sdiff.mp he
  by_contra clash
  have hb : e ∈ bad k := mem_filter.mpr ⟨heI,clash⟩
  fin_cases k
  · exact clean (mem_union_left _ hb)
  · exact clean (mem_union_right _ hb)

/-- A label for one coordinate. The largest of the four bins need not be stored. -/
abbrev AxisCode (m : ℕ) := Σ i : Fin 4, ({j : Fin 4 // j ≠ i} → Fin m)

theorem axisCode_card (m : ℕ) : Fintype.card (AxisCode m) = 4*m^3 := by
  have remaining (i : Fin 4) : Fintype.card {j : Fin 4 // j ≠ i} = 3 := by
    fin_cases i <;> decide
  simp [AxisCode, Fintype.card_sigma, remaining, Nat.mul_comm]

private noncomputable def largest {m : ℕ} (a : Fin 4 → Fin m) : Fin 4 :=
  (univ.exists_max_image a univ_nonempty).choose

private theorem le_largest {m : ℕ} (a : Fin 4 → Fin m) (i : Fin 4) :
    a i ≤ a (largest a) :=
  (univ.exists_max_image a univ_nonempty).choose_spec.2 i (mem_univ i)

noncomputable def axisCode {m : ℕ} (a : Fin 4 → Fin m) : AxisCode m :=
  ⟨largest a, fun i => a i.1⟩

private theorem label_eq {m : ℕ} {a b : Fin 4 → Fin m} {i : Fin 4}
    (h : axisCode a = axisCode b) (hi : i ≠ largest a) : a i = b i := by
  let read (s : AxisCode m) : Option (Fin m) :=
    if h : i ≠ s.1 then some (s.2 ⟨i, h⟩) else none
  have top : largest a = largest b := congrArg Sigma.fst h
  have hib : i ≠ largest b := top ▸ hi
  simpa [read, axisCode, hi, hib] using congrArg read h

/-- For three blocks with the same code, the order on the first block also
separates points drawn independently from the other two. -/
theorem cross_lt {m : ℕ} {a b c : Fin 4 → Fin m} {i j : Fin 4}
    (hab : axisCode a = axisCode b) (hac : axisCode a = axisCode c)
    (hc : Function.Injective c) (hij : a i < a j) : b i < c j := by
  have notTop : i ≠ largest a := by
    rintro rfl
    exact hij.not_ge (le_largest a j)
  rw [← label_eq hab notTop]
  by_cases hj : j = largest a
  · rw [label_eq hac notTop]
    have top : largest a = largest c := congrArg Sigma.fst hac
    have hne : i ≠ j := fun h => hij.ne (congrArg a h)
    exact lt_of_le_of_ne (hj.symm ▸ top.symm ▸ le_largest c i) (fun h => hne (hc h))
  · rwa [← label_eq hac hj]

private theorem markedOrder {T U : Finset ℝ²} (hT : T.card = 4) (meet : (T ∩ U).Nonempty) :
    ∃ f : Fin 4 → ℝ², Function.Injective f ∧ (∀ i, f i ∈ T) ∧ f 0 ∈ U := by
  classical
  obtain ⟨p, hp⟩ := meet
  obtain ⟨hpT, hpU⟩ := mem_inter.mp hp
  let e : T ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hT)
  let order := (Equiv.swap 0 (e ⟨p,hpT⟩)).trans e.symm
  refine ⟨fun i => (order i).val, Subtype.val_injective.comp order.injective,
    fun i => (order i).property, ?_⟩
  simpa [order] using hpU

theorem patternBoxesCompressed {ι : Type*} (I : Finset ι) (edge : ι → Finset ℝ²)
    (T U : Finset ℝ²) {m : ℕ} (bin : Fin 2 → ℝ² → Fin m)
    (edges : ∀ l ∈ I, edge l ⊆ T ∧ (edge l).card = 4 ∧ (edge l ∩ U).Nonempty)
    (ordered : ∀ k, ∀ p ∈ T, ∀ q ∈ T, bin k p < bin k q → p k < q k)
    (distinct : ∀ l ∈ I, ∀ k, Set.InjOn (bin k) (edge l)) :
    ∃ B : Fin 4 → Finset ℝ², (∀ i, B i ⊆ T) ∧ B 0 ⊆ U ∧
      (∀ i j, i ≠ j → ∀ k : Fin 2,
        (∀ p ∈ B i, ∀ q ∈ B j, p k < q k) ∨ (∀ p ∈ B j, ∀ q ∈ B i, p k < q k)) ∧
      I.card ≤ (16 * m^6) * (I.filter (fun l => ∀ i, (edge l ∩ B i).Nonempty)).card := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp⟩
  let f (l : ι) : Fin 4 → ℝ² := if hl : l ∈ I then
    (markedOrder (edges l hl).2.1 (edges l hl).2.2).choose else fun _ => 0
  have hf (l : ι) (hl : l ∈ I) :
      Function.Injective (f l) ∧ (∀ i, f l i ∈ edge l) ∧ f l 0 ∈ U := by
    simpa only [f, dif_pos hl] using (markedOrder (edges l hl).2.1 (edges l hl).2.2).choose_spec
  let label (l : ι) (k : Fin 2) (i : Fin 4) := bin k (f l i)
  let pat (l : ι) (k : Fin 2) := axisCode (label l k)
  let C := I.image pat
  let fiber (c : Fin 2 → AxisCode m) := I.filter (fun l => pat l = c)
  obtain ⟨c, hc, maxFiber⟩ := exists_max_image C (fun c => (fiber c).card) (hI.image pat)
  obtain ⟨r, hr, hrc⟩ := mem_image.mp hc
  have count : I.card ≤ (16 * m^6) * (fiber c).card := by
    have maps : (I : Set ι).MapsTo pat C := fun l hl => mem_image_of_mem pat hl
    calc
      _ = ∑ c' ∈ C, (fiber c').card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _ ∈ C, (fiber c).card := sum_le_sum maxFiber
      _ = C.card * (fiber c).card := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        calc
          _ ≤ Fintype.card (Fin 2 → AxisCode m) := card_le_univ C
          _ = 16 * m^6 := by rw [Fintype.card_fun, Fintype.card_fin, axisCode_card]; ring
  let B (i : Fin 4) := (fiber c).image (fun l => f l i)
  have fiberI {l : ι} (h : l ∈ fiber c) : l ∈ I := (mem_filter.mp h).1
  have inT (i : Fin 4) : B i ⊆ T := by
    intro p hpi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hpi
    exact (edges l (fiberI hl)).1 ((hf l (fiberI hl)).2.1 i)
  have sep (l : ι) (hl : l ∈ I) (k : Fin 2) : Function.Injective (label l k) :=
    fun i j eq => (hf l hl).1 (distinct l hl k ((hf l hl).2.1 i) ((hf l hl).2.1 j) eq)
  refine ⟨B, inT, ?_, ?_, ?_⟩
  · intro p h
    obtain ⟨l, hl, rfl⟩ := mem_image.mp h
    exact (hf l (fiberI hl)).2.2
  · intro i j hij k
    have forward (i j : Fin 4) (lt : label r k i < label r k j) :
        ∀ p ∈ B i, ∀ q ∈ B j, p k < q k := by
      intro p hp q hq
      have pT := inT i hp
      have qT := inT j hq
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
      have codeEq {s : ι} (hs : s ∈ fiber c) : axisCode (label r k) = axisCode (label s k) :=
        congrFun (hrc.trans (mem_filter.mp hs).2.symm) k
      exact ordered k _ pT _ qT (cross_lt (codeEq hs) (codeEq ht) (sep t (fiberI ht) k) lt)
    exact (lt_or_gt_of_ne ((sep r hr k).ne hij)).imp (forward i j) (forward j i)
  · apply count.trans
    apply Nat.mul_le_mul_left _ (card_le_card ?_)
    intro l hl
    refine mem_filter.mpr ⟨fiberI hl, ?_⟩
    intro i
    exact ⟨f l i, mem_inter.mpr ⟨(hf l (fiberI hl)).2.1 i, mem_image_of_mem _ hl⟩⟩

/-- Simultaneous two-coordinate separation with a marked first part. The estimate
holds without a population threshold or any bound on coordinate multiplicities. -/
theorem marked_rectangles {ι : Type*} (I : Finset ι) (edge : ι → Finset ℝ²)
    (T U : Finset ℝ²) (ε : ℝ) (hε : 0 < ε)
    (density : ε * (T.card : ℝ)^2 ≤ I.card)
    (edges : ∀ l ∈ I, edge l ⊆ T ∧ (edge l).card = 4 ∧ (edge l ∩ U).Nonempty)
    (coord : ∀ l ∈ I, ∀ k : Fin 2, Set.InjOn (fun p : ℝ² => p k) (edge l))
    (linear : ∀ l ∈ I, ∀ t ∈ I, ∀ p ∈ edge l, ∀ q ∈ edge l, p ≠ q →
      p ∈ edge t → q ∈ edge t → l = t) :
    ∃ B : Fin 4 → Finset ℝ², (∀ i, B i ⊆ T) ∧ B 0 ⊆ U ∧
      (∀ i j, i ≠ j → ∀ k : Fin 2,
        (∀ p ∈ B i, ∀ q ∈ B j, p k < q k) ∨ (∀ p ∈ B j, ∀ q ∈ B i, p k < q k)) ∧
      ε^7 / (48 * (3+ε)^6) * (T.card : ℝ)^2 ≤
        (I.filter (fun l => ∀ i, (edge l ∩ B i).Nonempty)).card := by
  classical
  let m : ℕ := ⌈3/ε⌉₊
  have hmR : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity : 0 < 3/ε) (Nat.le_ceil _)
  have hm : 0 < m := by exact_mod_cast hmR
  have lo : 3 ≤ (m : ℝ)*ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hi : (m : ℝ)*ε ≤ 3+ε := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3/ε)).le hε.le
    rwa [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at h
  choose g gcap mono collisions using
    (fun k : Fin 2 => quantile_blocks T (fun p : ℝ² => p k) hm)
  let bin (k : Fin 2) (p : ℝ²) : Fin m := ⟨g k p % m, Nat.mod_lt _ hm⟩
  have val (k : Fin 2) (p : ℝ²) (hp : p ∈ T) : (bin k p).val = g k p :=
    Nat.mod_eq_of_lt (gcap k p hp)
  have ordered (k : Fin 2) (p : ℝ²) (hp : p ∈ T) (q : ℝ²) (hq : q ∈ T)
      (hlt : bin k p < bin k q) : p k < q k := by
    by_contra! hle
    have hlt' : g k p < g k q := by simpa only [Fin.lt_def, val k p hp, val k q hq] using hlt
    exact hlt'.not_ge (mono k q p hle)
  have cap (k : Fin 2) (q : ℝ²) (hq : q ∈ T) :
      (T.filter fun p => p k < q k ∧ bin k p = bin k q).card ≤ T.card / m := by
    apply le_trans _ (collisions k q hq)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, hlt, eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, hlt, (val k p hp).symm.trans ((congrArg Fin.val eq).trans (val k q hq))⟩
  obtain ⟨J, subJ, removed, distinct⟩ := prune_collisions I edge T bin (T.card / m)
    (fun e he => (edges e he).1) coord linear cap
  let b := T.card * (T.card / m)
  have small : (b : ℝ) ≤ (T.card : ℝ)^2/m := by
    apply (le_div_iff₀ hmR).mpr
    exact_mod_cast (show b*m ≤ T.card^2 by
      dsimp [b]
      rw [Nat.mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  have frac : 2 / (m : ℝ) ≤ 2*ε/3 := by
    apply (div_le_div_iff₀ hmR (by norm_num)).mpr
    linarith
  have lost : 2*(b : ℝ) ≤ (2*ε/3) * (T.card : ℝ)^2 := calc
    _ ≤ 2*((T.card : ℝ)^2/m) := by linarith
    _ = (2/(m : ℝ))*(T.card : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right frac (sq_nonneg _)
  have remain : ε/3 * (T.card : ℝ)^2 ≤ J.card := by
    have hrem : (I.card : ℝ) ≤ J.card + 2*(b : ℝ) := by
      exact_mod_cast (show I.card ≤ J.card + 2*b by simpa [b, Nat.mul_assoc] using removed)
    linarith
  obtain ⟨B, subsets, marked, sep, size⟩ := patternBoxesCompressed J edge T U bin
    (fun e he => edges e (subJ he)) ordered distinct
  let F (l : ι) := ∀ i, (edge l ∩ B i).Nonempty
  have count : (J.card : ℝ) ≤ (16*(m : ℝ)^6)*(I.filter F).card := by
    exact_mod_cast size.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter F subJ)))
  have raw : ε / (48*(m : ℝ)^6) * (T.card : ℝ)^2 ≤ (I.filter F).card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [remain.trans count]
  have scale : ε^7/(48*(3+ε)^6) ≤ ε/(48*(m : ℝ)^6) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have bound := pow_le_pow_left₀ (by positivity) hi 6
    calc
      ε^7 * (48*(m : ℝ)^6) = (48*ε) * ((m : ℝ)*ε)^6 := by ring
      _ ≤ (48*ε) * (3+ε)^6 := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = _ := by ring
  exact ⟨B, subsets, marked, sep, (mul_le_mul_of_nonneg_right scale (sq_nonneg _)).trans raw⟩

end MarkedRectangles

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R1.H1 := by
  intro ε hε
  refine ⟨ε^7/(48*(3+ε)^6), by positivity, 0, ?_⟩
  intro ι I edge T U _ density edges coord linear
  exact MarkedRectangles.marked_rectangles I edge T U ε hε density edges coord linear
