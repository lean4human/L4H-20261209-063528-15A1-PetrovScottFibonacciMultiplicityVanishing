import Target


/-!
Helper lemmas for List indexing
-/

private lemma getElem!_eq_get {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    xs[i]! = xs[i] := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private lemma getElem!_eq_zero {xs : List ℕ} {i : ℕ} (hi : xs.length ≤ i) :
    xs[i]! = 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

private lemma getElem!_append_left {xs ys : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys)[i]! = xs[i]! := by
  rw [getElem!_eq_get (by simp; omega), getElem!_eq_get hi, List.getElem_append_left hi]

private lemma getElem!_append_right {xs ys : List ℕ} {i : ℕ} (hi : xs.length ≤ i) :
    (xs ++ ys)[i]! = ys[i - xs.length]! := by
  by_cases hlt : i < (xs ++ ys).length
  · have hlt2 : i - xs.length < ys.length := by simp at hlt; omega
    rw [getElem!_eq_get hlt, getElem!_eq_get hlt2, List.getElem_append_right hi]
  · have hge2 : ys.length ≤ i - xs.length := by simp at hlt; omega
    rw [getElem!_eq_zero (by omega), getElem!_eq_zero hge2]

private lemma length_flatMap_pair (q : ℕ) (f : ℕ → ℕ × ℕ) :
    ((List.range q).flatMap (fun j => [(f j).1, (f j).2])).length = 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
    simp; omega

private lemma sum_flatMap_pair (q : ℕ) (f : ℕ → ℕ × ℕ) :
    ((List.range q).flatMap (fun j => [(f j).1, (f j).2])).sum =
      ((List.range q).map (fun j => (f j).1 + (f j).2)).sum := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.sum_append, ih,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    simp only [List.sum_cons, List.sum_nil, add_zero]

/-!
Part 1: Explicit rainbow noncrossing partition for every composition
-/

/-- Construct a Finpartition of Finset.univ from any block-ID function. -/
private noncomputable def mkFinpartition {n : ℕ} (f : Fin n → ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := (Finset.univ.image f).image (fun c => Finset.univ.filter (fun i => f i = c))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hst
    rcases Finset.mem_image.mp hs with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨c₂, _, rfl⟩
    have hne : c₁ ≠ c₂ := fun h => hst (by rw [h])
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 : f x = c₁ := (Finset.mem_filter.mp hx₁).2
    have h2 : f x = c₂ := (Finset.mem_filter.mp hx₂).2
    exact hne (h1.symm.trans h2)
  sup_parts := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_sup, id_eq]
    refine ⟨Finset.univ.filter (fun i => f i = f x), ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨c, hc, hEq⟩
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    have hx : x ∈ Finset.univ.filter (fun i => f i = f x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    rw [hEq] at hx
    exact Finset.notMem_empty x hx

private lemma arc_mkFinpartition {n : ℕ} (f : Fin n → ℕ) (a b : Fin n) :
    Arc (mkFinpartition f) a b ↔
      a < b ∧ f a = f b ∧ ∀ c : Fin n, f c = f a → ¬ (a < c ∧ c < b) := by
  constructor
  · rintro ⟨hab, blk, hblk, ha, hb, hno⟩
    rcases Finset.mem_image.mp hblk with ⟨c, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    refine ⟨hab, ha.trans hb.symm, fun x hx => hno x ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.trans ha⟩
  · rintro ⟨hab, hfab, hno⟩
    refine ⟨hab, Finset.univ.filter (fun i => f i = f a), ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hfab.symm⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hno x hx

/-- Cumulative left positions: sum of L[2*r]! for r < j. -/
private def rLpos (L : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => rLpos L j + L[2 * j]!

/-- Opener position of block j (for j < L.length / 2). -/
private def rOpener (L : List ℕ) (j : ℕ) : ℕ :=
  rLpos L (j + 1) - 1

/-- End of the center singletons. -/
private def rMidEnd (L : List ℕ) : ℕ :=
  let m := L.length
  let p := m / 2
  rLpos L p + if m % 2 = 1 then L[2 * p]! else 0

/-- Right-side suffix sum of odd-indexed parts from j to p - 1. -/
private def rRsum (L : List ℕ) (j : ℕ) : ℕ :=
  let p := L.length / 2
  ((List.range (p - j)).map (fun r => L[2 * (j + r) + 1]!)).sum

/-- Right position boundary for block j. -/
private def rRpos (L : List ℕ) (j : ℕ) : ℕ :=
  rMidEnd L + rRsum L j

private lemma getElem_bang_pos {L : List ℕ} (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x)
    {i : ℕ} (hi : i < L.length) : 0 < L[i]! := by
  rw [getElem!_eq_get hi]
  exact hpos (List.getElem_mem hi)

private lemma rLpos_mono (L : List ℕ) {i j : ℕ} (hij : i ≤ j) : rLpos L i ≤ rLpos L j := by
  induction hij with
  | refl => exact le_refl _
  | @step k _ ih => exact le_trans ih (Nat.le_add_right _ _)

private lemma rLpos_strictMono {L : List ℕ} (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x)
    {i j : ℕ} (hij : i < j) (hj : j ≤ L.length / 2) : rLpos L i < rLpos L j := by
  have h1 : rLpos L i < rLpos L (i + 1) := by
    simp only [rLpos]
    have hlt : 2 * i < L.length := by omega
    have hp := getElem_bang_pos hpos hlt
    omega
  exact lt_of_lt_of_le h1 (rLpos_mono L hij)

private lemma rOpener_bounds {L : List ℕ} (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x)
    {j : ℕ} (hj : j < L.length / 2) :
    rLpos L j ≤ rOpener L j ∧ rOpener L j + 1 = rLpos L (j + 1) := by
  have hlt : 2 * j < L.length := by omega
  have hp := getElem_bang_pos hpos hlt
  simp only [rOpener, rLpos]
  omega

private lemma rRsum_self (L : List ℕ) : rRsum L (L.length / 2) = 0 := by
  simp [rRsum]

private lemma rRsum_step (L : List ℕ) {j : ℕ} (hj : j < L.length / 2) :
    rRsum L j = L[2 * j + 1]! + rRsum L (j + 1) := by
  simp only [rRsum]
  have hsub : L.length / 2 - j = (L.length / 2 - (j + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [add_zero]
  congr 1
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  congr 1
  omega

private lemma rRpos_step (L : List ℕ) {j : ℕ} (hj : j < L.length / 2) :
    rRpos L j = rRpos L (j + 1) + L[2 * j + 1]! := by
  simp only [rRpos, rRsum_step L hj]
  omega

private lemma rRpos_anti (L : List ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L.length / 2) :
    rRpos L j ≤ rRpos L i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    by_cases h : i ≤ k
    · have hk : k < L.length / 2 := by omega
      have hstep := rRpos_step L hk
      have hih := ih h (by omega)
      omega
    · have : i = k + 1 := by omega
      subst this; exact le_refl _

private lemma rRpos_strictAnti {L : List ℕ} (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x)
    {i j : ℕ} (hij : i < j) (hj : j ≤ L.length / 2) :
    rRpos L j < rRpos L i := by
  have hi : i < L.length / 2 := by omega
  have hstep := rRpos_step L hi
  have hle := rRpos_anti L (show i + 1 ≤ j by omega) hj
  have hp := getElem_bang_pos hpos (by omega : 2 * i + 1 < L.length)
  omega

private lemma list_sum_even_odd (L : List ℕ) :
    rLpos L (L.length / 2) + (if L.length % 2 = 1 then L[2 * (L.length / 2)]! else 0) +
      rRsum L 0 = L.sum := by
  have hmain : ∀ k : ℕ, k ≤ L.length / 2 →
      rLpos L k + ((List.range k).map (fun r => L[2 * r + 1]!)).sum =
      (L.take (2 * k)).sum := by
    intro k hk
    induction k with
    | zero => simp [rLpos]
    | succ k ih =>
      have hk' : k ≤ L.length / 2 := by omega
      have hih := ih hk'
      rw [rLpos, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      have h2k : 2 * k < L.length := by omega
      have h2k1 : 2 * k + 1 < L.length := by omega
      have htake1 : L.take (2 * (k + 1)) = L.take (2 * k + 1) ++ [L[2 * k + 1]] := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        exact List.take_succ_eq_append_getElem h2k1
      have htake0 : L.take (2 * k + 1) = L.take (2 * k) ++ [L[2 * k]] :=
        List.take_succ_eq_append_getElem h2k
      rw [htake1, htake0, List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton]
      rw [getElem!_eq_get h2k, getElem!_eq_get h2k1]
      omega
  have hp := hmain (L.length / 2) (le_refl _)
  have hr0 : rRsum L 0 = ((List.range (L.length / 2)).map (fun r => L[2 * r + 1]!)).sum := by
    simp [rRsum]
  rw [hr0]
  by_cases hmod : L.length % 2 = 1
  · simp only [hmod, ↓reduceIte]
    have hlt : 2 * (L.length / 2) < L.length := by omega
    have hlen : 2 * (L.length / 2) + 1 = L.length := by omega
    have htake : L.take (2 * (L.length / 2) + 1) =
        L.take (2 * (L.length / 2)) ++ [L[2 * (L.length / 2)]] :=
      List.take_succ_eq_append_getElem hlt
    rw [hlen, List.take_length] at htake
    rw [getElem!_eq_get hlt]
    have hsum : L.sum = (L.take (2 * (L.length / 2))).sum + L[2 * (L.length / 2)] := by
      have := congrArg List.sum htake
      rw [List.sum_append, List.sum_singleton] at this
      exact this
    omega
  · simp only [hmod, ↓reduceIte, add_zero]
    have hlen : 2 * (L.length / 2) = L.length := by omega
    rw [hlen, List.take_length] at hp
    exact hp

private lemma rRpos_zero (L : List ℕ) : rRpos L 0 = L.sum := by
  simp only [rRpos, rMidEnd]
  exact list_sum_even_odd L

private lemma rLpos_le_rRpos_mid (L : List ℕ) :
    rLpos L (L.length / 2) ≤ rRpos L (L.length / 2) := by
  simp [rRpos, rMidEnd, rRsum]

private lemma rMidEnd_eq_rRpos (L : List ℕ) :
    rMidEnd L = rRpos L (L.length / 2) := by
  simp [rRpos, rRsum]

/-- Block membership predicate for block j < L.length / 2. -/
private def inRainbowBlock (L : List ℕ) (j i : ℕ) : Prop :=
  i = rOpener L j ∨ (rRpos L (j + 1) ≤ i ∧ i < rRpos L j)

private lemma inRainbowBlock_unique {L : List ℕ} (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x)
    {j₁ j₂ i : ℕ} (hj₁ : j₁ < L.length / 2) (hj₂ : j₂ < L.length / 2)
    (h₁ : inRainbowBlock L j₁ i) (h₂ : inRainbowBlock L j₂ i) : j₁ = j₂ := by
  by_contra hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this hj₂ hj₁ h₂ h₁ (Ne.symm hne) (by omega)
  have ho₁ := rOpener_bounds hpos hj₁
  have ho₂ := rOpener_bounds hpos hj₂
  have hL12 := rLpos_mono L (show j₁ + 1 ≤ j₂ by omega)
  have hL2p := rLpos_mono L (show j₂ + 1 ≤ L.length / 2 by omega)
  have hMid := rLpos_le_rRpos_mid L
  have hRp2 := rRpos_anti L (show j₂ + 1 ≤ L.length / 2 by omega) (le_refl _)
  have hR22 := rRpos_strictAnti hpos (show j₂ < j₂ + 1 by omega) (by omega)
  have hR21 := rRpos_anti L (show j₁ + 1 ≤ j₂ by omega) (by omega)
  rcases h₁ with rfl | ⟨h1a, h1b⟩ <;> rcases h₂ with h2 | ⟨h2a, h2b⟩ <;> omega

/-- Block ID function for the rainbow partition. -/
private noncomputable def rainbowId (L : List ℕ) (i : ℕ) : ℕ :=
  @dite _ (∃ j, j < L.length / 2 ∧ inRainbowBlock L j i) (Classical.propDecidable _)
    (fun h => Classical.choose h)
    (fun _ => L.length / 2 + i)

private lemma rainbowId_eq_of_mem {L : List ℕ} (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x)
    {j i : ℕ} (hj : j < L.length / 2) (hi : inRainbowBlock L j i) :
    rainbowId L i = j := by
  have hex : ∃ k, k < L.length / 2 ∧ inRainbowBlock L k i := ⟨j, hj, hi⟩
  unfold rainbowId
  simp only [hex, ↓reduceDIte]
  have hch := Classical.choose_spec hex
  exact inRainbowBlock_unique hpos hch.1 hj hch.2 hi

private lemma rainbowId_eq_of_not_mem (L : List ℕ) {i : ℕ}
    (h : ¬ ∃ j, j < L.length / 2 ∧ inRainbowBlock L j i) :
    rainbowId L i = L.length / 2 + i := by
  unfold rainbowId
  simp only [h, ↓reduceDIte]

private lemma rainbowId_eq_iff {L : List ℕ} (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x)
    (a b : ℕ) (hab : a < b) :
    rainbowId L a = rainbowId L b ↔
      ∃ j, j < L.length / 2 ∧ inRainbowBlock L j a ∧ inRainbowBlock L j b := by
  constructor
  · intro heq
    by_cases ha : ∃ j, j < L.length / 2 ∧ inRainbowBlock L j a
    · rcases ha with ⟨j, hj, hja⟩
      rw [rainbowId_eq_of_mem hpos hj hja] at heq
      by_cases hb : ∃ k, k < L.length / 2 ∧ inRainbowBlock L k b
      · rcases hb with ⟨k, hk, hkb⟩
        rw [rainbowId_eq_of_mem hpos hk hkb] at heq
        subst heq
        exact ⟨j, hj, hja, hkb⟩
      · rw [rainbowId_eq_of_not_mem L hb] at heq; omega
    · rw [rainbowId_eq_of_not_mem L ha] at heq
      by_cases hb : ∃ k, k < L.length / 2 ∧ inRainbowBlock L k b
      · rcases hb with ⟨k, hk, hkb⟩
        rw [rainbowId_eq_of_mem hpos hk hkb] at heq; omega
      · rw [rainbowId_eq_of_not_mem L hb] at heq; omega
  · rintro ⟨j, hj, hja, hjb⟩
    rw [rainbowId_eq_of_mem hpos hj hja, rainbowId_eq_of_mem hpos hj hjb]

/-- The explicit rainbow Finpartition for a list L summing to n. -/
private noncomputable def rainbowPi (n : ℕ) (L : List ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  mkFinpartition (fun i : Fin n => rainbowId L i.val)

private lemma rRpos_succ_lt {n : ℕ} {L : List ℕ}
    (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x) (hsum : L.sum = n) {j : ℕ} (hj : j < L.length / 2) :
    rRpos L (j + 1) < n := by
  have hR0 := rRpos_anti L (Nat.zero_le j) (by omega)
  rw [rRpos_zero, hsum] at hR0
  have hstep := rRpos_step L hj
  have hp1 := getElem_bang_pos hpos (by omega : 2 * j + 1 < L.length)
  omega

private lemma rOpener_lt {n : ℕ} {L : List ℕ}
    (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x) (hsum : L.sum = n) {j : ℕ} (hj : j < L.length / 2) :
    rOpener L j < n := by
  have ho := rOpener_bounds hpos hj
  have hLp := rLpos_mono L (show j + 1 ≤ L.length / 2 by omega)
  have hMid := rLpos_le_rRpos_mid L
  have hRp := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
  have hlt := rRpos_succ_lt hpos hsum hj
  omega

private lemma arc_rainbowPi_iff {n : ℕ} {L : List ℕ}
    (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x) (hsum : L.sum = n) (a b : Fin n) :
    Arc (rainbowPi n L) a b ↔
      ∃ j, j < L.length / 2 ∧
        ((a.val = rOpener L j ∧ b.val = rRpos L (j + 1)) ∨
         (rRpos L (j + 1) ≤ a.val ∧ a.val + 1 = b.val ∧ b.val < rRpos L j)) := by
  rw [rainbowPi, arc_mkFinpartition]
  constructor
  · rintro ⟨hab, hEq, hno⟩
    have hlt : a.val < b.val := hab
    rcases (rainbowId_eq_iff hpos a.val b.val hlt).mp hEq with ⟨j, hj, hja, hjb⟩
    have hfa : rainbowId L a.val = j := rainbowId_eq_of_mem hpos hj hja
    refine ⟨j, hj, ?_⟩
    have ho := rOpener_bounds hpos hj
    have hLp := rLpos_mono L (show j + 1 ≤ L.length / 2 by omega)
    have hMid := rLpos_le_rRpos_mid L
    have hRp := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
    rcases hja with ha_op | ⟨ha1, ha2⟩
    · rcases hjb with hb_op | ⟨hb1, hb2⟩
      · omega
      · left
        refine ⟨ha_op, ?_⟩
        by_contra hne
        have hlt_b : rRpos L (j + 1) < b.val := by omega
        let c : Fin n := ⟨rRpos L (j + 1), rRpos_succ_lt hpos hsum hj⟩
        have hfc : rainbowId L c.val = rainbowId L a.val := by
          rw [hfa]
          apply rainbowId_eq_of_mem hpos hj
          right
          have hstep := rRpos_step L hj
          have hp1 := getElem_bang_pos hpos (by omega : 2 * j + 1 < L.length)
          exact ⟨le_refl _, by dsimp [c]; omega⟩
        exact hno c hfc ⟨show a.val < c.val by dsimp [c]; omega,
          show c.val < b.val by dsimp [c]; omega⟩
    · rcases hjb with hb_op | ⟨hb1, hb2⟩
      · omega
      · right
        refine ⟨ha1, ?_, hb2⟩
        by_contra hne
        have hlt_b : a.val + 1 < b.val := by omega
        let c : Fin n := ⟨a.val + 1, by omega⟩
        have hfc : rainbowId L c.val = rainbowId L a.val := by
          rw [hfa]
          apply rainbowId_eq_of_mem hpos hj
          right
          exact ⟨by dsimp [c]; omega, by dsimp [c]; omega⟩
        exact hno c hfc ⟨show a.val < c.val by dsimp [c]; omega,
          show c.val < b.val by dsimp [c]; omega⟩
  · rintro ⟨j, hj, ⟨ha, hb⟩ | ⟨ha1, hab1, hb2⟩⟩
    · have ho := rOpener_bounds hpos hj
      have hLp := rLpos_mono L (show j + 1 ≤ L.length / 2 by omega)
      have hMid := rLpos_le_rRpos_mid L
      have hRp := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
      have hstep := rRpos_step L hj
      have hp1 := getElem_bang_pos hpos (by omega : 2 * j + 1 < L.length)
      have hja : inRainbowBlock L j a.val := Or.inl ha
      have hjb : inRainbowBlock L j b.val := Or.inr ⟨by omega, by omega⟩
      refine ⟨show a.val < b.val by omega, ?_, ?_⟩
      · rw [rainbowId_eq_of_mem hpos hj hja, rainbowId_eq_of_mem hpos hj hjb]
      · intro c hfc ⟨hac, hcb⟩
        have hlt_ac : a.val < c.val := hac
        rcases (rainbowId_eq_iff hpos a.val c.val hlt_ac).mp hfc.symm with ⟨j', hj', hja', hjc'⟩
        have hjj : j' = j := inRainbowBlock_unique hpos hj' hj hja' hja
        subst hjj
        rcases hjc' with hc_op | ⟨hc1, _⟩ <;> omega
    · have hja : inRainbowBlock L j a.val := Or.inr ⟨ha1, by omega⟩
      have hjb : inRainbowBlock L j b.val := Or.inr ⟨by omega, hb2⟩
      refine ⟨show a.val < b.val by omega, ?_, ?_⟩
      · rw [rainbowId_eq_of_mem hpos hj hja, rainbowId_eq_of_mem hpos hj hjb]
      · intro c _ ⟨hac, hcb⟩
        have : a.val < c.val := hac
        have : c.val < b.val := hcb
        omega

private lemma rainbowPi_isNoncrossing {n : ℕ} {L : List ℕ}
    (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x) (hsum : L.sum = n) :
    IsNoncrossing (rainbowPi n L) := by
  intro a b c d hab hcd ⟨hac, hcb, hbd⟩
  rw [arc_rainbowPi_iff hpos hsum] at hab hcd
  rcases hab with ⟨j₁, hj₁, ⟨ha1, hb1⟩ | ⟨_, hab1, _⟩⟩
  · rcases hcd with ⟨j₂, hj₂, ⟨hc2, hd2⟩ | ⟨_, hcd1, _⟩⟩
    · have hac' : a.val < c.val := hac
      have hcb' : c.val < b.val := hcb
      have hbd' : b.val < d.val := hbd
      by_cases h12 : j₁ < j₂
      · have hR := rRpos_anti L (show j₁ + 1 ≤ j₂ + 1 by omega) (by omega)
        omega
      · by_cases h21 : j₂ < j₁
        · have ho₁ := rOpener_bounds hpos hj₁
          have ho₂ := rOpener_bounds hpos hj₂
          have hL := rLpos_mono L (show j₂ + 1 ≤ j₁ by omega)
          omega
        · have : j₁ = j₂ := by omega
          subst this
          omega
    · have hcb' : c.val < b.val := hcb
      have hbd' : b.val < d.val := hbd
      omega
  · have hac' : a.val < c.val := hac
    have hcb' : c.val < b.val := hcb
    omega

private lemma rOpener_injOn {L : List ℕ} (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x)
    {t : ℕ} (ht : t ≤ L.length / 2) :
    Set.InjOn (fun j => rOpener L j) (Finset.range t : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ hEq
  dsimp only at hEq
  simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have ho₁ := rOpener_bounds hpos (show j₁ < L.length / 2 by omega)
  have ho₂ := rOpener_bounds hpos (show j₂ < L.length / 2 by omega)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := rLpos_strictMono hpos (show j₁ + 1 < j₂ + 1 by omega) (by omega)
    omega
  · have := rLpos_strictMono hpos (show j₂ + 1 < j₁ + 1 by omega) (by omega)
    omega

/-- Characterize Gamma (rainbowPi n L) i for left elements. -/
private lemma gamma_set_left {n : ℕ} {L : List ℕ}
    (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x) (hsum : L.sum = n) (i : Fin n)
    (t : ℕ) (ht : t < L.length / 2)
    (hlo : rLpos L t ≤ i.val) (hhi : i.val < rLpos L (t + 1)) :
    (Gamma (rainbowPi n L) i).card = t ∧ ¬ ∃ a : Fin n, Arc (rainbowPi n L) a i := by
  have hLp : rLpos L (t + 1) ≤ rLpos L (L.length / 2) := rLpos_mono L (by omega)
  have hMid := rLpos_le_rRpos_mid L
  have hno_pred : ¬ ∃ a : Fin n, Arc (rainbowPi n L) a i := by
    rintro ⟨a, ha⟩
    rw [arc_rainbowPi_iff hpos hsum] at ha
    rcases ha with ⟨j, hj, ⟨_, hb⟩ | ⟨ha1, hab1, _⟩⟩
    · have := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
      omega
    · have := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
      omega
  refine ⟨?_, hno_pred⟩
  have hbij : (Gamma (rainbowPi n L) i).image Fin.val =
      (Finset.range t).image (fun j => rOpener L j) := by
    ext x
    simp only [Finset.mem_image, Gamma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ⟨b, hab, hai, _⟩, rfl⟩
      rw [arc_rainbowPi_iff hpos hsum] at hab
      rcases hab with ⟨j, hj, ⟨ha_op, _⟩ | ⟨ha1, _, _⟩⟩
      · have hlt_jt : j < t := by
          by_contra hge
          have ho := rOpener_bounds hpos hj
          have h1 := rLpos_mono L (show t + 1 ≤ j + 1 by omega)
          have : a.val < i.val := hai
          omega
        exact ⟨j, hlt_jt, ha_op.symm⟩
      · have := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
        have : a.val < i.val := hai
        omega
    · rintro ⟨j, hjt, rfl⟩
      have hj : j < L.length / 2 := by omega
      have ho := rOpener_bounds hpos hj
      have h1 := rLpos_mono L (show j + 1 ≤ t by omega)
      have hRp := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
      refine ⟨⟨rOpener L j, rOpener_lt hpos hsum hj⟩,
        ⟨⟨rRpos L (j + 1), rRpos_succ_lt hpos hsum hj⟩, ?_, ?_, ?_⟩, rfl⟩
      · rw [arc_rainbowPi_iff hpos hsum]
        exact ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
      · show rOpener L j < i.val; omega
      · show i.val ≤ rRpos L (j + 1); omega
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij,
    Finset.card_image_of_injOn (rOpener_injOn hpos (by omega)), Finset.card_range]

/-- Characterize Gamma (rainbowPi n L) i for center elements. -/
private lemma gamma_set_center {n : ℕ} {L : List ℕ}
    (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x) (hsum : L.sum = n) (i : Fin n)
    (hlo : rLpos L (L.length / 2) ≤ i.val) (hhi : i.val < rMidEnd L) :
    (Gamma (rainbowPi n L) i).card = L.length / 2 ∧ ¬ ∃ a : Fin n, Arc (rainbowPi n L) a i := by
  have hMid := rMidEnd_eq_rRpos L
  have hno_pred : ¬ ∃ a : Fin n, Arc (rainbowPi n L) a i := by
    rintro ⟨a, ha⟩
    rw [arc_rainbowPi_iff hpos hsum] at ha
    rcases ha with ⟨j, hj, ⟨_, hb⟩ | ⟨ha1, _, _⟩⟩
    · have := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
      omega
    · have := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
      omega
  refine ⟨?_, hno_pred⟩
  have hbij : (Gamma (rainbowPi n L) i).image Fin.val =
      (Finset.range (L.length / 2)).image (fun j => rOpener L j) := by
    ext x
    simp only [Finset.mem_image, Gamma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ⟨b, hab, hai, _⟩, rfl⟩
      rw [arc_rainbowPi_iff hpos hsum] at hab
      rcases hab with ⟨j, hj, ⟨ha_op, _⟩ | ⟨ha1, _, _⟩⟩
      · exact ⟨j, hj, ha_op.symm⟩
      · have := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
        have : a.val < i.val := hai
        omega
    · rintro ⟨j, hj, rfl⟩
      have ho := rOpener_bounds hpos hj
      have h1 := rLpos_mono L (show j + 1 ≤ L.length / 2 by omega)
      have hRp := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
      refine ⟨⟨rOpener L j, rOpener_lt hpos hsum hj⟩,
        ⟨⟨rRpos L (j + 1), rRpos_succ_lt hpos hsum hj⟩, ?_, ?_, ?_⟩, rfl⟩
      · rw [arc_rainbowPi_iff hpos hsum]
        exact ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
      · show rOpener L j < i.val; omega
      · show i.val ≤ rRpos L (j + 1); omega
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij,
    Finset.card_image_of_injOn (rOpener_injOn hpos (le_refl _)), Finset.card_range]

/-- Characterize Gamma and gamma for right elements. -/
private lemma gamma_set_right {n : ℕ} {L : List ℕ}
    (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x) (hsum : L.sum = n) (i : Fin n)
    (t : ℕ) (ht : t < L.length / 2)
    (hlo : rRpos L (t + 1) ≤ i.val) (hhi : i.val < rRpos L t) :
    (Gamma (rainbowPi n L) i).card = t + 1 ∧
      (∃ a : Fin n, Arc (rainbowPi n L) a i) ∧
      gamma (rainbowPi n L) i = t + 1 := by
  classical
  have hMid := rLpos_le_rRpos_mid L
  have hRtp : rRpos L (L.length / 2) ≤ rRpos L (t + 1) := rRpos_anti L (by omega) (le_refl _)
  by_cases heq : i.val = rRpos L (t + 1)
  · have hot := rOpener_bounds hpos ht
    have hLtp := rLpos_mono L (show t + 1 ≤ L.length / 2 by omega)
    have hpred : Arc (rainbowPi n L) ⟨rOpener L t, rOpener_lt hpos hsum ht⟩ i := by
      rw [arc_rainbowPi_iff hpos hsum]
      exact ⟨t, ht, Or.inl ⟨rfl, heq⟩⟩
    have hbij : (Gamma (rainbowPi n L) i).image Fin.val =
        (Finset.range (t + 1)).image (fun j => rOpener L j) := by
      ext x
      simp only [Finset.mem_image, Gamma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨a, ⟨b, hab, hai, hib⟩, rfl⟩
        rw [arc_rainbowPi_iff hpos hsum] at hab
        rcases hab with ⟨j, hj, ⟨ha_op, hb_r⟩ | ⟨ha1, hab1, hb2⟩⟩
        · have hjt : j ≤ t := by
            by_contra hgt
            have hR := rRpos_strictAnti hpos (show t + 1 < j + 1 by omega) (by omega)
            have : i.val ≤ b.val := hib
            omega
          exact ⟨j, by omega, ha_op.symm⟩
        · have : a.val < i.val := hai
          have : i.val ≤ b.val := hib
          have : b.val = i.val := by omega
          have hjt : j = t := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := rRpos_anti L (show j + 1 ≤ t by omega) (by omega)
              have := rRpos_strictAnti hpos (show t < t + 1 by omega) (by omega)
              omega
            · have := rRpos_anti L (show t + 1 ≤ j by omega) (by omega)
              omega
          subst hjt
          omega
      · rintro ⟨j, hjt, rfl⟩
        have hj : j < L.length / 2 := by omega
        have ho := rOpener_bounds hpos hj
        have h1 := rLpos_mono L (show j + 1 ≤ L.length / 2 by omega)
        have hRj := rRpos_anti L (show j + 1 ≤ t + 1 by omega) (by omega)
        refine ⟨⟨rOpener L j, rOpener_lt hpos hsum hj⟩,
          ⟨⟨rRpos L (j + 1), rRpos_succ_lt hpos hsum hj⟩, ?_, ?_, ?_⟩, rfl⟩
        · rw [arc_rainbowPi_iff hpos hsum]
          exact ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
        · show rOpener L j < i.val; omega
        · show i.val ≤ rRpos L (j + 1); omega
    have hcard : (Gamma (rainbowPi n L) i).card = t + 1 := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij,
        Finset.card_image_of_injOn (rOpener_injOn hpos (by omega)), Finset.card_range]
    have hgam : gamma (rainbowPi n L) i = t + 1 := by
      rw [gamma]
      have hfilt : (Gamma (rainbowPi n L) i).filter
          (fun a => ∃ b : Fin n, Arc (rainbowPi n L) b i ∧ a ≤ b) = Gamma (rainbowPi n L) i := by
        rw [Finset.filter_eq_self]
        intro a ha
        refine ⟨⟨rOpener L t, rOpener_lt hpos hsum ht⟩, hpred, ?_⟩
        have hmem : a.val ∈ (Gamma (rainbowPi n L) i).image Fin.val := Finset.mem_image_of_mem _ ha
        rw [hbij] at hmem
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
        simp only [Finset.mem_range] at hj
        have hoj := rOpener_bounds hpos (show j < L.length / 2 by omega)
        have hL := rLpos_mono L (show j + 1 ≤ t + 1 by omega)
        show a.val ≤ rOpener L t
        omega
      rw [hfilt, hcard]
    exact ⟨hcard, ⟨_, hpred⟩, hgam⟩
  · have hlt_lo : rRpos L (t + 1) < i.val := by omega
    have hpred : Arc (rainbowPi n L) ⟨i.val - 1, by omega⟩ i := by
      rw [arc_rainbowPi_iff hpos hsum]
      exact ⟨t, ht, Or.inr ⟨by dsimp; omega, by dsimp; omega, hhi⟩⟩
    have hbij : (Gamma (rainbowPi n L) i).image Fin.val =
        insert (i.val - 1) ((Finset.range t).image (fun j => rOpener L j)) := by
      ext x
      simp only [Finset.mem_image, Gamma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨a, ⟨b, hab, hai, hib⟩, rfl⟩
        rw [arc_rainbowPi_iff hpos hsum] at hab
        rcases hab with ⟨j, hj, ⟨ha_op, hb_r⟩ | ⟨ha1, hab1, hb2⟩⟩
        · right
          have hjt : j < t := by
            by_contra hge
            have hR := rRpos_anti L (show t + 1 ≤ j + 1 by omega) (by omega)
            have : i.val ≤ b.val := hib
            omega
          exact ⟨j, hjt, ha_op.symm⟩
        · left
          have : a.val < i.val := hai
          have : i.val ≤ b.val := hib
          omega
      · rintro (rfl | ⟨j, hjt, rfl⟩)
        · exact ⟨⟨i.val - 1, by omega⟩, ⟨i, hpred, by show i.val - 1 < i.val; omega, le_refl _⟩, rfl⟩
        · have hj : j < L.length / 2 := by omega
          have ho := rOpener_bounds hpos hj
          have h1 := rLpos_mono L (show j + 1 ≤ L.length / 2 by omega)
          have hRj := rRpos_anti L (show j + 1 ≤ t by omega) (by omega)
          refine ⟨⟨rOpener L j, rOpener_lt hpos hsum hj⟩,
            ⟨⟨rRpos L (j + 1), rRpos_succ_lt hpos hsum hj⟩, ?_, ?_, ?_⟩, rfl⟩
          · rw [arc_rainbowPi_iff hpos hsum]
            exact ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
          · show rOpener L j < i.val; omega
          · show i.val ≤ rRpos L (j + 1); omega
    have hnotmem : i.val - 1 ∉ (Finset.range t).image (fun j => rOpener L j) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
      simp only [Finset.mem_range] at hj
      have ho := rOpener_bounds hpos (show j < L.length / 2 by omega)
      have h1 := rLpos_mono L (show j + 1 ≤ L.length / 2 by omega)
      omega
    have hcard : (Gamma (rainbowPi n L) i).card = t + 1 := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij,
        Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injOn (rOpener_injOn hpos (by omega)), Finset.card_range]
    have hgam : gamma (rainbowPi n L) i = t + 1 := by
      rw [gamma]
      have hfilt : (Gamma (rainbowPi n L) i).filter
          (fun a => ∃ b : Fin n, Arc (rainbowPi n L) b i ∧ a ≤ b) = Gamma (rainbowPi n L) i := by
        rw [Finset.filter_eq_self]
        intro a ha
        refine ⟨⟨i.val - 1, by omega⟩, hpred, ?_⟩
        have hmem : a.val ∈ (Gamma (rainbowPi n L) i).image Fin.val := Finset.mem_image_of_mem _ ha
        rw [hbij] at hmem
        rcases Finset.mem_insert.mp hmem with hEq | hmem'
        · show a.val ≤ i.val - 1; omega
        · rcases Finset.mem_image.mp hmem' with ⟨j, hj, hEq⟩
          simp only [Finset.mem_range] at hj
          have hoj := rOpener_bounds hpos (show j < L.length / 2 by omega)
          have hL := rLpos_mono L (show j + 1 ≤ L.length / 2 by omega)
          show a.val ≤ i.val - 1; omega
      rw [hfilt, hcard]
    exact ⟨hcard, ⟨_, hpred⟩, hgam⟩

/-- Every Fin n index falls into one of the three rainbow regions. -/
private lemma fin_region_trichotomy {n : ℕ} {L : List ℕ} (hsum : L.sum = n) (i : Fin n) :
    (∃ t, t < L.length / 2 ∧ rLpos L t ≤ i.val ∧ i.val < rLpos L (t + 1)) ∨
    (rLpos L (L.length / 2) ≤ i.val ∧ i.val < rMidEnd L) ∨
    (∃ t, t < L.length / 2 ∧ rRpos L (t + 1) ≤ i.val ∧ i.val < rRpos L t) := by
  have hlt_n : i.val < rRpos L 0 := by
    rw [rRpos_zero, hsum]; exact i.isLt
  by_cases h1 : i.val < rLpos L (L.length / 2)
  · left
    have hex : ∀ m : ℕ, i.val < rLpos L m → ∃ t, t < m ∧ rLpos L t ≤ i.val ∧ i.val < rLpos L (t + 1) := by
      intro m hm
      induction m with
      | zero => simp [rLpos] at hm
      | succ m ih =>
        by_cases hlt : i.val < rLpos L m
        · rcases ih hlt with ⟨t, ht, hlo, hhi⟩
          exact ⟨t, by omega, hlo, hhi⟩
        · exact ⟨m, by omega, by omega, hm⟩
    exact hex (L.length / 2) h1
  · by_cases h2 : i.val < rMidEnd L
    · right; left; exact ⟨by omega, h2⟩
    · right; right
      have hMid := rMidEnd_eq_rRpos L
      have hex : ∀ m : ℕ, m ≤ L.length / 2 → rRpos L m ≤ i.val →
          ∃ t, t < m ∧ rRpos L (t + 1) ≤ i.val ∧ i.val < rRpos L t := by
        intro m hm hge
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hge' : rRpos L m ≤ i.val
          · rcases ih (by omega) hge' with ⟨t, ht, hlo, hhi⟩
            exact ⟨t, by omega, hlo, hhi⟩
          · exact ⟨m, by omega, hge, by omega⟩
      exact hex (L.length / 2) (le_refl _) (by omega)

/-- Cardinality of a sub-interval [a, b) inside Fin n. -/
private lemma card_fin_Ico {n a b : ℕ} (hbn : b ≤ n) :
    (Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b)).image Fin.val =
      Finset.Ico a b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · rintro ⟨hax, hxb⟩; exact ⟨⟨x, by omega⟩, ⟨hax, hxb⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]

private lemma flatMap_pair_getElem! (q : ℕ) (f : ℕ → ℕ × ℕ) (idx : ℕ) (hidx : idx < 2 * q) :
    ((List.range q).flatMap (fun j => [(f j).1, (f j).2]))[idx]! =
    if idx % 2 = 0 then (f (idx / 2)).1 else (f (idx / 2)).2 := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlenq := length_flatMap_pair q f
    by_cases hlt : idx < 2 * q
    · rw [getElem!_append_left (by omega)]
      exact ih hlt
    · rw [getElem!_append_right (by omega), hlenq]
      have hcases : idx = 2 * q ∨ idx = 2 * q + 1 := by omega
      rcases hcases with rfl | rfl
      · have h0 : 2 * q - 2 * q = 0 := by omega
        have hm : (2 * q) % 2 = 0 := by omega
        have hd : (2 * q) / 2 = q := by omega
        rw [h0, hm, hd]; simp
      · have h1 : 2 * q + 1 - 2 * q = 1 := by omega
        have hm : (2 * q + 1) % 2 ≠ 0 := by omega
        have hd : (2 * q + 1) / 2 = q := by omega
        rw [h1, if_neg hm, hd]; simp

private lemma rainbowPi_z {n : ℕ} (hn : 1 ≤ n) {L : List ℕ}
    (hpos : ∀ {x : ℕ}, x ∈ L → 0 < x) (hsum : L.sum = n) :
    z (rainbowPi n L) = L := by
  classical
  have hm_pos : 0 < L.length := by
    by_contra h0
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL; simp at hsum; omega
  have hle_p : ∀ i : Fin n, (Gamma (rainbowPi n L) i).card ≤ L.length / 2 := by
    intro i
    rcases fin_region_trichotomy hsum i with ⟨t, ht, hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨t, ht, hlo, hhi⟩
    · rw [(gamma_set_left hpos hsum i t ht hlo hhi).1]; omega
    · rw [(gamma_set_center hpos hsum i hlo hhi).1]
    · rw [(gamma_set_right hpos hsum i t ht hlo hhi).1]; omega
  have hpeak : peak (rainbowPi n L) = L.length / 2 := by
    apply le_antisymm
    · exact Finset.sup_le (fun i _ => hle_p i)
    · by_cases hp0 : L.length / 2 = 0
      · omega
      · have htp : L.length / 2 - 1 < L.length / 2 := by omega
        have htp1 : L.length / 2 - 1 + 1 = L.length / 2 := by omega
        have hstep := rRpos_step L htp
        rw [htp1] at hstep
        have hpos1 := getElem_bang_pos hpos (by omega : 2 * (L.length / 2 - 1) + 1 < L.length)
        have hR0 := rRpos_anti L (Nat.zero_le (L.length / 2 - 1)) (by omega)
        rw [rRpos_zero, hsum] at hR0
        let i0 : Fin n := ⟨rRpos L (L.length / 2), by omega⟩
        have hgr := (gamma_set_right hpos hsum i0 (L.length / 2 - 1) htp
          (by dsimp [i0]; rw [htp1]) (by dsimp [i0]; omega)).1
        have hle := Finset.le_sup (f := fun i : Fin n => (Gamma (rainbowPi n L) i).card)
          (Finset.mem_univ i0)
        change (Gamma (rainbowPi n L) i0).card ≤ peak (rainbowPi n L) at hle
        omega
  have hell0 : ell (rainbowPi n L) 0 = L[0]! := by
    rw [ell]
    by_cases hp0 : L.length / 2 = 0
    · have hm1 : L.length = 1 := by omega
      have hL0n : L[0]! = n := by
        cases hL : L with
        | nil => rw [hL] at hm1; simp at hm1
        | cons x xs =>
          cases xs with
          | nil => rw [hL] at hsum; simp at hsum ⊢; exact hsum
          | cons _ _ => rw [hL] at hm1; simp at hm1
      have hfilt : Finset.univ.filter (fun i : Fin n => (Gamma (rainbowPi n L) i).card = 0) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro i _
        have := hle_p i; omega
      rw [hfilt, Finset.card_univ, Fintype.card_fin, hL0n]
    · have h0p : 0 < L.length / 2 := by omega
      have hfilt : Finset.univ.filter (fun i : Fin n => (Gamma (rainbowPi n L) i).card = 0) =
          Finset.univ.filter (fun i : Fin n => rLpos L 0 ≤ i.val ∧ i.val < rLpos L 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hcard
          rcases fin_region_trichotomy hsum i with ⟨t, ht, hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨t, ht, hlo, hhi⟩
          · rw [(gamma_set_left hpos hsum i t ht hlo hhi).1] at hcard
            subst hcard; exact ⟨hlo, hhi⟩
          · rw [(gamma_set_center hpos hsum i hlo hhi).1] at hcard; omega
          · rw [(gamma_set_right hpos hsum i t ht hlo hhi).1] at hcard; omega
        · rintro ⟨hlo, hhi⟩
          exact (gamma_set_left hpos hsum i 0 h0p hlo hhi).1
      have hL1n : rLpos L 1 ≤ n := by
        have h1 := rLpos_mono L (show 1 ≤ L.length / 2 by omega)
        have hMid := rLpos_le_rRpos_mid L
        have hR0 := rRpos_anti L (Nat.zero_le (L.length / 2)) (le_refl _)
        rw [rRpos_zero, hsum] at hR0
        omega
      rw [hfilt, card_fin_Ico hL1n]
      simp [rLpos]
  have hg : ∀ j, j < L.length / 2 → g (rainbowPi n L) (j + 1) = L[2 * j + 1]! := by
    intro j hj
    rw [g]
    have hfilt : Finset.univ.filter (fun i : Fin n =>
        (∃ a : Fin n, Arc (rainbowPi n L) a i) ∧ gamma (rainbowPi n L) i = j + 1) =
        Finset.univ.filter (fun i : Fin n => rRpos L (j + 1) ≤ i.val ∧ i.val < rRpos L j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpred, hgam⟩
        rcases fin_region_trichotomy hsum i with ⟨t, ht, hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨t, ht, hlo, hhi⟩
        · exact absurd hpred (gamma_set_left hpos hsum i t ht hlo hhi).2
        · exact absurd hpred (gamma_set_center hpos hsum i hlo hhi).2
        · rw [(gamma_set_right hpos hsum i t ht hlo hhi).2.2] at hgam
          have : t = j := by omega
          subst this; exact ⟨hlo, hhi⟩
      · rintro ⟨hlo, hhi⟩
        exact (gamma_set_right hpos hsum i j hj hlo hhi).2
    have hstep := rRpos_step L hj
    have hR0 := rRpos_anti L (Nat.zero_le j) (by omega)
    rw [rRpos_zero, hsum] at hR0
    rw [hfilt, card_fin_Ico hR0]
    omega
  have hell_mid : ∀ j, j + 1 < L.length / 2 →
      ell (rainbowPi n L) (j + 1) = L[2 * j + 1]! + L[2 * (j + 1)]! := by
    intro j hj1
    have hj : j < L.length / 2 := by omega
    rw [ell]
    set S1 := Finset.univ.filter (fun i : Fin n => rLpos L (j + 1) ≤ i.val ∧ i.val < rLpos L (j + 2))
    set S2 := Finset.univ.filter (fun i : Fin n => rRpos L (j + 1) ≤ i.val ∧ i.val < rRpos L j)
    have hfilt : Finset.univ.filter (fun i : Fin n => (Gamma (rainbowPi n L) i).card = j + 1) = S1 ∪ S2 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
      constructor
      · intro hcard
        rcases fin_region_trichotomy hsum i with ⟨t, ht, hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨t, ht, hlo, hhi⟩
        · rw [(gamma_set_left hpos hsum i t ht hlo hhi).1] at hcard
          subst hcard; left; exact ⟨hlo, hhi⟩
        · rw [(gamma_set_center hpos hsum i hlo hhi).1] at hcard; omega
        · rw [(gamma_set_right hpos hsum i t ht hlo hhi).1] at hcard
          have : t = j := by omega
          subst this; right; exact ⟨hlo, hhi⟩
      · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
        · exact (gamma_set_left hpos hsum i (j + 1) hj1 hlo hhi).1
        · exact (gamma_set_right hpos hsum i j hj hlo hhi).1
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S2] at hi1 hi2
      have h1 := rLpos_mono L (show j + 2 ≤ L.length / 2 by omega)
      have hMid := rLpos_le_rRpos_mid L
      have hRp := rRpos_anti L (show j + 1 ≤ L.length / 2 by omega) (le_refl _)
      omega
    have hR0 := rRpos_anti L (Nat.zero_le j) (by omega)
    rw [rRpos_zero, hsum] at hR0
    have hstep := rRpos_step L hj
    have hL2n : rLpos L (j + 2) ≤ n := by
      have h1 := rLpos_mono L (show j + 2 ≤ L.length / 2 by omega)
      have hMid := rLpos_le_rRpos_mid L
      have hRp := rRpos_anti L (Nat.zero_le (L.length / 2)) (le_refl _)
      rw [rRpos_zero, hsum] at hRp
      omega
    rw [hfilt, Finset.card_union_of_disjoint hdisj]
    have hc1 : S1.card = L[2 * (j + 1)]! := by
      rw [card_fin_Ico hL2n]
      simp [rLpos]
    have hc2 : S2.card = L[2 * j + 1]! := by
      rw [card_fin_Ico hR0]
      omega
    rw [hc1, hc2]; omega
  have hell_top : L.length / 2 > 0 →
      ell (rainbowPi n L) (L.length / 2) =
        L[2 * (L.length / 2 - 1) + 1]! + (if L.length % 2 = 1 then L[2 * (L.length / 2)]! else 0) := by
    intro hp0
    rw [ell]
    set S1 := Finset.univ.filter (fun i : Fin n => rLpos L (L.length / 2) ≤ i.val ∧ i.val < rMidEnd L)
    set S2 := Finset.univ.filter (fun i : Fin n => rRpos L (L.length / 2) ≤ i.val ∧ i.val < rRpos L (L.length / 2 - 1))
    have htp1 : L.length / 2 - 1 + 1 = L.length / 2 := by omega
    have hfilt : Finset.univ.filter (fun i : Fin n => (Gamma (rainbowPi n L) i).card = L.length / 2) = S1 ∪ S2 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
      constructor
      · intro hcard
        rcases fin_region_trichotomy hsum i with ⟨t, ht, hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨t, ht, hlo, hhi⟩
        · rw [(gamma_set_left hpos hsum i t ht hlo hhi).1] at hcard; omega
        · left; exact ⟨hlo, hhi⟩
        · rw [(gamma_set_right hpos hsum i t ht hlo hhi).1] at hcard
          have : t = L.length / 2 - 1 := by omega
          subst this
          rw [htp1] at hlo
          right; exact ⟨hlo, hhi⟩
      · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
        · exact (gamma_set_center hpos hsum i hlo hhi).1
        · have h := (gamma_set_right hpos hsum i (L.length / 2 - 1) (by omega) (by rw [htp1]; exact hlo) hhi).1
          omega
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S2] at hi1 hi2
      have hMid := rMidEnd_eq_rRpos L
      omega
    have hMid_le_n : rMidEnd L ≤ n := by
      have hMid := rMidEnd_eq_rRpos L
      have hR0 := rRpos_anti L (Nat.zero_le (L.length / 2)) (le_refl _)
      rw [rRpos_zero, hsum] at hR0
      omega
    have hR0 := rRpos_anti L (Nat.zero_le (L.length / 2 - 1)) (by omega)
    rw [rRpos_zero, hsum] at hR0
    have hstep := rRpos_step L (show L.length / 2 - 1 < L.length / 2 by omega)
    rw [htp1] at hstep
    rw [hfilt, Finset.card_union_of_disjoint hdisj]
    have hc1 : S1.card = (if L.length % 2 = 1 then L[2 * (L.length / 2)]! else 0) := by
      rw [card_fin_Ico hMid_le_n]
      simp [rMidEnd]
    have hc2 : S2.card = L[2 * (L.length / 2 - 1) + 1]! := by
      rw [card_fin_Ico hR0]
      omega
    rw [hc1, hc2]; omega
  rw [z, hpeak]
  by_cases hp0 : L.length / 2 = 0
  · have hm1 : L.length = 1 := by omega
    have hg0 : g (rainbowPi n L) 0 = 0 := by
      rw [g]
      have hfilt : Finset.univ.filter (fun i : Fin n =>
          (∃ a : Fin n, Arc (rainbowPi n L) a i) ∧ gamma (rainbowPi n L) i = 0) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hpred, _⟩
        rcases fin_region_trichotomy hsum i with ⟨t, ht, _, _⟩ | ⟨hlo, hhi⟩ | ⟨t, ht, _, _⟩
        · omega
        · exact (gamma_set_center hpos hsum i hlo hhi).2 hpred
        · omega
      rw [hfilt, Finset.card_empty]
    have hne : ell (rainbowPi n L) 0 ≠ g (rainbowPi n L) 0 := by
      rw [hell0, hg0]
      have := getElem_bang_pos hpos (by omega : 0 < L.length)
      omega
    simp only [hp0, List.range_zero, List.flatMap_nil]
    rw [if_neg hne, hell0]
    cases hL : L with
    | nil => rw [hL] at hm1; simp at hm1
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons _ _ => rw [hL] at hm1; simp at hm1
  · have hflat : (List.range (L.length / 2)).flatMap (fun j =>
        [g (rainbowPi n L) (j + 1), ell (rainbowPi n L) (j + 1) - g (rainbowPi n L) (j + 1)]) =
        (List.range (L.length / 2)).flatMap (fun j =>
          [L[2 * j + 1]!, if j + 1 < L.length / 2 then L[2 * (j + 1)]!
            else if L.length % 2 = 1 then L[2 * (L.length / 2)]! else 0]) := by
      apply List.flatMap_congr
      intro j hj
      rw [List.mem_range] at hj
      rw [hg j hj]
      by_cases hj1 : j + 1 < L.length / 2
      · simp only [hj1, ↓reduceIte, hell_mid j hj1, List.cons.injEq, true_and, and_true]
        omega
      · have hjp : j = L.length / 2 - 1 := by omega
        have hjp1 : j + 1 = L.length / 2 := by omega
        simp only [hj1, ↓reduceIte, List.cons.injEq, true_and, and_true]
        rw [hjp1, hell_top (by omega), ← hjp]
        omega
    have hzs_len : (ell (rainbowPi n L) 0 :: (List.range (L.length / 2)).flatMap (fun j =>
        [g (rainbowPi n L) (j + 1), ell (rainbowPi n L) (j + 1) - g (rainbowPi n L) (j + 1)])).length =
        2 * (L.length / 2) + 1 := by
      rw [List.length_cons,
        length_flatMap_pair (L.length / 2) (fun j =>
          (g (rainbowPi n L) (j + 1), ell (rainbowPi n L) (j + 1) - g (rainbowPi n L) (j + 1)))]
    have hflat_get : ∀ t, t < 2 * (L.length / 2) →
        ((List.range (L.length / 2)).flatMap (fun j =>
          [L[2 * j + 1]!, if j + 1 < L.length / 2 then L[2 * (j + 1)]!
            else if L.length % 2 = 1 then L[2 * (L.length / 2)]! else 0]))[t]! =
        if t % 2 = 0 then L[t + 1]!
        else if t + 1 < 2 * (L.length / 2) then L[t + 1]!
        else if L.length % 2 = 1 then L[2 * (L.length / 2)]! else 0 := by
      intro t ht
      have h := flatMap_pair_getElem! (L.length / 2)
        (fun j => (L[2 * j + 1]!, if j + 1 < L.length / 2 then L[2 * (j + 1)]!
          else if L.length % 2 = 1 then L[2 * (L.length / 2)]! else 0)) t ht
      rw [h]
      by_cases hev : t % 2 = 0
      · simp only [hev, ↓reduceIte]; congr 1; omega
      · simp only [hev, ↓reduceIte]
        by_cases hlt2 : t / 2 + 1 < L.length / 2
        · have hlt3 : t + 1 < 2 * (L.length / 2) := by omega
          simp only [hlt2, hlt3, ↓reduceIte]; congr 1; omega
        · have hge3 : ¬ t + 1 < 2 * (L.length / 2) := by omega
          simp only [hlt2, hge3, ↓reduceIte]
    have hcond : ell (rainbowPi n L) (L.length / 2) = g (rainbowPi n L) (L.length / 2) ↔
        L.length % 2 = 0 := by
      have hgp : g (rainbowPi n L) (L.length / 2) = L[2 * (L.length / 2 - 1) + 1]! := by
        have := hg (L.length / 2 - 1) (by omega)
        rwa [show L.length / 2 - 1 + 1 = L.length / 2 by omega] at this
      rw [hell_top (by omega), hgp]
      by_cases hmod : L.length % 2 = 1
      · simp only [hmod, ↓reduceIte]
        have hp2 := getElem_bang_pos hpos (by omega : 2 * (L.length / 2) < L.length)
        omega
      · simp only [hmod, ↓reduceIte, add_zero]
        have h0 : L.length % 2 = 0 := by omega
        simp [h0]
    by_cases hmod : L.length % 2 = 0
    · have heq_pg : ell (rainbowPi n L) (L.length / 2) = g (rainbowPi n L) (L.length / 2) := hcond.mpr hmod
      rw [if_pos heq_pg]
      apply List.ext_getElem
      · rw [List.length_dropLast, hzs_len]; omega
      · intro i hi1 hi2
        have hi_lt : i < 2 * (L.length / 2) := by omega
        have hdl : ∀ (xs : List ℕ) (i : ℕ), i < xs.length - 1 → xs.dropLast[i]! = xs[i]! := by
          intro xs i hi
          rw [List.dropLast_eq_take, getElem!_eq_get (by simp; omega),
            getElem!_eq_get (by omega), List.getElem_take]
        rw [← getElem!_eq_get hi1, hdl _ i (by rw [hzs_len]; omega), hflat]
        cases i with
        | zero =>
          simp only [List.getElem!_cons_zero, hell0]
          exact getElem!_eq_get hi2
        | succ t =>
          simp only [List.getElem!_cons_succ]
          rw [hflat_get t (by omega)]
          have hlt2p : t + 1 < 2 * (L.length / 2) := by omega
          have hbang : L[t + 1]! = L[t + 1] := getElem!_eq_get hi2
          split_ifs <;> exact hbang
    · have hne_pg : ell (rainbowPi n L) (L.length / 2) ≠ g (rainbowPi n L) (L.length / 2) :=
        fun h => hmod (hcond.mp h)
      rw [if_neg hne_pg]
      apply List.ext_getElem
      · rw [hzs_len]; omega
      · intro i hi1 hi2
        rw [← getElem!_eq_get hi1, hflat]
        cases i with
        | zero =>
          simp only [List.getElem!_cons_zero, hell0]
          exact getElem!_eq_get hi2
        | succ t =>
          simp only [List.getElem!_cons_succ]
          rw [hflat_get t (by omega)]
          have hmod1 : L.length % 2 = 1 := by omega
          have hbang : L[t + 1]! = L[t + 1] := getElem!_eq_get hi2
          by_cases hev : t % 2 = 0
          · simp only [hev, ↓reduceIte]; exact hbang
          · simp only [hev, ↓reduceIte]
            by_cases hlt2p : t + 1 < 2 * (L.length / 2)
            · simp only [hlt2p, ↓reduceIte]; exact hbang
            · simp only [hlt2p, hmod1, ↓reduceIte]
              have : 2 * (L.length / 2) = t + 1 := by omega
              rw [this]; exact hbang

private lemma multiplicity_pos_of_composition {n : ℕ} (hn : 1 ≤ n) (k : Composition n) :
    0 < multiplicity n k.blocks := by
  classical
  rcases k with ⟨L, hpos, hsum⟩
  rw [multiplicity, Finset.card_pos]
  exact ⟨rainbowPi n L, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, rainbowPi_isNoncrossing hpos hsum, rainbowPi_z hn hpos hsum⟩⟩

private lemma matrixEntry_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (u v : List ℕ) :
    matrixEntry n u v = 0 ↔
      ¬ ∃ k : Composition n, u = Fib (splitA k.blocks) ∧ v = Fib (splitB k.blocks) := by
  rw [matrixEntry]
  split_ifs with h
  · constructor
    · intro h0
      have hp := multiplicity_pos_of_composition hn (Classical.choose h)
      omega
    · intro hno; exact absurd h hno
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-!
Part 2: oneRuns, Fib, splitA, splitB
-/

private lemma oneRuns_ne_nil (w : List ℕ) : oneRuns w ≠ [] := by
  induction w with
  | nil => simp [oneRuns]
  | cons a rest ih =>
    match a with
    | 2 => simp [oneRuns]
    | 0 => simp [oneRuns]
    | 1 => simp [oneRuns]
    | n + 3 => simp [oneRuns]

private lemma oneRuns_length (w : List ℕ) : (oneRuns w).length = w.count 2 + 1 := by
  induction w with
  | nil => simp [oneRuns]
  | cons a rest ih =>
    match a with
    | 2 => simp [oneRuns, ih]
    | 0 =>
      simp only [oneRuns, List.count_cons, beq_iff_eq, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte,
        add_zero, List.length_cons, List.length_tail]
      have hpos : 0 < (oneRuns rest).length := List.length_pos_iff.mpr (oneRuns_ne_nil rest)
      omega
    | 1 =>
      simp only [oneRuns, List.count_cons, beq_iff_eq, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte,
        add_zero, List.length_cons, List.length_tail]
      have hpos : 0 < (oneRuns rest).length := List.length_pos_iff.mpr (oneRuns_ne_nil rest)
      omega
    | n + 3 =>
      simp only [oneRuns, List.count_cons, beq_iff_eq, show n + 3 ≠ 2 by omega, ↓reduceIte,
        add_zero, List.length_cons, List.length_tail]
      have hpos : 0 < (oneRuns rest).length := List.length_pos_iff.mpr (oneRuns_ne_nil rest)
      omega

private lemma oneRuns_replicate_one (a : ℕ) : oneRuns (List.replicate a 1) = [a] := by
  induction a with
  | zero => simp [oneRuns]
  | succ a ih =>
    simp [List.replicate_succ, oneRuns, ih]

private lemma oneRuns_replicate_one_append_two (a : ℕ) (w : List ℕ) :
    oneRuns (List.replicate a 1 ++ 2 :: w) = a :: oneRuns w := by
  induction a with
  | zero => simp [oneRuns]
  | succ a ih =>
    simp [List.replicate_succ, oneRuns, ih]

private lemma oneRuns_rep_flatMap (a m : ℕ) (f : ℕ → ℕ) :
    oneRuns (List.replicate a 1 ++ (List.range m).flatMap (fun j => [2] ++ List.replicate (f j) 1)) =
      a :: (List.range m).map f := by
  induction m generalizing a f with
  | zero => simp [oneRuns_replicate_one]
  | succ m ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.singleton_append, List.cons_append,
      oneRuns_replicate_one_append_two, List.map_cons]
    congr 1
    rw [List.flatMap_map, List.map_map]
    exact ih (f 0) (fun j => f (j + 1))

private lemma oneRuns_sum_add (w : List ℕ) (hw : ∀ a ∈ w, a = 1 ∨ a = 2) :
    (oneRuns w).sum + 2 * w.count 2 = w.sum := by
  induction w with
  | nil => simp [oneRuns]
  | cons a rest ih =>
    have hrest : ∀ x ∈ rest, x = 1 ∨ x = 2 := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hih := ih hrest
    rcases hw a List.mem_cons_self with rfl | rfl
    · simp only [oneRuns, List.count_cons, beq_iff_eq, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte,
        add_zero, List.sum_cons]
      cases h : oneRuns rest with
      | nil => exact absurd h (oneRuns_ne_nil rest)
      | cons r rs =>
        rw [h] at hih
        simp only [List.headD_cons, List.tail_cons, List.sum_cons] at hih ⊢
        omega
    · simp only [oneRuns, List.count_cons, beq_iff_eq, ↓reduceIte, List.sum_cons]
      omega

private lemma eq_of_oneRuns_eq {u v : List ℕ}
    (hu : ∀ a ∈ u, a = 1 ∨ a = 2) (hv : ∀ a ∈ v, a = 1 ∨ a = 2)
    (heq : oneRuns u = oneRuns v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      rcases hv b List.mem_cons_self with rfl | rfl
      · simp only [oneRuns] at heq
        cases h : oneRuns bs with
        | nil => exact absurd h (oneRuns_ne_nil bs)
        | cons r rs => rw [h] at heq; simp at heq
      · simp only [oneRuns, List.cons.injEq] at heq
        exact absurd heq.2.symm (oneRuns_ne_nil bs)
  | cons a as ih =>
    rcases hu a List.mem_cons_self with rfl | rfl
    · cases v with
      | nil =>
        simp only [oneRuns] at heq
        cases h : oneRuns as with
        | nil => exact absurd h (oneRuns_ne_nil as)
        | cons r rs => rw [h] at heq; simp at heq
      | cons b bs =>
        rcases hv b List.mem_cons_self with rfl | rfl
        · congr 1
          apply ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
            (fun x hx => hv x (List.mem_cons_of_mem _ hx))
          simp only [oneRuns] at heq
          cases ha : oneRuns as with
          | nil => exact absurd ha (oneRuns_ne_nil as)
          | cons r₁ rs₁ =>
            cases hb : oneRuns bs with
            | nil => exact absurd hb (oneRuns_ne_nil bs)
            | cons r₂ rs₂ =>
              rw [ha, hb] at heq
              simp only [List.headD_cons, List.tail_cons, List.cons.injEq] at heq
              exact congrArg₂ List.cons (by omega) heq.2
        · simp only [oneRuns] at heq
          cases ha : oneRuns as with
          | nil => exact absurd ha (oneRuns_ne_nil as)
          | cons r₁ rs₁ => rw [ha] at heq; simp at heq
    · cases v with
      | nil =>
        simp only [oneRuns, List.cons.injEq] at heq
        exact absurd heq.2 (oneRuns_ne_nil as)
      | cons b bs =>
        rcases hv b List.mem_cons_self with rfl | rfl
        · simp only [oneRuns] at heq
          cases hb : oneRuns bs with
          | nil => exact absurd hb (oneRuns_ne_nil bs)
          | cons r₂ rs₂ => rw [hb] at heq; simp at heq
        · simp only [oneRuns, List.cons.injEq] at heq
          congr 1
          exact ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
            (fun x hx => hv x (List.mem_cons_of_mem _ hx)) heq.2

private lemma Fib_mem (c : List ℕ) : ∀ a ∈ Fib c, a = 1 ∨ a = 2 := by
  intro a ha
  unfold Fib at ha
  split_ifs at ha
  · left; exact (List.mem_replicate.mp ha).2
  · rw [List.mem_append] at ha
    rcases ha with h1 | h2
    · left; exact (List.mem_replicate.mp h1).2
    · rw [List.mem_flatMap] at h2
      rcases h2 with ⟨j, _, hj⟩
      rw [List.mem_append] at hj
      rcases hj with h2a | h2b
      · right; exact List.mem_singleton.mp h2a
      · left; exact (List.mem_replicate.mp h2b).2

private lemma oneRuns_Fib_len_gt_one {c : List ℕ} (hc : 1 < c.length) :
    oneRuns (Fib c) =
      (c[0]! - 1) :: (List.range (c.length - 1)).map
        (fun j => c[j + 1]! - if j + 2 = c.length then 1 else 2) := by
  unfold Fib
  have hnot : ¬ c.length ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  have hhead : c.headD 0 = c[0]! := by
    cases c with
    | nil => simp at hc
    | cons x xs => simp
  rw [hhead]
  exact oneRuns_rep_flatMap (c[0]! - 1) (c.length - 1)
    (fun j => c[j + 1]! - if j + 2 = c.length then 1 else 2)

private lemma oneRuns_Fib_len_one {c : List ℕ} (hc : c.length = 1) :
    oneRuns (Fib c) = [c[0]!] := by
  unfold Fib
  have hle : c.length ≤ 1 := by omega
  simp only [hle, ↓reduceIte]
  have hhead : c.headD 0 = c[0]! := by
    cases c with
    | nil => simp at hc
    | cons x xs => simp
  rw [hhead, oneRuns_replicate_one]

private lemma oneRuns_Fib_three_part (a : ℕ) (f : ℕ → ℕ) (b : ℕ) (p : ℕ) (hp : 2 ≤ p) :
    oneRuns (Fib ([a + 1] ++ (List.range (p - 1)).map (fun r => f r + 2) ++ [b + 1])) =
      a :: (List.range (p - 1)).map f ++ [b] := by
  set c := [a + 1] ++ (List.range (p - 1)).map (fun r => f r + 2) ++ [b + 1]
  have hclen : c.length = p + 1 := by simp [c]; omega
  rw [oneRuns_Fib_len_gt_one (by omega)]
  have hc0 : c[0]! = a + 1 := by simp [c]
  rw [hc0, Nat.add_sub_cancel, hclen, Nat.add_sub_cancel]
  rw [List.cons_append]
  congr 1
  rw [show p = (p - 1) + 1 by omega, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have hne : j + 2 ≠ p - 1 + 1 + 1 := by omega
    rw [if_neg hne]
    have hcj : c[j + 1]! = f j + 2 := by
      simp only [c, List.append_assoc, List.singleton_append, List.getElem!_cons_succ]
      rw [getElem!_append_left (by simp; omega)]
      rw [getElem!_eq_get (by simp; omega)]
      simp
    rw [hcj]; omega
  · congr 1
    have heq : p - 1 + 2 = p - 1 + 1 + 1 := by omega
    rw [if_pos heq]
    have hcp : c[p - 1 + 1]! = b + 1 := by
      simp only [c]
      rw [getElem!_append_right (by simp)]
      have hlen1 : ([a + 1] ++ (List.range (p - 1)).map (fun r => f r + 2)).length = p - 1 + 1 := by
        simp
      rw [hlen1, Nat.sub_self]; rfl
    rw [hcp]; omega

private lemma list_eq_three_part (xs : List ℕ) (p : ℕ) (hp : 2 ≤ p) (hlen : xs.length = p + 1) :
    xs = xs[0]! :: (List.range (p - 1)).map (fun r => xs[r + 1]!) ++ [xs[p]!] := by
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro i hi1 hi2
    rw [← getElem!_eq_get hi1, ← getElem!_eq_get hi2]
    cases i with
    | zero => simp
    | succ j =>
      rw [List.cons_append, List.getElem!_cons_succ]
      by_cases hj : j < p - 1
      · have hjlen : j < ((List.range (p - 1)).map (fun r => xs[r + 1]!)).length := by simp [hj]
        rw [getElem!_append_left hjlen, getElem!_eq_get hjlen, List.getElem_map, List.getElem_range]
      · have hjeq : j = p - 1 := by omega
        subst hjeq
        rw [getElem!_append_right (by simp)]
        simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem!_cons_zero]
        congr 1; omega

private lemma splitA_length {k : List ℕ} (hk : 1 ≤ k.length) :
    (splitA k).length = k.length / 2 + 1 := by
  unfold splitA
  dsimp only
  by_cases h2 : k.length ≤ 2
  · simp only [h2, ↓reduceIte]; omega
  · by_cases h3 : k.length = 3
    · simp only [h2, h3, ↓reduceIte]; simp
    · simp only [h2, h3, ↓reduceIte, List.length_append, List.length_singleton,
        List.length_map, List.length_range]
      omega

private lemma splitB_length {k : List ℕ} (hk : 1 ≤ k.length) :
    (splitB k).length = k.length / 2 + 1 := by
  unfold splitB
  dsimp only
  by_cases h2 : k.length ≤ 2
  · simp only [h2, ↓reduceIte]; omega
  · by_cases h3 : k.length = 3
    · simp only [h2, h3, ↓reduceIte]; simp
    · simp only [h2, h3, ↓reduceIte, List.length_append, List.length_singleton,
        List.length_map, List.length_range]
      omega

/-- Forward direction: if k matches (u, v), then u.count 2 = v.count 2 and r_j(u) ≥ r_j(v). -/
private lemma match_implies_cond {n : ℕ} (hn : 1 ≤ n) (u v : List ℕ)
    (k : Composition n) (hu : u = Fib (splitA k.blocks)) (hv : v = Fib (splitB k.blocks)) :
    u.count 2 = v.count 2 ∧
      ∀ j, 1 ≤ j → j ≤ u.count 2 → (oneRuns v)[j]! ≤ (oneRuns u)[j]! := by
  rcases k with ⟨L, hpos, hsum⟩
  dsimp only at hu hv
  have hm : 1 ≤ L.length := by
    by_contra h0
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL; simp at hsum; omega
  have hlenA : (splitA L).length = L.length / 2 + 1 := splitA_length hm
  have hlenB : (splitB L).length = L.length / 2 + 1 := splitB_length hm
  by_cases hp0 : L.length / 2 = 0
  · have hA : oneRuns u = [(splitA L)[0]!] := by
      rw [hu]; exact oneRuns_Fib_len_one (by omega)
    have hB : oneRuns v = [(splitB L)[0]!] := by
      rw [hv]; exact oneRuns_Fib_len_one (by omega)
    have hcu : u.count 2 = 0 := by
      have := oneRuns_length u; rw [hA] at this; simp at this; omega
    have hcv : v.count 2 = 0 := by
      have := oneRuns_length v; rw [hB] at this; simp at this; omega
    exact ⟨by omega, fun j hj1 hj2 => by omega⟩
  · have hA := oneRuns_Fib_len_gt_one (c := splitA L) (by omega)
    have hB := oneRuns_Fib_len_gt_one (c := splitB L) (by omega)
    rw [← hu] at hA
    rw [← hv] at hB
    have hcu : u.count 2 = L.length / 2 := by
      have := oneRuns_length u; rw [hA] at this; simp [hlenA] at this; omega
    have hcv : v.count 2 = L.length / 2 := by
      have := oneRuns_length v; rw [hB] at this; simp [hlenB] at this; omega
    refine ⟨by omega, ?_⟩
    intro j hj1 hj2
    have hjp : j ≤ L.length / 2 := by omega
    have hgetA : (oneRuns u)[j]! = (splitA L)[j]! - if j + 1 = L.length / 2 + 1 then 1 else 2 := by
      rw [hA]
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem!_cons_succ, hlenA, Nat.add_sub_cancel]
        rw [getElem!_eq_get (by simp; omega)]
        simp
    have hgetB : (oneRuns v)[j]! = (splitB L)[j]! - if j + 1 = L.length / 2 + 1 then 1 else 2 := by
      rw [hB]
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem!_cons_succ, hlenB, Nat.add_sub_cancel]
        rw [getElem!_eq_get (by simp; omega)]
        simp
    rw [hgetA, hgetB]
    have hle : (splitB L)[j]! ≤ (splitA L)[j]! := by
      unfold splitA splitB
      dsimp only
      by_cases hm2 : L.length ≤ 2
      · simp only [hm2, ↓reduceIte]; exact le_refl _
      · by_cases hm3 : L.length = 3
        · simp only [hm2, hm3, ↓reduceIte]
          have hj_eq : j = 1 := by omega
          subst hj_eq
          simp
        · simp only [hm2, hm3, ↓reduceIte]
          by_cases hjp_lt : j < L.length / 2
          · have h1 : ([L[0]!] ++ (List.range (L.length / 2 - 1)).map (fun r => L[2 * r + 1]! + L[2 * r + 2]!) ++
                [if L.length % 2 = 0 then L[2 * (L.length / 2) - 1]!
                  else L[2 * (L.length / 2) - 1]! + L[2 * (L.length / 2)]!])[j]! =
                L[2 * (j - 1) + 1]! + L[2 * (j - 1) + 2]! := by
              rw [List.append_assoc, List.singleton_append]
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem!_cons_succ, Nat.add_sub_cancel]
                rw [getElem!_append_left (by simp; omega), getElem!_eq_get (by simp; omega)]
                simp
            have h2 : ([1 + ((List.range ((L.length + 1) / 2)).map (fun r => L[2 * r]!)).sum - L.length / 2] ++
                (List.range (L.length / 2 - 1)).map (fun r => 1 + L[2 * r + 1]!) ++
                [L[2 * (L.length / 2) - 1]!])[j]! =
                1 + L[2 * (j - 1) + 1]! := by
              rw [List.append_assoc, List.singleton_append]
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem!_cons_succ, Nat.add_sub_cancel]
                rw [getElem!_append_left (by simp; omega), getElem!_eq_get (by simp; omega)]
                simp
            rw [h1, h2]
            have hp2 := getElem_bang_pos hpos (by omega : 2 * (j - 1) + 2 < L.length)
            omega
          · have hjeq : j = L.length / 2 := by omega
            subst hjeq
            have h1 : ([L[0]!] ++ (List.range (L.length / 2 - 1)).map (fun r => L[2 * r + 1]! + L[2 * r + 2]!) ++
                [if L.length % 2 = 0 then L[2 * (L.length / 2) - 1]!
                  else L[2 * (L.length / 2) - 1]! + L[2 * (L.length / 2)]!])[L.length / 2]! =
                if L.length % 2 = 0 then L[2 * (L.length / 2) - 1]!
                else L[2 * (L.length / 2) - 1]! + L[2 * (L.length / 2)]! := by
              rw [getElem!_append_right (by simp; omega)]
              have hlen : ([L[0]!] ++ (List.range (L.length / 2 - 1)).map
                  (fun r => L[2 * r + 1]! + L[2 * r + 2]!)).length = L.length / 2 := by
                simp; omega
              rw [hlen, Nat.sub_self]; simp
            have h2 : ([1 + ((List.range ((L.length + 1) / 2)).map (fun r => L[2 * r]!)).sum - L.length / 2] ++
                (List.range (L.length / 2 - 1)).map (fun r => 1 + L[2 * r + 1]!) ++
                [L[2 * (L.length / 2) - 1]!])[L.length / 2]! =
                L[2 * (L.length / 2) - 1]! := by
              rw [getElem!_append_right (by simp; omega)]
              have hlen : ([1 + ((List.range ((L.length + 1) / 2)).map (fun r => L[2 * r]!)).sum - L.length / 2] ++
                  (List.range (L.length / 2 - 1)).map (fun r => 1 + L[2 * r + 1]!)).length = L.length / 2 := by
                simp; omega
              rw [hlen, Nat.sub_self]; simp
            rw [h1, h2]
            split_ifs <;> omega
    exact Nat.sub_le_sub_right hle _

/-- Helper: sum of a list equals sum of its getElem! values over range. -/
private lemma list_sum_eq_range (xs : List ℕ) :
    xs.sum = ((List.range xs.length).map (fun i => xs[i]!)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.sum_cons, List.map_map]
    simp only [List.getElem!_cons_zero]
    rw [ih]
    rfl

/-- Helper: split sum of a list of length p + 1 (p ≥ 2). -/
private lemma list_sum_three_part (xs : List ℕ) (p : ℕ) (hp : 2 ≤ p) (hlen : xs.length = p + 1) :
    xs.sum = xs[0]! + ((List.range (p - 1)).map (fun j => xs[j + 1]!)).sum + xs[p]! := by
  rw [list_sum_eq_range xs, hlen, List.range_succ, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  have hsplit : ((List.range p).map (fun i => xs[i]!)).sum =
      xs[0]! + ((List.range (p - 1)).map (fun j => xs[j + 1]!)).sum := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rfl
  rw [hsplit]

/-- Backward direction: construct an explicit Composition n witnessing u = Fib(splitA k) and v = Fib(splitB k). -/
private lemma cond_implies_match {n : ℕ} (hn : 1 ≤ n) (u v : List ℕ)
    (hu : YF n u) (hv : YF n v)
    (hcnt : u.count 2 = v.count 2)
    (hruns : ∀ j, 1 ≤ j → j ≤ u.count 2 → (oneRuns v)[j]! ≤ (oneRuns u)[j]!) :
    ∃ k : Composition n, u = Fib (splitA k.blocks) ∧ v = Fib (splitB k.blocks) := by
  set p := u.count 2
  set ru := oneRuns u
  set rv := oneRuns v
  have hru_len : ru.length = p + 1 := oneRuns_length u
  have hrv_len : rv.length = p + 1 := by rw [oneRuns_length v, ← hcnt]
  have hru_sum : ru.sum + 2 * p = n := by
    have := oneRuns_sum_add u hu.1; rw [hu.2] at this; exact this
  have hrv_sum : rv.sum + 2 * p = n := by
    have := oneRuns_sum_add v hv.1; rw [hv.2, ← hcnt] at this; exact this
  by_cases hp0 : p = 0
  · refine ⟨⟨[n], by intro x hx; simp at hx; omega, by simp⟩, ?_, ?_⟩
    · apply eq_of_oneRuns_eq hu.1 (Fib_mem _)
      have hA : splitA [n] = [n] := by simp [splitA]
      rw [hA, oneRuns_Fib_len_one (by simp)]
      change ru = [[n][0]!]
      cases hru : ru with
      | nil => exact absurd hru (oneRuns_ne_nil u)
      | cons x xs =>
        cases xs with
        | nil => rw [hru, hp0] at hru_sum; simp at hru_sum ⊢; exact hru_sum
        | cons _ _ => rw [hru, hp0] at hru_len; simp at hru_len
    · apply eq_of_oneRuns_eq hv.1 (Fib_mem _)
      have hB : splitB [n] = [n] := by simp [splitB]
      rw [hB, oneRuns_Fib_len_one (by simp)]
      change rv = [[n][0]!]
      cases hrv : rv with
      | nil => exact absurd hrv (oneRuns_ne_nil v)
      | cons x xs =>
        cases xs with
        | nil => rw [hrv, hp0] at hrv_sum; simp at hrv_sum ⊢; exact hrv_sum
        | cons _ _ => rw [hrv, hp0] at hrv_len; simp at hrv_len
  · by_cases hp1 : p = 1
    · have hru_eq : ru = [ru[0]!, ru[1]!] := by
        cases hru : ru with
        | nil => rw [hru, hp1] at hru_len; simp at hru_len
        | cons a rest =>
          cases rest with
          | nil => rw [hru, hp1] at hru_len; simp at hru_len
          | cons b rest2 =>
            cases rest2 with
            | nil => simp
            | cons _ _ => rw [hru, hp1] at hru_len; simp at hru_len
      have hrv_eq : rv = [rv[0]!, rv[1]!] := by
        cases hrv : rv with
        | nil => rw [hrv, hp1] at hrv_len; simp at hrv_len
        | cons a rest =>
          cases rest with
          | nil => rw [hrv, hp1] at hrv_len; simp at hrv_len
          | cons b rest2 =>
            cases rest2 with
            | nil => simp
            | cons _ _ => rw [hrv, hp1] at hrv_len; simp at hrv_len
      have hsum_u : ru[0]! + ru[1]! + 2 = n := by
        have := hru_sum; rw [hru_eq, hp1] at this
        simp only [List.sum_cons, List.sum_nil, add_zero] at this; omega
      have hsum_v : rv[0]! + rv[1]! + 2 = n := by
        have := hrv_sum; rw [hrv_eq, hp1] at this
        simp only [List.sum_cons, List.sum_nil, add_zero] at this; omega
      have hle1 : rv[1]! ≤ ru[1]! := hruns 1 (by omega) (by omega)
      by_cases heq1 : ru[1]! = rv[1]!
      · let L := [ru[0]! + 1, ru[1]! + 1]
        refine ⟨⟨L, by
          intro x hx
          simp only [L, List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl <;> omega,
          by simp only [L, List.sum_cons, List.sum_nil, add_zero]; omega⟩, ?_, ?_⟩
        · apply eq_of_oneRuns_eq hu.1 (Fib_mem _)
          have hA : splitA L = L := by simp [splitA, L]
          rw [hA, oneRuns_Fib_len_gt_one (by simp [L])]
          change ru = _; rw [hru_eq]; simp [L]
        · apply eq_of_oneRuns_eq hv.1 (Fib_mem _)
          have hB : splitB L = L := by simp [splitB, L]
          rw [hB, oneRuns_Fib_len_gt_one (by simp [L])]
          change rv = _; rw [hrv_eq]
          simp only [L, List.length_cons, List.length_nil, zero_add, Nat.reduceSub,
            List.range_one, List.map_cons, List.map_nil, List.getElem!_cons_zero,
            List.getElem!_cons_succ, ↓reduceIte, Nat.add_sub_cancel, List.cons.injEq, and_true]
          omega
      · let L := [ru[0]! + 1, rv[1]! + 1, ru[1]! - rv[1]!]
        refine ⟨⟨L, by
          intro x hx
          simp only [L, List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> omega,
          by simp only [L, List.sum_cons, List.sum_nil, add_zero]; omega⟩, ?_, ?_⟩
        · apply eq_of_oneRuns_eq hu.1 (Fib_mem _)
          have hA : splitA L = [ru[0]! + 1, rv[1]! + 1 + (ru[1]! - rv[1]!)] := by simp [splitA, L]
          rw [hA, oneRuns_Fib_len_gt_one (by simp)]
          change ru = _; rw [hru_eq]
          simp only [List.length_cons, List.length_nil, zero_add, List.range_one, List.map_cons,
            List.map_nil, List.getElem!_cons_zero, List.getElem!_cons_succ, ↓reduceIte,
            Nat.add_sub_cancel, List.cons.injEq, and_true, true_and]
          omega
        · apply eq_of_oneRuns_eq hv.1 (Fib_mem _)
          have hB : splitB L = [ru[0]! + 1 + (ru[1]! - rv[1]!), rv[1]! + 1] := by simp [splitB, L]
          rw [hB, oneRuns_Fib_len_gt_one (by simp)]
          change rv = _; rw [hrv_eq]
          simp only [List.length_cons, List.length_nil, zero_add, List.range_one, List.map_cons,
            List.map_nil, List.getElem!_cons_zero, List.getElem!_cons_succ, ↓reduceIte,
            Nat.add_sub_cancel, List.cons.injEq, and_true]
          omega
    · have hp2 : 2 ≤ p := by omega
      have hlep : rv[p]! ≤ ru[p]! := hruns p (by omega) (le_refl _)
      let mid : List ℕ := (List.range (p - 1)).flatMap (fun j =>
        [rv[j + 1]! + 1, ru[j + 1]! - rv[j + 1]! + 1])
      let tail : List ℕ := if ru[p]! = rv[p]! then [rv[p]! + 1] else [rv[p]! + 1, ru[p]! - rv[p]!]
      let L : List ℕ := [ru[0]! + 1] ++ mid ++ tail
      have hmid_len : mid.length = 2 * (p - 1) :=
        length_flatMap_pair (p - 1) (fun j => (rv[j + 1]! + 1, ru[j + 1]! - rv[j + 1]! + 1))
      have hL_len : L.length = if ru[p]! = rv[p]! then 2 * p else 2 * p + 1 := by
        simp only [L, tail, List.length_append, List.length_singleton, hmid_len]
        split_ifs <;> simp <;> omega
      have hL_div : L.length / 2 = p := by
        rw [hL_len]; split_ifs <;> omega
      have hL_ge4 : 4 ≤ L.length := by
        rw [hL_len]; split_ifs <;> omega
      have hmid_sum : mid.sum = ((List.range (p - 1)).map (fun j => ru[j + 1]! + 2)).sum := by
        change ((List.range (p - 1)).flatMap (fun j => [(rv[j + 1]! + 1, ru[j + 1]! - rv[j + 1]! + 1).1,
          (rv[j + 1]! + 1, ru[j + 1]! - rv[j + 1]! + 1).2])).sum = _
        rw [sum_flatMap_pair]
        congr 1
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range] at hj
        have hle := hruns (j + 1) (by omega) (by omega)
        omega
      have hru_split := list_sum_three_part ru p hp2 hru_len
      have hrv_split := list_sum_three_part rv p hp2 hrv_len
      have hadd2 : ((List.range (p - 1)).map (fun j => ru[j + 1]! + 2)).sum =
          ((List.range (p - 1)).map (fun j => ru[j + 1]!)).sum + 2 * (p - 1) := by
        have hgen : ∀ q (f : ℕ → ℕ), ((List.range q).map (fun j => f j + 2)).sum =
            ((List.range q).map f).sum + 2 * q := by
          intro q f
          induction q with
          | zero => simp
          | succ q ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, ih]
            omega
        exact hgen (p - 1) (fun j => ru[j + 1]!)
      have hL_sum : L.sum = n := by
        simp only [L, List.sum_append, List.sum_singleton, hmid_sum, hadd2]
        have htail_sum : tail.sum = ru[p]! + 1 := by
          simp only [tail]
          split_ifs <;> simp only [List.sum_cons, List.sum_nil, add_zero] <;> omega
        rw [htail_sum]
        omega
      have hL_pos : ∀ {x : ℕ}, x ∈ L → 0 < x := by
        intro x hx
        simp only [L, List.mem_append, List.mem_singleton] at hx
        rcases hx with (rfl | hmid_m) | htail_m
        · omega
        · simp only [mid, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff,
            or_false] at hmid_m
          rcases hmid_m with ⟨j, _, rfl | rfl⟩ <;> omega
        · simp only [tail] at htail_m
          split_ifs at htail_m with heq
          · simp only [List.mem_singleton] at htail_m; omega
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at htail_m
            rcases htail_m with rfl | rfl <;> omega
      have hmid_get : ∀ j, j < p - 1 →
          mid[2 * j]! = rv[j + 1]! + 1 ∧ mid[2 * j + 1]! = ru[j + 1]! - rv[j + 1]! + 1 := by
        intro j hj
        have h1 := flatMap_pair_getElem! (p - 1)
          (fun r => (rv[r + 1]! + 1, ru[r + 1]! - rv[r + 1]! + 1)) (2 * j) (by omega)
        have h2 := flatMap_pair_getElem! (p - 1)
          (fun r => (rv[r + 1]! + 1, ru[r + 1]! - rv[r + 1]! + 1)) (2 * j + 1) (by omega)
        constructor
        · change ((List.range (p - 1)).flatMap _)[2 * j]! = _
          rw [h1, if_pos (by omega), show 2 * j / 2 = j by omega]
        · change ((List.range (p - 1)).flatMap _)[2 * j + 1]! = _
          rw [h2, if_neg (by omega), show (2 * j + 1) / 2 = j by omega]
      have hL0 : L[0]! = ru[0]! + 1 := by simp [L]
      have hL_odd : ∀ j, j < p - 1 → L[2 * j + 1]! = rv[j + 1]! + 1 := by
        intro j hj
        simp only [L, List.append_assoc, List.singleton_append, List.getElem!_cons_succ]
        rw [getElem!_append_left (by omega)]
        exact (hmid_get j hj).1
      have hL_even : ∀ j, j < p - 1 → L[2 * j + 2]! = ru[j + 1]! - rv[j + 1]! + 1 := by
        intro j hj
        simp only [L, List.append_assoc, List.singleton_append]
        have : 2 * j + 2 = (2 * j + 1) + 1 := by omega
        rw [this, List.getElem!_cons_succ, getElem!_append_left (by omega)]
        exact (hmid_get j hj).2
      have hL_last1 : L[2 * p - 1]! = rv[p]! + 1 := by
        simp only [L]
        rw [getElem!_append_right (by simp [hmid_len]; omega)]
        have hlen1 : ([ru[0]! + 1] ++ mid).length = 2 * p - 1 := by simp [hmid_len]; omega
        rw [hlen1, Nat.sub_self]
        simp only [tail]; split_ifs <;> simp
      have hL_last2 : ru[p]! ≠ rv[p]! → L[2 * p]! = ru[p]! - rv[p]! := by
        intro hne
        simp only [L]
        rw [getElem!_append_right (by simp [hmid_len]; omega)]
        have hlen1 : ([ru[0]! + 1] ++ mid).length = 2 * p - 1 := by simp [hmid_len]; omega
        rw [hlen1, show 2 * p - (2 * p - 1) = 1 by omega]
        simp only [tail, if_neg hne, List.getElem!_cons_succ, List.getElem!_cons_zero]
      have hsplitA : splitA L =
          [ru[0]! + 1] ++ (List.range (p - 1)).map (fun j => ru[j + 1]! + 2) ++ [ru[p]! + 1] := by
        unfold splitA
        dsimp only
        have hnot2 : ¬ L.length ≤ 2 := by omega
        have hnot3 : L.length ≠ 3 := by omega
        simp only [hnot2, hnot3, ↓reduceIte, hL_div, hL0]
        congr 1
        · congr 1
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          rw [hL_odd j hj, hL_even j hj]
          have hle := hruns (j + 1) (by omega) (by omega)
          omega
        · congr 1
          by_cases heq : ru[p]! = rv[p]!
          · have hmod0 : L.length % 2 = 0 := by rw [hL_len, if_pos heq]; omega
            simp only [hmod0, ↓reduceIte, hL_last1, heq]
          · have hmod1 : L.length % 2 ≠ 0 := by rw [hL_len, if_neg heq]; omega
            simp only [hmod1, ↓reduceIte, hL_last1, hL_last2 heq]
            omega
      have heven_sum : ((List.range ((L.length + 1) / 2)).map (fun j => L[2 * j]!)).sum =
          rv[0]! + p := by
        have hmid_ev : ((List.range (p - 1)).map (fun j => L[2 * (j + 1)]!)).sum =
            ((List.range (p - 1)).map (fun j => ru[j + 1]! - rv[j + 1]! + 1)).sum := by
          congr 1
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          have : 2 * (j + 1) = 2 * j + 2 := by omega
          rw [this, hL_even j hj]
        have hdiff_sum : ((List.range (p - 1)).map (fun j => ru[j + 1]! - rv[j + 1]! + 1)).sum +
            ((List.range (p - 1)).map (fun j => rv[j + 1]!)).sum =
            ((List.range (p - 1)).map (fun j => ru[j + 1]!)).sum + (p - 1) := by
          have hgen : ∀ q, q ≤ p - 1 →
              ((List.range q).map (fun j => ru[j + 1]! - rv[j + 1]! + 1)).sum +
              ((List.range q).map (fun j => rv[j + 1]!)).sum =
              ((List.range q).map (fun j => ru[j + 1]!)).sum + q := by
            intro q hq
            induction q with
            | zero => simp
            | succ q ih =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton]
              have hih := ih (by omega)
              have hle := hruns (q + 1) (by omega) (by omega)
              omega
          exact hgen (p - 1) (le_refl _)
        have hcomp_ev : ((fun j => L[2 * j]!) ∘ Nat.succ) = (fun j => L[2 * (j + 1)]!) := rfl
        by_cases heq : ru[p]! = rv[p]!
        · have hcnt_ev : (L.length + 1) / 2 = p := by rw [hL_len, if_pos heq]; omega
          rw [hcnt_ev, show p = (p - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons,
            List.sum_cons, List.map_map, hcomp_ev]
          simp only [mul_zero, hL0]
          rw [hmid_ev]
          omega
        · have hcnt_ev : (L.length + 1) / 2 = p + 1 := by rw [hL_len, if_neg heq]; omega
          rw [hcnt_ev, List.range_succ, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton, hL_last2 heq]
          have hp_part : ((List.range p).map (fun j => L[2 * j]!)).sum =
              L[0]! + ((List.range (p - 1)).map (fun j => L[2 * (j + 1)]!)).sum := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega]
            rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, hcomp_ev]
          rw [hp_part, hL0, hmid_ev]
          omega
      have hsplitB : splitB L =
          [rv[0]! + 1] ++ (List.range (p - 1)).map (fun j => rv[j + 1]! + 2) ++ [rv[p]! + 1] := by
        unfold splitB
        dsimp only
        have hnot2 : ¬ L.length ≤ 2 := by omega
        have hnot3 : L.length ≠ 3 := by omega
        simp only [hnot2, hnot3, ↓reduceIte, hL_div, heven_sum, hL_last1]
        congr 1
        · congr 1
          · congr 1; omega
          · apply List.map_congr_left
            intro j hj
            rw [List.mem_range] at hj
            rw [hL_odd j hj]; omega
      refine ⟨⟨L, hL_pos, hL_sum⟩, ?_, ?_⟩
      · apply eq_of_oneRuns_eq hu.1 (Fib_mem _)
        rw [hsplitA, oneRuns_Fib_three_part ru[0]! (fun r => ru[r + 1]!) ru[p]! p hp2]
        exact list_eq_three_part ru p hp2 hru_len
      · apply eq_of_oneRuns_eq hv.1 (Fib_mem _)
        rw [hsplitB, oneRuns_Fib_three_part rv[0]! (fun r => rv[r + 1]!) rv[p]! p hp2]
        exact list_eq_three_part rv p hp2 hrv_len

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn u v hu hv
  rw [matrixEntry_eq_zero_iff hn u v]
  constructor
  · intro hno
    by_contra h
    push Not at h
    rcases h with ⟨hcnt, hruns⟩
    exact hno (cond_implies_match hn u v hu hv hcnt (fun j hj1 hj2 => hruns j hj1 hj2 (by omega)))
  · rintro (hne | ⟨j, hj1, hju, hjv, hlt⟩) ⟨k, huk, hvk⟩
    · exact hne (match_implies_cond hn u v k huk hvk).1
    · have hle := (match_implies_cond hn u v k huk hvk).2 j hj1 hju
      omega
