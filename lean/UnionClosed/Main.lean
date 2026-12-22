import UnionClosed.Antichain
import UnionClosed.Saturated

/-!
# The theorems

The statements of `Statement.lean`, written out in full and proved.
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α]

open scoped Classical in
/-- **The inequality for one set.** Let every minimal generator `b` contain two points `x b` and `y b`
that do not lie in the same generators. Among the minimal generators that are not settled in `X`, at
most as many are saturated in `X` as have one of their two points in `X`. -/
theorem card_saturated_le {𝒢 𝒰 : Finset (Finset α)}
    (width : ∀ b ∈ minimalGenerators 𝒢, ∀ i ∈ b, ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, ∀ C ∈ 𝒢,
      i ∈ A → i ∈ B → i ∈ C → A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B)
    {x y : Finset α → α}
    (points : ∀ b ∈ minimalGenerators 𝒢, x b ∈ b ∧ y b ∈ b ∧ ∃ A ∈ 𝒢, ¬(x b ∈ A ↔ y b ∈ A))
    {X : Finset α} (add : ∀ G ∈ 𝒢, X ∪ G ∈ 𝒰) :
    #{b ∈ minimalGenerators 𝒢 | Saturated 𝒢 𝒰 b X ∧ ¬ Settled 𝒢 b X} ≤
      #{b ∈ minimalGenerators 𝒢 | ¬ Settled 𝒢 b X ∧ ¬(x b ∉ X ∧ y b ∉ X)} := by
  set D := {b ∈ minimalGenerators 𝒢 | Saturated 𝒢 𝒰 b X ∧ ¬ Settled 𝒢 b X}
  set P := {b ∈ minimalGenerators 𝒢 | ¬ Settled 𝒢 b X ∧ ¬(x b ∉ X ∧ y b ∉ X)}
  rw [← card_sdiff_le_card_sdiff_iff]
  have hD : ∀ b ∈ D \ P, b ∈ minimalGenerators 𝒢 ∧ Saturated 𝒢 𝒰 b X ∧ x b ∉ X ∧ y b ∉ X := by
    intro b hb
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hb
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
    refine ⟨h3, h4, ?_⟩
    by_contra h
    exact h2 (mem_filter.2 ⟨h3, h5, h⟩)
  -- a new generator `v` in `X ∪ b`, as small as possible
  have hv : ∀ b ∈ D \ P, ∃ v ∈ 𝒢, v ⊆ X ∪ b ∧ ¬ v ⊆ X ∧ ¬ b ⊆ v ∧
      ∀ z ∈ 𝒢, ¬ z ⊆ X → z ⊆ v → z = v := by
    intro b hb
    obtain ⟨hbm, hsat, hxb, -⟩ := hD b hb
    obtain ⟨u, hu, huX, hun, hbu⟩ := exists_new hsat (add b (mem_minimalGenerators.1 hbm).1)
      fun h => hxb (h (points b hbm).1)
    obtain ⟨v, hv, hmin⟩ := exists_min_image {v ∈ 𝒢 | ¬ v ⊆ X ∧ v ⊆ u} card
      ⟨u, mem_filter.2 ⟨hu, hun, Subset.refl u⟩⟩
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hv
    exact ⟨v, h1, h3.trans huX, h2, fun h => hbu (h.trans h3), fun z hz hzX hzv =>
      eq_of_subset_of_card_le hzv (hmin z (mem_filter.2 ⟨hz, hzX, hzv.trans h3⟩))⟩
  choose! v hvG hvX hvn hbv hvm using hv
  have hin : ∀ b ∈ D \ P, ∀ i ∈ v b, i ∉ X → i ∈ b := fun b hb i hi hiX =>
    (mem_union.1 (hvX b hb hi)).resolve_left hiX
  -- the generators through a point of `v` outside `X`
  have hthrough : ∀ b ∈ D \ P, ∀ i ∈ v b, i ∉ X → ∀ z ∈ 𝒢, i ∈ z ↔ b ⊆ z ∨ v b ⊆ z := by
    intro b hb i hi hiX z hz
    have hbm := (hD b hb).1
    have hib := hin b hb i hi hiX
    obtain ⟨hbG, -, hbmin⟩ := mem_minimalGenerators.1 hbm
    refine ⟨fun hiz => ?_, fun h => h.elim (fun h => h hib) fun h => h hi⟩
    have ne : ∀ {G : Finset α}, i ∈ G → G ≠ ∅ := fun h => ne_empty_iff_nonempty.2 ⟨i, h⟩
    rcases width b hbm i hib b hbG _ (hvG b hb) z hz hib hi hiz with h | h | h | h | h | h
    · exact absurd h (hbv b hb)
    · exact absurd (hbmin _ (hvG b hb) (ne hi) h).ge (hbv b hb)
    · exact Or.inl h
    · exact Or.inl (hbmin z hz (ne hiz) h).ge
    · exact Or.inr h
    · exact Or.inr (hvm b hb z hz (fun h => hiX (h hiz)) h).ge
  -- all these points lie in the same generators
  have hsame : ∀ b ∈ D \ P, ∀ a ∈ minimalGenerators 𝒢, x a ∈ v b → y a ∈ v b → x a ∉ X →
      y a ∉ X → False := by
    intro b hb a ha h1 h2 h3 h4
    obtain ⟨-, -, A, hA, h⟩ := points a ha
    exact h ((hthrough b hb _ h1 h3 A hA).trans (hthrough b hb _ h2 h4 A hA).symm)
  have hinj : Set.InjOn v (D \ P : Finset (Finset α)) := by
    intro b hb c hc h
    have hb := mem_coe.1 hb
    have hc := mem_coe.1 hc
    obtain ⟨i, hi, hiX⟩ := not_subset.1 (hvn b hb)
    obtain ⟨hcG, -, hcmin⟩ := mem_minimalGenerators.1 (hD c hc).1
    obtain ⟨hbG, hbne, -⟩ := mem_minimalGenerators.1 (hD b hb).1
    rcases (hthrough b hb i hi hiX c hcG).1 (hin c hc i (h ▸ hi) hiX) with h' | h'
    · exact hcmin b hbG hbne h'
    · have h2 : v c ⊆ c := h ▸ h'
      exact absurd (hcmin _ (hvG c hc) (ne_empty_iff_nonempty.2 ⟨i, h ▸ hi⟩) h2).ge (hbv c hc)
  -- match the generators `v`
  obtain ⟨m, hm, hmin⟩ := exists_matching (𝒢 := 𝒢) (fun b hb => by
      obtain ⟨h1, h2, A, hA, h⟩ := points b hb
      by_cases h3 : x b ∈ A
      · exact ⟨x b, h1, y b, h2, A, hA, h3, fun h4 => h ⟨fun _ => h4, fun _ => h3⟩⟩
      · exact ⟨y b, h2, x b, h1, A, hA,
          by_contra fun h4 => h ⟨fun h5 => absurd h5 h3, fun h5 => absurd h5 h4⟩, h3⟩)
    ((D \ P).image v) (fun w hw => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hw
      exact hvG b hb) (fun h => by
      obtain ⟨b, hb, h⟩ := mem_image.1 h
      exact hvn b hb (h ▸ empty_subset X)) (fun u hu w hw h => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hu
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hw
      exact hvm c hc _ (hvG b hb) (hvn b hb) h) fun b hb i hi w hw => width b hb i hi w (by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hw
      exact hvG b hb)
  rw [← card_image_of_injOn hinj, ← card_attach, ← card_image_of_injective _ hm]
  refine card_le_card fun a ha => ?_
  obtain ⟨⟨w, hw⟩, -, rfl⟩ := mem_image.1 ha
  obtain ⟨hamin, hav⟩ := hmin ⟨w, hw⟩
  set a := m ⟨w, hw⟩
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hw
  obtain ⟨hbm, -, hxb, hyb⟩ := hD b hb
  obtain ⟨hxa, hya, -⟩ := points a hamin
  refine mem_sdiff.2 ⟨mem_filter.2 ⟨hamin, fun h => hvn b hb (h _ (hvG b hb) hav), ?_⟩,
    fun h => ?_⟩
  · rintro ⟨h1, h2⟩
    exact hsame b hb a hamin (hav hxa) (hav hya) h1 h2
  · -- `X` is not saturated at `a`
    obtain ⟨u, hu, huX, hun, hau⟩ := exists_new (mem_filter.1 h).2.1 (add _ (hvG b hb)) (hvn b hb)
    obtain ⟨i, hi, hiX⟩ := not_subset.1 hun
    have hiv := (mem_union.1 (huX hi)).resolve_left hiX
    rcases (hthrough b hb i hiv hiX u hu).1 hi with h1 | h1
    · obtain ⟨h2, h3, -⟩ := points b hbm
      exact hsame b hb b hbm ((mem_union.1 (huX (h1 h2))).resolve_left hxb)
        ((mem_union.1 (huX (h1 h3))).resolve_left hyb) hxb hyb
    · exact hau (hav.trans h1)

/-- **The average form.** Let every minimal generator `b` contain two points `x b` and `y b` that do
not lie in the same generators. In every up-set `𝒰` of `F`, these points lie on average in at least
half of the members. -/
theorem average (F 𝒢 : Finset (Finset α))
    (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (sub : 𝒢 ⊆ F) (generate : ∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id)
    (width : ∀ b ∈ minimalGenerators 𝒢, ∀ i ∈ b, ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, ∀ C ∈ 𝒢,
      i ∈ A → i ∈ B → i ∈ C → A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B)
    (x y : Finset α → α)
    (points : ∀ b ∈ minimalGenerators 𝒢, x b ∈ b ∧ y b ∈ b ∧ ∃ A ∈ 𝒢, ¬(x b ∈ A ↔ y b ∈ A))
    (𝒰 : Finset (Finset α)) (hU : 𝒰 ⊆ F) (up_closed : ∀ A ∈ 𝒰, ∀ B ∈ F, A ⊆ B → B ∈ 𝒰) :
    #(minimalGenerators 𝒢) * #𝒰 ≤
      ∑ b ∈ minimalGenerators 𝒢, (#{A ∈ 𝒰 | x b ∈ A} + #{A ∈ 𝒰 | y b ∈ A}) := by
  classical
  have genU : ∀ A ∈ 𝒰, ∃ S ⊆ 𝒢, A = S.biUnion id := fun A hA => generate A (hU hA)
  have hone : ∀ b ∈ minimalGenerators 𝒢,
      #𝒰 + #{X ∈ 𝒰 | ¬ Settled 𝒢 b X ∧ ¬(x b ∉ X ∧ y b ∉ X)} ≤
      #{X ∈ 𝒰 | x b ∈ X} + #{X ∈ 𝒰 | y b ∈ X} +
        #{X ∈ 𝒰 | Saturated 𝒢 𝒰 b X ∧ ¬ Settled 𝒢 b X} := by
    intro b hb
    obtain ⟨hx, hy, -⟩ := points b hb
    have hbG := (mem_minimalGenerators.1 hb).1
    have e1 := card_union_add_card_inter {X ∈ 𝒰 | x b ∉ X} {X ∈ 𝒰 | y b ∉ X}
    have e2 : #({X ∈ 𝒰 | x b ∉ X} ∪ {X ∈ 𝒰 | y b ∉ X}) ≤ #{X ∈ 𝒰 | Saturated 𝒢 𝒰 b X} := by
      refine le_trans (card_le_card fun X hX => ?_) (card_le_card_saturated genU b)
      rcases mem_union.1 hX with h | h <;> obtain ⟨h1, h2⟩ := mem_filter.1 h
      · exact mem_filter.2 ⟨h1, fun h => h2 (h hx)⟩
      · exact mem_filter.2 ⟨h1, fun h => h2 (h hy)⟩
    have e3 : #{X ∈ 𝒰 | Saturated 𝒢 𝒰 b X} ≤
        #{X ∈ 𝒰 | Settled 𝒢 b X} + #{X ∈ 𝒰 | Saturated 𝒢 𝒰 b X ∧ ¬ Settled 𝒢 b X} := by
      refine (card_le_card fun X hX => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_filter.1 hX
      by_cases h : Settled 𝒢 b X
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h1, h2, h⟩)
    -- the settled sets, those without both points, and the others
    have e4 : #{X ∈ 𝒰 | Settled 𝒢 b X} + #({X ∈ 𝒰 | x b ∉ X} ∩ {X ∈ 𝒰 | y b ∉ X}) +
        #{X ∈ 𝒰 | ¬ Settled 𝒢 b X ∧ ¬(x b ∉ X ∧ y b ∉ X)} ≤ #𝒰 := by
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · refine card_le_card (union_subset (union_subset (filter_subset _ _) ?_) (filter_subset _ _))
        exact inter_subset_left.trans (filter_subset _ _)
      · refine disjoint_left.2 fun X h h' => ?_
        obtain ⟨-, h1, h2⟩ := mem_filter.1 h'
        rcases mem_union.1 h with h | h
        · exact h1 (mem_filter.1 h).2
        · exact h2 ⟨(mem_filter.1 (mem_inter.1 h).1).2, (mem_filter.1 (mem_inter.1 h).2).2⟩
      · refine disjoint_left.2 fun X h h' => ?_
        exact (mem_filter.1 (mem_inter.1 h').1).2 ((mem_filter.1 h).2 b hbG (Subset.refl b) hx)
    have e5 := card_filter_add_card_filter_not (s := 𝒰) (fun X => x b ∈ X)
    have e6 := card_filter_add_card_filter_not (s := 𝒰) (fun X => y b ∈ X)
    omega
  have h1 := sum_le_sum hone
  have swap : ∀ p : Finset α → Finset α → Prop, ∀ [∀ b X, Decidable (p b X)],
      ∑ b ∈ minimalGenerators 𝒢, #{X ∈ 𝒰 | p b X} =
        ∑ X ∈ 𝒰, #{b ∈ minimalGenerators 𝒢 | p b X} := by
    intro p _
    simp_rw [card_filter]
    exact sum_comm
  have h2 : ∑ b ∈ minimalGenerators 𝒢, #{X ∈ 𝒰 | Saturated 𝒢 𝒰 b X ∧ ¬ Settled 𝒢 b X} ≤
      ∑ b ∈ minimalGenerators 𝒢, #{X ∈ 𝒰 | ¬ Settled 𝒢 b X ∧ ¬(x b ∉ X ∧ y b ∉ X)} := by
    rw [swap fun b X => Saturated 𝒢 𝒰 b X ∧ ¬ Settled 𝒢 b X,
      swap fun b X => ¬ Settled 𝒢 b X ∧ ¬(x b ∉ X ∧ y b ∉ X)]
    refine sum_le_sum fun X hX => card_saturated_le width points fun G hG => ?_
    exact up_closed X hX _ (union_closed X (hU hX) G (sub hG)) subset_union_left
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h1
  omega

/-- **The local form.** Let `F` be a finite union-closed family with a nonempty member, generated by
`𝒢`. Suppose that no point of a minimal generator lies in three pairwise incomparable generators.
Then some point of a minimal generator lies in at least half of the members of `F`. -/
theorem width_two_local (F 𝒢 : Finset (Finset α))
    (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (nontrivial : ∃ A ∈ F, A ≠ ∅)
    (sub : 𝒢 ⊆ F) (generate : ∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id)
    (width : ∀ b ∈ minimalGenerators 𝒢, ∀ i ∈ b, ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, ∀ C ∈ 𝒢,
      i ∈ A → i ∈ B → i ∈ C → A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B) :
    ∃ b ∈ minimalGenerators 𝒢, ∃ i ∈ b, #F ≤ 2 * #{A ∈ F | i ∈ A} := by
  -- a minimal generator
  obtain ⟨X, hX, hXne⟩ := nontrivial
  obtain ⟨S, hS, rfl⟩ := generate X hX
  obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.1 hXne
  obtain ⟨G, hG, hjG⟩ := mem_biUnion.1 hj
  obtain ⟨b₀, hb₀, -⟩ := exists_minimal_subset (hS hG) (ne_empty_iff_nonempty.2 ⟨j, hjG⟩)
  by_cases hone : ∃ b ∈ minimalGenerators 𝒢, ∀ i ∈ b, ∀ j ∈ b, ∀ A ∈ 𝒢, i ∈ A → j ∈ A
  · -- all points of `b` lie in the same generators: add `b` to the members without `b`
    obtain ⟨b, hb, hsame⟩ := hone
    obtain ⟨hbG, hbne, -⟩ := mem_minimalGenerators.1 hb
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hbne
    refine ⟨b, hb, i, hi, ?_⟩
    have hdis : ∀ A ∈ {A ∈ F | i ∉ A}, Disjoint A b := by
      intro A hA
      obtain ⟨hAF, hiA⟩ := mem_filter.1 hA
      obtain ⟨T, hT, rfl⟩ := generate A hAF
      refine disjoint_left.2 fun k hk hkb => hiA ?_
      obtain ⟨B, hB, hkB⟩ := mem_biUnion.1 hk
      exact mem_biUnion.2 ⟨B, hB, hsame k hkb i hi B (hT hB) hkB⟩
    have h1 : #{A ∈ F | i ∉ A} ≤ #{A ∈ F | i ∈ A} := by
      refine card_le_card_of_injOn (· ∪ b) (fun A hA => ?_) fun A hA B hB h => ?_
      · exact mem_filter.2 ⟨union_closed A (mem_filter.1 hA).1 b (sub hbG), mem_union_right _ hi⟩
      · have h2 : (A ∪ b) \ b = (B ∪ b) \ b := congrArg (· \ b) h
        rwa [union_sdiff_cancel_right (hdis A hA), union_sdiff_cancel_right (hdis B hB)] at h2
    have h2 := card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)
    omega
  · push Not at hone
    have : Nonempty α := ⟨j⟩
    choose! x hx y hy A hA hxA hyA using hone
    have h := average F 𝒢 union_closed sub generate width x y
      (fun b hb => ⟨hx b hb, hy b hb, A b, hA b hb, fun h => hyA b hb (h.1 (hxA b hb))⟩)
      F (Subset.refl F) fun _ _ B hB _ => hB
    rw [← smul_eq_mul, ← sum_const] at h
    obtain ⟨b, hb, h⟩ := exists_le_of_sum_le ⟨b₀, hb₀⟩ h
    by_cases h1 : #F ≤ 2 * #{A ∈ F | x b ∈ A}
    · exact ⟨b, hb, x b, hx b hb, h1⟩
    · exact ⟨b, hb, y b, hy b hb, by omega⟩

/-- **The plain form.** Let `F` be a finite union-closed family with a nonempty member, generated by
`𝒢`. If no point lies in three pairwise incomparable members of `𝒢`, then some point lies in at least
half of the members of `F`. -/
theorem width_two (F 𝒢 : Finset (Finset α))
    (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (nontrivial : ∃ A ∈ F, A ≠ ∅)
    (sub : 𝒢 ⊆ F) (generate : ∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id)
    (width : ∀ i, ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, ∀ C ∈ 𝒢,
      i ∈ A → i ∈ B → i ∈ C → A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B) :
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A} := by
  obtain ⟨-, -, i, -, h⟩ := width_two_local F 𝒢 union_closed nontrivial sub generate
    fun _ _ i _ => width i
  exact ⟨i, h⟩

/-! The statements fixed in `Statement.lean`. -/

theorem plainForm : PlainForm := fun _ _ F 𝒢 => width_two F 𝒢

theorem localForm : LocalForm := fun _ _ F 𝒢 => width_two_local F 𝒢

theorem averageForm : AverageForm := fun _ _ F 𝒢 => average F 𝒢

end UnionClosed
