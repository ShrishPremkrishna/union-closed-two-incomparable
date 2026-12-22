import UnionClosed.Statement

/-!
# An antichain has enough minimal generators below it

`𝒢` is a finite family of sets, the generators, and `minimalGenerators 𝒢` consists of its
inclusion-minimal nonempty members.
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α] {𝒢 : Finset (Finset α)}

lemma mem_minimalGenerators {b : Finset α} : b ∈ minimalGenerators 𝒢 ↔
    b ∈ 𝒢 ∧ b ≠ ∅ ∧ ∀ A ∈ 𝒢, A ≠ ∅ → A ⊆ b → A = b := by simp [minimalGenerators]

/-- Every nonempty generator contains a minimal one. -/
lemma exists_minimal_subset {G : Finset α} (hG : G ∈ 𝒢) (hne : G ≠ ∅) :
    ∃ b ∈ minimalGenerators 𝒢, b ⊆ G := by
  obtain ⟨b, hb, h⟩ := exists_min_image {b ∈ 𝒢 | b ≠ ∅ ∧ b ⊆ G} card
    ⟨G, mem_filter.2 ⟨hG, hne, Subset.refl G⟩⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hb
  exact ⟨b, mem_minimalGenerators.2 ⟨h1, h2, fun A hA hAe hAb =>
    eq_of_subset_of_card_le hAb (h A (mem_filter.2 ⟨hA, hAe, hAb.trans h3⟩))⟩, h3⟩

variable (𝒢) in
/-- The minimal generators contained in some member of `A`. -/
def below (A : Finset (Finset α)) : Finset (Finset α) :=
  {b ∈ minimalGenerators 𝒢 | ∃ v ∈ A, b ⊆ v}

lemma mem_below {A : Finset (Finset α)} {b : Finset α} :
    b ∈ below 𝒢 A ↔ b ∈ minimalGenerators 𝒢 ∧ ∃ v ∈ A, b ⊆ v := by simp [below]

/-- **The antichain lemma.** Suppose that the points of a minimal generator never lie all in the same
generators, and that no point of a minimal generator lies in three pairwise incomparable generators
one of which is in the antichain `A`. Then `A` has at most as many members as there are minimal
generators below it. -/
theorem card_le_card_below
    (hdiff : ∀ b ∈ minimalGenerators 𝒢, ∃ i ∈ b, ∃ j ∈ b, ∃ Y ∈ 𝒢, i ∈ Y ∧ j ∉ Y)
    (A : Finset (Finset α)) (hsub : A ⊆ 𝒢) (hne : ∅ ∉ A)
    (anti : ∀ u ∈ A, ∀ v ∈ A, u ⊆ v → u = v)
    (width : ∀ b ∈ minimalGenerators 𝒢, ∀ i ∈ b, ∀ v ∈ A, ∀ B ∈ 𝒢, ∀ C ∈ 𝒢, i ∈ v → i ∈ B → i ∈ C →
      v ⊆ B ∨ B ⊆ v ∨ v ⊆ C ∨ C ⊆ v ∨ B ⊆ C ∨ C ⊆ B) :
    #A ≤ #(below 𝒢 A) := by
  -- for every minimal `r` a generator `Y r` that meets `r` and does not contain `r`
  have hY : ∀ r ∈ minimalGenerators 𝒢, ∃ Y ∈ 𝒢, (∃ i ∈ r, i ∈ Y) ∧ ¬ r ⊆ Y := by
    intro r hr
    obtain ⟨i, hi, j, hj, Y, hY, hiY, hjY⟩ := hdiff r hr
    exact ⟨Y, hY, ⟨i, hi, hiY⟩, fun h => hjY (h hj)⟩
  choose! Y hYG hYi hYn using hY
  have hYne : ∀ r ∈ minimalGenerators 𝒢, Y r ≠ ∅ := fun r hr => by
    obtain ⟨i, -, hi⟩ := hYi r hr
    exact ne_empty_iff_nonempty.2 ⟨i, hi⟩
  induction A using Finset.strongInduction with
  | H A ih =>
    -- a point of a minimal generator lies in at most two members of `A`
    have three : ∀ r ∈ minimalGenerators 𝒢, ∀ i ∈ r, ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
        i ∈ u → i ∈ v → i ∈ w → u = v ∨ u = w ∨ v = w := by
      intro r hr i hi u hu v hv w hw hiu hiv hiw
      rcases width r hr i hi u hu v (hsub hv) w (hsub hw) hiu hiv hiw with h | h | h | h | h | h
      · exact Or.inl (anti u hu v hv h)
      · exact Or.inl (anti v hv u hu h).symm
      · exact Or.inr (Or.inl (anti u hu w hw h))
      · exact Or.inr (Or.inl (anti w hw u hu h).symm)
      · exact Or.inr (Or.inr (anti v hv w hw h))
      · exact Or.inr (Or.inr (anti w hw v hv h).symm)
    have smaller : ∀ A' ⊂ A, #A' ≤ #(below 𝒢 A') := fun A' h =>
      ih A' h (h.subset.trans hsub) (fun h' => hne (h.subset h'))
        (fun u hu v hv => anti u (h.subset hu) v (h.subset hv))
        fun b hb i hi v hv => width b hb i hi v (h.subset hv)
    -- first case: a minimal generator below only one member of `A`
    by_cases h1 : ∃ r ∈ minimalGenerators 𝒢, ∃ w ∈ A, r ⊆ w ∧ ∀ v ∈ A, r ⊆ v → v = w
    · obtain ⟨r, hr, w, hw, hrw, huniq⟩ := h1
      have h2 : below 𝒢 (A.erase w) ⊆ (below 𝒢 A).erase r := fun b hb => by
        obtain ⟨hbm, v, hv, hbv⟩ := mem_below.1 hb
        obtain ⟨hvw, hvA⟩ := mem_erase.1 hv
        exact mem_erase.2 ⟨fun h => hvw (huniq v hvA (h ▸ hbv)), mem_below.2 ⟨hbm, v, hvA, hbv⟩⟩
      have h3 := (smaller _ (erase_ssubset hw)).trans (card_le_card h2)
      have h4 : r ∈ below 𝒢 A := mem_below.2 ⟨hr, w, hw, hrw⟩
      rw [card_erase_of_mem hw, card_erase_of_mem h4] at h3
      have := card_pos.2 ⟨r, h4⟩
      omega
    -- second case: two minimal generators below the same two members of `A`
    by_cases h2 : ∃ r ∈ minimalGenerators 𝒢, ∃ s ∈ minimalGenerators 𝒢, r ≠ s ∧
        ∃ w ∈ A, ∃ v ∈ A, w ≠ v ∧ r ⊆ w ∧ r ⊆ v ∧ s ⊆ w ∧ s ⊆ v
    · obtain ⟨r, hr, s, hs, hrs, w, hw, v, hv, hwv, hrw, hrv, hsw, hsv⟩ := h2
      have only : ∀ t ∈ minimalGenerators 𝒢, t ⊆ w → t ⊆ v → ∀ u ∈ (A.erase w).erase v, ¬ t ⊆ u := by
        intro t ht htw htv u hu htu
        obtain ⟨huv, hu⟩ := mem_erase.1 hu
        obtain ⟨huw, hu⟩ := mem_erase.1 hu
        obtain ⟨i, hi, -⟩ := hdiff t ht
        rcases three t ht i hi u hu v hv w hw (htu hi) (htv hi) (htw hi) with h | h | h
        · exact huv h
        · exact huw h
        · exact hwv h.symm
      have h3 : below 𝒢 ((A.erase w).erase v) ⊆ ((below 𝒢 A).erase r).erase s := fun b hb => by
        obtain ⟨hbm, u, hu, hbu⟩ := mem_below.1 hb
        exact mem_erase.2 ⟨fun h => only s hs hsw hsv u hu (h ▸ hbu), mem_erase.2
          ⟨fun h => only r hr hrw hrv u hu (h ▸ hbu),
            mem_below.2 ⟨hbm, u, mem_of_mem_erase (mem_of_mem_erase hu), hbu⟩⟩⟩
      have hv' : v ∈ A.erase w := mem_erase.2 ⟨hwv.symm, hv⟩
      have h4 := (smaller _ ((erase_ssubset hv').trans (erase_ssubset hw))).trans (card_le_card h3)
      have hrb : r ∈ below 𝒢 A := mem_below.2 ⟨hr, w, hw, hrw⟩
      have hsb : s ∈ (below 𝒢 A).erase r := mem_erase.2 ⟨hrs.symm, mem_below.2 ⟨hs, w, hw, hsw⟩⟩
      have h5 := card_pos.2 ⟨s, hsb⟩
      have h6 := card_pos.2 ⟨v, hv'⟩
      rw [card_erase_of_mem hv', card_erase_of_mem hsb] at h4
      rw [card_erase_of_mem hw] at h4 h6
      rw [card_erase_of_mem hrb] at h4 h5
      omega
    -- third case: every `w ∈ A` contains a minimal `r` such that `Y r` is not contained in `w`
    have other : ∀ r ∈ minimalGenerators 𝒢, ∀ w ∈ A, r ⊆ w → ∃ v ∈ A, v ≠ w ∧ r ⊆ v := by
      intro r hr w hw hrw
      by_contra! h
      exact h1 ⟨r, hr, w, hw, hrw, fun v hv hrv => by_contra fun hvw => h v hv hvw hrv⟩
    have hm : ∀ w ∈ A, ∃ r ∈ minimalGenerators 𝒢, r ⊆ w ∧ ¬ Y r ⊆ w := by
      intro w hw
      by_contra! h
      obtain ⟨b, hb, hbw⟩ := exists_minimal_subset (hsub hw) fun h => hne (h ▸ hw)
      -- take `r` with `Y r` as small as possible, and `s` below `Y r`
      obtain ⟨r, hr, hrmin⟩ := exists_min_image {r ∈ minimalGenerators 𝒢 | r ⊆ w} (fun r => #(Y r))
        ⟨b, mem_filter.2 ⟨hb, hbw⟩⟩
      obtain ⟨hrm, hrw⟩ := mem_filter.1 hr
      obtain ⟨s, hs, hsY⟩ := exists_minimal_subset (hYG r hrm) (hYne r hrm)
      have hsw := hsY.trans (h r hrm hrw)
      have hrs : r ≠ s := fun h' => hYn r hrm (h' ▸ hsY)
      obtain ⟨v, hv, hvw, hsv⟩ := other s hs w hw hsw
      obtain ⟨i, his, hiY⟩ := hYi s hs
      have below_w : ∀ {y}, y ⊆ w → ¬ v ⊆ y := fun hy hvy => hvw (anti v hv w hw (hvy.trans hy))
      rcases width s hs i his v hv (Y r) (hYG r hrm) (Y s) (hYG s hs) (hsv his) (hsY his) hiY
        with h' | h' | h' | h' | h' | h'
      · exact below_w (h r hrm hrw) h'
      · -- then `r` and `s` are below the same two members of `A`
        obtain ⟨v', hv', hvw', hrv'⟩ := other r hrm w hw hrw
        obtain ⟨j, hjr, hjY⟩ := hYi r hrm
        have hvv : v = v' := by
          rcases three r hrm j hjr w hw v hv v' hv' (hrw hjr) (h' hjY) (hrv' hjr) with h3 | h3 | h3
          · exact absurd h3.symm hvw
          · exact absurd h3.symm hvw'
          · exact h3
        exact h2 ⟨r, hrm, s, hs, hrs, w, hw, v, hv, hvw.symm, hrw, hvv ▸ hrv', hsw, hsv⟩
      · exact below_w (h s hs hsw) h'
      · obtain ⟨t, ht, htY⟩ := exists_minimal_subset (hYG s hs) (hYne s hs)
        exact h2 ⟨s, hs, t, ht, fun h3 => hYn s hs (h3 ▸ htY), w, hw, v, hv, hvw.symm, hsw, hsv,
          htY.trans (h s hs hsw), htY.trans h'⟩
      · exact hYn s hs (hsY.trans h')
      · have := eq_of_subset_of_card_le h' (hrmin s (mem_filter.2 ⟨hs, hsw⟩))
        exact hYn s hs (this ▸ hsY)
    choose! m hm1 hm2 hm3 using hm
    refine card_le_card_of_injOn m
      (fun w hw => mem_below.2 ⟨hm1 w hw, w, hw, hm2 w hw⟩) fun w hw v hv hwv => ?_
    have hw : w ∈ A := hw
    have hv : v ∈ A := hv
    have hrv : m w ⊆ v := by rw [show m w = m v from hwv]; exact hm2 v hv
    have hYv : ¬ Y (m w) ⊆ v := by rw [show m w = m v from hwv]; exact hm3 v hv
    obtain ⟨i, hi, hiY⟩ := hYi (m w) (hm1 w hw)
    rcases width _ (hm1 w hw) i hi w hw v (hsub hv) _ (hYG _ (hm1 w hw)) (hm2 w hw hi) (hrv hi) hiY
      with h | h | h | h | h | h
    · exact anti w hw v hv h
    · exact (anti v hv w hw h).symm
    · exact absurd ((hm2 w hw).trans h) (hYn _ (hm1 w hw))
    · exact absurd h (hm3 w hw)
    · exact absurd (hrv.trans h) (hYn _ (hm1 w hw))
    · exact absurd h hYv

/-- The antichain lemma in the form of a matching. By Hall's theorem the members of `A` contain
different minimal generators. -/
theorem exists_matching
    (hdiff : ∀ b ∈ minimalGenerators 𝒢, ∃ i ∈ b, ∃ j ∈ b, ∃ Y ∈ 𝒢, i ∈ Y ∧ j ∉ Y)
    (A : Finset (Finset α)) (hsub : A ⊆ 𝒢) (hne : ∅ ∉ A)
    (anti : ∀ u ∈ A, ∀ v ∈ A, u ⊆ v → u = v)
    (width : ∀ b ∈ minimalGenerators 𝒢, ∀ i ∈ b, ∀ v ∈ A, ∀ B ∈ 𝒢, ∀ C ∈ 𝒢, i ∈ v → i ∈ B → i ∈ C →
      v ⊆ B ∨ B ⊆ v ∨ v ⊆ C ∨ C ⊆ v ∨ B ⊆ C ∨ C ⊆ B) :
    ∃ m : A → Finset α, Function.Injective m ∧ ∀ v : A, m v ∈ minimalGenerators 𝒢 ∧ m v ⊆ v := by
  obtain ⟨m, hm, h⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun v : A => below 𝒢 {v.1}).1 fun S => by
      have hS : S.map (Function.Embedding.subtype _) ⊆ A := fun v hv => by
        obtain ⟨u, -, rfl⟩ := mem_map.1 hv
        exact u.2
      have h := card_le_card_below hdiff _ (hS.trans hsub) (fun h => hne (hS h))
        (fun u hu v hv => anti u (hS hu) v (hS hv))
        fun b hb i hi v hv => width b hb i hi v (hS hv)
      rw [card_map] at h
      refine h.trans (card_le_card fun b hb => ?_)
      obtain ⟨hbm, v, hv, hbv⟩ := mem_below.1 hb
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hv
      exact mem_biUnion.2 ⟨u, hu, mem_below.2 ⟨hbm, u, mem_singleton_self _, hbv⟩⟩
  refine ⟨m, hm, fun v => ?_⟩
  obtain ⟨h1, u, hu, h2⟩ := mem_below.1 (h v)
  exact ⟨h1, mem_singleton.1 hu ▸ h2⟩

end UnionClosed
