import UnionClosed.Headline
import UnionClosed.Main

/-!
# The theorem without generators

The irreducible members of a union-closed family generate it, and its minimal nonempty members are
the minimal generators. So the statements of `Headline.lean` follow from the theorems for generators.
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α]

open scoped Classical in
/-- The irreducible members of `F`. -/
noncomputable def irreducibles (F : Finset (Finset α)) : Finset (Finset α) := {A ∈ F | Irreducible F A}

lemma mem_irreducibles {F : Finset (Finset α)} {A : Finset α} :
    A ∈ irreducibles F ↔ Irreducible F A := by
  simp only [irreducibles, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Every point of a member lies in an irreducible member that is contained in it. -/
lemma exists_irreducible {F : Finset (Finset α)} {A : Finset α} (hA : A ∈ F) {i : α} (hi : i ∈ A) :
    ∃ G, Irreducible F G ∧ i ∈ G ∧ G ⊆ A := by
  -- a smallest member of `F` that contains `i` and is contained in `A`
  obtain ⟨G, hG, hmin⟩ := exists_min_image {G ∈ F | i ∈ G ∧ G ⊆ A} card
    ⟨A, mem_filter.2 ⟨hA, hi, Subset.refl A⟩⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hG
  refine ⟨G, ⟨h1, ne_empty_iff_nonempty.2 ⟨i, h2⟩, fun h => ?_⟩, h2, h3⟩
  rw [← h] at h2
  obtain ⟨B, hB, hiB⟩ := mem_biUnion.1 h2
  obtain ⟨hBF, hBG⟩ := mem_filter.1 hB
  exact absurd (hmin B (mem_filter.2 ⟨hBF, hiB, hBG.subset.trans h3⟩)) (not_le.2 (card_lt_card hBG))

lemma generate_irreducibles (F : Finset (Finset α)) :
    ∀ A ∈ F, ∃ S ⊆ irreducibles F, A = S.biUnion id := by
  intro A hA
  refine ⟨{G ∈ irreducibles F | G ⊆ A}, filter_subset _ _, Subset.antisymm (fun i hi => ?_) ?_⟩
  · obtain ⟨G, hG, hiG, hGA⟩ := exists_irreducible hA hi
    exact mem_biUnion.2 ⟨G, mem_filter.2 ⟨mem_irreducibles.2 hG, hGA⟩, hiG⟩
  · exact biUnion_subset.2 fun G hG => (mem_filter.1 hG).2

lemma minimalMember_of_mem {F : Finset (Finset α)} {b : Finset α}
    (hb : b ∈ minimalGenerators (irreducibles F)) : MinimalMember F b := by
  obtain ⟨h1, h2, h3⟩ := mem_minimalGenerators.1 hb
  refine ⟨(mem_irreducibles.1 h1).1, h2, fun A hA hAe hAb => Subset.antisymm hAb ?_⟩
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hAe
  obtain ⟨G, hG, -, hGA⟩ := exists_irreducible hA hi
  exact h3 G (mem_irreducibles.2 hG) hG.2.1 (hGA.trans hAb) ▸ hGA

/-- **The local form.** Let `F` be a finite union-closed family with a nonempty member. Suppose that
among any three irreducible members with a common point in a minimal nonempty member, two are
comparable. Then some point of a minimal nonempty member lies in at least half of the members. -/
theorem frankl_two_comparable_local (F : Finset (Finset α))
    (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (nontrivial : ∃ A ∈ F, A ≠ ∅)
    (two : ∀ b, MinimalMember F b → ∀ i ∈ b, ∀ A B C, Irreducible F A → Irreducible F B →
      Irreducible F C → i ∈ A → i ∈ B → i ∈ C →
      A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B) :
    ∃ b, MinimalMember F b ∧ ∃ i ∈ b, #F ≤ 2 * #{A ∈ F | i ∈ A} := by
  obtain ⟨b, hb, h⟩ := width_two_local F (irreducibles F) union_closed nontrivial
    (fun A hA => (mem_irreducibles.1 hA).1) (generate_irreducibles F)
    fun b hb i hi A hA B hB C hC => two b (minimalMember_of_mem hb) i hi A B C
      (mem_irreducibles.1 hA) (mem_irreducibles.1 hB) (mem_irreducibles.1 hC)
  exact ⟨b, minimalMember_of_mem hb, h⟩

/-- **The headline.** Let `F` be a finite union-closed family with a nonempty member. If among any
three irreducible members with a common point two are comparable, then some point lies in at least
half of the members of `F`. -/
theorem frankl_two_comparable (F : Finset (Finset α))
    (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (nontrivial : ∃ A ∈ F, A ≠ ∅)
    (two : ∀ i, ∀ A B C, Irreducible F A → Irreducible F B → Irreducible F C →
      i ∈ A → i ∈ B → i ∈ C → A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B) :
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A} := by
  obtain ⟨-, -, i, -, h⟩ := frankl_two_comparable_local F union_closed nontrivial fun _ _ i _ => two i
  exact ⟨i, h⟩

/-! The statements fixed in `Headline.lean`. -/

theorem headline : Headline := fun _ _ F => frankl_two_comparable F

theorem localHeadline : LocalHeadline := fun _ _ F => frankl_two_comparable_local F

end UnionClosed
