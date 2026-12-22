import UnionClosed.Statement

/-!
# Saturated sets

Let `𝒰` be a family of unions of generators, and let `b` be a set. A member `X` of `𝒰` is
*saturated* at `b` if we cannot enlarge it within `𝒰` in such a way that all new generators
contain `b`. The set `b` is *settled* in `X` if `X` contains every generator that contains `b`.
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α))

/-- The set `X` belongs to `𝒰`, and no larger `Y ∈ 𝒰` is such that all generators in `Y` that are not
in `X` contain `b`. -/
def Saturated (𝒰 : Finset (Finset α)) (b X : Finset α) : Prop :=
  X ∈ 𝒰 ∧ ∀ Y ∈ 𝒰, X ⊆ Y → (∀ G ∈ 𝒢, G ⊆ Y → ¬ G ⊆ X → b ⊆ G) → Y = X

/-- All generators that contain `b` are contained in `X`. -/
def Settled (b X : Finset α) : Prop := ∀ G ∈ 𝒢, b ⊆ G → G ⊆ X

variable {𝒢} {𝒰 : Finset (Finset α)}

/-- A union of generators is determined by the generators that it contains. -/
lemma subset_of_generators {X Y : Finset α} (hX : ∃ S ⊆ 𝒢, X = S.biUnion id)
    (h : ∀ G ∈ 𝒢, G ⊆ X → G ⊆ Y) : X ⊆ Y := by
  obtain ⟨S, hS, rfl⟩ := hX
  exact biUnion_subset.2 fun G hG => h G (hS hG) (subset_biUnion_of_mem id hG)

lemma saturated_of_settled (generate : ∀ A ∈ 𝒰, ∃ S ⊆ 𝒢, A = S.biUnion id) {b X : Finset α}
    (hX : X ∈ 𝒰) (h : Settled 𝒢 b X) : Saturated 𝒢 𝒰 b X := by
  refine ⟨hX, fun Y hY hXY hnew => Subset.antisymm ?_ hXY⟩
  refine subset_of_generators (generate Y hY) fun G hG hGY => ?_
  by_contra hGX
  exact hGX (h G hG (hnew G hG hGY hGX))

/-- Every member of `𝒰` can be enlarged to a saturated one. -/
lemma exists_saturated {X : Finset α} (hX : X ∈ 𝒰) (b : Finset α) :
    ∃ Y, Saturated 𝒢 𝒰 b Y ∧ X ⊆ Y ∧ ∀ G ∈ 𝒢, G ⊆ Y → ¬ G ⊆ X → b ⊆ G := by
  obtain ⟨Y, h, hmax⟩ := exists_max_image
    {Y ∈ 𝒰 | X ⊆ Y ∧ ∀ G ∈ 𝒢, G ⊆ Y → ¬ G ⊆ X → b ⊆ G} card
    ⟨X, mem_filter.2 ⟨hX, Subset.refl X, fun G _ h h' => absurd h h'⟩⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
  refine ⟨Y, ⟨h1, fun Z hZ hYZ hnew => ?_⟩, h2, h3⟩
  refine (eq_of_subset_of_card_le hYZ (hmax Z (mem_filter.2 ⟨hZ, h2.trans hYZ, ?_⟩))).symm
  intro G hG hGZ hGX
  by_cases hGY : G ⊆ Y
  · exact h3 G hG hGY hGX
  · exact hnew G hG hGZ hGY

open scoped Classical in
/-- **Saturated sets are many.** At least as many members of `𝒰` are saturated at `b` as do not
contain `b`. -/
theorem card_le_card_saturated (generate : ∀ A ∈ 𝒰, ∃ S ⊆ 𝒢, A = S.biUnion id) (b : Finset α) :
    #{X ∈ 𝒰 | ¬ b ⊆ X} ≤ #{X ∈ 𝒰 | Saturated 𝒢 𝒰 b X} := by
  have h : ∀ X ∈ 𝒰, ∃ Y, Saturated 𝒢 𝒰 b Y ∧ X ⊆ Y ∧ ∀ G ∈ 𝒢, G ⊆ Y → ¬ G ⊆ X → b ⊆ G :=
    fun X hX => exists_saturated hX b
  choose! g h1 h2 h3 using h
  -- `X` is the union of the generators in `g X` that do not contain `b`
  have key : ∀ X ∈ 𝒰, ¬ b ⊆ X → ∀ G ∈ 𝒢, G ⊆ X ↔ G ⊆ g X ∧ ¬ b ⊆ G := by
    refine fun X hX hb G hG => ⟨fun h => ⟨h.trans (h2 X hX), fun h' => hb (h'.trans h)⟩, ?_⟩
    rintro ⟨h, h'⟩
    by_contra hGX
    exact h' (h3 X hX G hG h hGX)
  refine card_le_card_of_injOn g (fun X hX => ?_) fun X hX Y hY h => ?_
  · have hX := (mem_filter.1 hX).1
    exact mem_filter.2 ⟨(h1 X hX).1, h1 X hX⟩
  · obtain ⟨hX, hbX⟩ := mem_filter.1 (mem_coe.1 hX)
    obtain ⟨hY, hbY⟩ := mem_filter.1 (mem_coe.1 hY)
    refine Subset.antisymm (subset_of_generators (generate X hX) fun G hG hGX => ?_)
      (subset_of_generators (generate Y hY) fun G hG hGY => ?_)
    · exact (key Y hY hbY G hG).2 (h ▸ (key X hX hbX G hG).1 hGX)
    · exact (key X hX hbX G hG).2 (h ▸ (key Y hY hbY G hG).1 hGY)

/-- If `X` is saturated at `b` and does not contain `G`, then `X ∪ G` contains a new generator that
does not contain `b`. -/
lemma exists_new {b X G : Finset α} (h : Saturated 𝒢 𝒰 b X) (hG : X ∪ G ∈ 𝒰) (hGX : ¬ G ⊆ X) :
    ∃ u ∈ 𝒢, u ⊆ X ∪ G ∧ ¬ u ⊆ X ∧ ¬ b ⊆ u := by
  by_contra! h'
  have := h.2 _ hG subset_union_left h'
  exact hGX (this ▸ subset_union_right)

end UnionClosed
