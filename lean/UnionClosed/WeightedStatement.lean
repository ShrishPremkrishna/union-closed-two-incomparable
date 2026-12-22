import UnionClosed.Headline

/-!
# The weighted statement

This file was committed before the proof of the statement.

The members of `F` get nonnegative weights that do not decrease if the member becomes larger. If the
weights add up to one, they are an increasing probability law on `F`, and the conclusion says that
some point lies in a random member with probability at least one half. If all weights are one, this is
the local form in `Headline.lean`.
-/

open Finset

namespace UnionClosed

/-- **The weighted form.** The weights `p` are nonnegative and increasing on `F`. If among any three
irreducible members with a common point in a minimal nonempty member two are comparable, then the
members that contain some point of a minimal nonempty member have at least half of the weight. -/
def WeightedHeadline : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)) (p : Finset α → ℝ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A ≠ ∅) →
    (∀ b, MinimalMember F b → ∀ i ∈ b, TwoComparableAt F i) →
    (∀ A ∈ F, 0 ≤ p A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → p A ≤ p B) →
    ∃ b, MinimalMember F b ∧ ∃ i ∈ b, ∑ A ∈ F, p A ≤ 2 * ∑ A ∈ F with i ∈ A, p A

end UnionClosed
