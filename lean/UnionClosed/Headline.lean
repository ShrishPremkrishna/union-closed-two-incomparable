import Mathlib

/-!
# The statement without generators

This file was committed before the proof of the statement. The statements with generators are in
`Statement.lean`.

A nonempty member of `F` is *irreducible* if it is not a union of smaller members of `F`. The minimal
nonempty members are irreducible.
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α]

/-- The set `A` is a nonempty member of `F` and not the union of the members of `F` that are properly
contained in `A`. -/
def Irreducible (F : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ F ∧ A ≠ ∅ ∧ ({B ∈ F | B ⊂ A}).biUnion id ≠ A

/-- The set `b` is a minimal nonempty member of `F`. -/
def MinimalMember (F : Finset (Finset α)) (b : Finset α) : Prop :=
  b ∈ F ∧ b ≠ ∅ ∧ ∀ A ∈ F, A ≠ ∅ → A ⊆ b → A = b

/-- Among any three irreducible members of `F` that contain the point `i`, two are comparable. -/
def TwoComparableAt (F : Finset (Finset α)) (i : α) : Prop :=
  ∀ A B C, Irreducible F A → Irreducible F B → Irreducible F C → i ∈ A → i ∈ B → i ∈ C →
    A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B

/-- **The headline.** If among any three irreducible members with a common point two are comparable,
then some point lies in at least half of the members. -/
def Headline : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A ≠ ∅) →
    (∀ i, TwoComparableAt F i) →
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A}

/-- **The local form of the headline.** The condition is only needed at the points of the minimal
nonempty members, and one of these points lies in at least half of the members. -/
def LocalHeadline : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A ≠ ∅) →
    (∀ b, MinimalMember F b → ∀ i ∈ b, TwoComparableAt F i) →
    ∃ b, MinimalMember F b ∧ ∃ i ∈ b, #F ≤ 2 * #{A ∈ F | i ∈ A}

end UnionClosed
