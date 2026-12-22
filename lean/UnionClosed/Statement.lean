import Mathlib

/-!
# The statements

This file was committed before the proofs. It says what the formalization has to show.

Frankl's union-closed sets conjecture: if a finite family `F` of finite sets is closed under unions
and has a nonempty member, then some point lies in at least half of the members of `F`.

There is a subfamily `𝒢` of `F`, the *generators*, such that every member of `F` is a union of
members of `𝒢`. The condition is that among any three generators through a point, one contains
another. It does not matter whether the empty set belongs to `F` or to `𝒢`.

`UnionClosed/Main.lean` proves the statements and writes them out again in full.
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α]

/-- Among any three generators through the point `i`, one contains another. In other words, no three
pairwise incomparable generators contain `i`. -/
def WidthTwoAt (𝒢 : Finset (Finset α)) (i : α) : Prop :=
  ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, ∀ C ∈ 𝒢, i ∈ A → i ∈ B → i ∈ C →
    A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B

/-- The inclusion-minimal nonempty generators. -/
def minimalGenerators (𝒢 : Finset (Finset α)) : Finset (Finset α) :=
  {b ∈ 𝒢 | b ≠ ∅ ∧ ∀ A ∈ 𝒢, A ≠ ∅ → A ⊆ b → A = b}

/-- **The plain form.** Frankl's conjecture holds if no point lies in three pairwise incomparable
generators. -/
def PlainForm : Prop :=
  ∀ (α : Type) [DecidableEq α] (F 𝒢 : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A ≠ ∅) →
    𝒢 ⊆ F → (∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id) →
    (∀ i, WidthTwoAt 𝒢 i) →
    ∃ i, #F ≤ 2 * #{A ∈ F | i ∈ A}

/-- **The local form.** The condition is only needed at the points of the minimal generators, and one
of these points lies in at least half of the members of `F`. -/
def LocalForm : Prop :=
  ∀ (α : Type) [DecidableEq α] (F 𝒢 : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A ≠ ∅) →
    𝒢 ⊆ F → (∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id) →
    (∀ b ∈ minimalGenerators 𝒢, ∀ i ∈ b, WidthTwoAt 𝒢 i) →
    ∃ b ∈ minimalGenerators 𝒢, ∃ i ∈ b, #F ≤ 2 * #{A ∈ F | i ∈ A}

/-- **The average form.** Let every minimal generator `b` contain two points `x b` and `y b` that do
not lie in the same generators. In every up-set `𝒰` of `F`, these points lie on average in at least
half of the members. -/
def AverageForm : Prop :=
  ∀ (α : Type) [DecidableEq α] (F 𝒢 : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    𝒢 ⊆ F → (∀ A ∈ F, ∃ S ⊆ 𝒢, A = S.biUnion id) →
    (∀ b ∈ minimalGenerators 𝒢, ∀ i ∈ b, WidthTwoAt 𝒢 i) →
    ∀ x y : Finset α → α,
    (∀ b ∈ minimalGenerators 𝒢, x b ∈ b ∧ y b ∈ b ∧ ∃ A ∈ 𝒢, ¬(x b ∈ A ↔ y b ∈ A)) →
    ∀ 𝒰 ⊆ F, (∀ A ∈ 𝒰, ∀ B ∈ F, A ⊆ B → B ∈ 𝒰) →
    #(minimalGenerators 𝒢) * #𝒰 ≤
      ∑ b ∈ minimalGenerators 𝒢, (#{A ∈ 𝒰 | x b ∈ A} + #{A ∈ 𝒰 | y b ∈ A})

end UnionClosed
