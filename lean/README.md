# Lean proofs

Lean 4.37.0-rc2 with mathlib v4.37.0-rc2. All results of the [paper](../paper/union-closed.pdf) are proved completely.

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, first part | `frankl_two_comparable` | `Irreducible` |
| Theorem 1, second part | `frankl_two_comparable_local` | `Irreducible` |
| The same for any generating family | `width_two`, `width_two_local` | `Main` |
| Theorem 2 (average) | `average` | `Main` |
| Corollary 3 (increasing weights) | `frankl_two_comparable_weighted` | `Weighted` |
| Lemma 4 (antichains), with Hall's theorem | `card_le_card_below`, `exists_matching` | `Antichain` |
| Lemma 5 (saturated sets are many) | `card_le_card_saturated` | `Saturated` |
| Lemma 6 (a new generator) | `exists_new` | `Saturated` |
| Lemma 7 (the inequality for one set) | `card_saturated_le` | `Main` |

- The statements are in [Headline.lean](UnionClosed/Headline.lean) (Theorem 1), [Statement.lean](UnionClosed/Statement.lean) (the forms with generators, among them Theorem 2) and [WeightedStatement.lean](UnionClosed/WeightedStatement.lean) (Corollary 3). They were committed before their proofs and have not changed.
- `exists_matching` needs the condition on three generators only when one of them is in the antichain. Lemmas 5 and 6 need no condition on the generators.
- The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound` and nothing else. There is no `sorry`, no added axiom, no `native_decide` and no computation.

## Check

With [Elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get        # prebuilt mathlib, several GB
lake build
lake env lean UnionClosed/Audit.lean
```

The last command should print `audit.txt`. With a prebuilt mathlib elsewhere, this does a clean build with warnings as errors and compares the audit:

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

AI systems wrote these proofs. No person has checked them.
