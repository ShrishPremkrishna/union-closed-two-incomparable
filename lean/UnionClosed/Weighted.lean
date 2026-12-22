import UnionClosed.Irreducible
import UnionClosed.WeightedStatement

/-!
# Increasing weights

The average form holds for every up-set of `F`. An increasing weight is a sum of multiples of
indicators of up-sets, so the average form holds for it too.
-/

open Finset

namespace UnionClosed

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- If the sum of `g` over every up-set of `F` is nonnegative, then so is the sum of `p * g` over every
up-set, for all nonnegative increasing weights `p`. -/
lemma sum_mul_nonneg {F : Finset (Finset α)} {g : Finset α → ℝ}
    (hg : ∀ 𝒰 ⊆ F, (∀ A ∈ 𝒰, ∀ B ∈ F, A ⊆ B → B ∈ 𝒰) → 0 ≤ ∑ A ∈ 𝒰, g A)
    (𝒰 : Finset (Finset α)) (hU : 𝒰 ⊆ F) (up_closed : ∀ A ∈ 𝒰, ∀ B ∈ F, A ⊆ B → B ∈ 𝒰)
    (p : Finset α → ℝ) (nonneg : ∀ A ∈ 𝒰, 0 ≤ p A)
    (mono : ∀ A ∈ 𝒰, ∀ B ∈ 𝒰, A ⊆ B → p A ≤ p B) : 0 ≤ ∑ A ∈ 𝒰, p A * g A := by
  induction 𝒰 using Finset.strongInduction generalizing p with
  | H 𝒰 ih =>
    rcases 𝒰.eq_empty_or_nonempty with rfl | hne
    · simp
    -- subtract the smallest weight
    obtain ⟨M, hM, hmin⟩ := exists_min_image 𝒰 p hne
    have h1 := ih {A ∈ 𝒰 | p M < p A}
      ((filter_ssubset).2 ⟨M, hM, lt_irrefl _⟩) ((filter_subset _ _).trans hU)
      (fun A hA B hB hAB => by
        obtain ⟨hA, h⟩ := mem_filter.1 hA
        have hB' := up_closed A hA B hB hAB
        exact mem_filter.2 ⟨hB', h.trans_le (mono A hA B hB' hAB)⟩)
      (fun A => p A - p M) (fun A hA => sub_nonneg.2 (mem_filter.1 hA).2.le)
      fun A hA B hB hAB =>
        sub_le_sub_right (mono A (mem_filter.1 hA).1 B (mem_filter.1 hB).1 hAB) _
    have h2 : ∑ A ∈ 𝒰 with p M < p A, (p A - p M) * g A = ∑ A ∈ 𝒰, (p A - p M) * g A := by
      refine sum_subset (filter_subset _ _) fun A hA h => ?_
      have h3 : p A = p M := le_antisymm (not_lt.1 fun h' => h (mem_filter.2 ⟨hA, h'⟩)) (hmin A hA)
      rw [h3, sub_self, zero_mul]
    have h3 : ∑ A ∈ 𝒰, p A * g A = p M * ∑ A ∈ 𝒰, g A + ∑ A ∈ 𝒰, (p A - p M) * g A := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun A _ => by ring
    rw [h3, ← h2]
    exact add_nonneg (mul_nonneg (nonneg M hM) (hg 𝒰 hU up_closed)) h1

/-- **The weighted form.** Let `F` be a finite union-closed family with a nonempty member, and let the
weights `p` be nonnegative and increasing on `F`. Suppose that among any three irreducible members
with a common point in a minimal nonempty member, two are comparable. Then for some point of a minimal
nonempty member, the members that contain it have at least half of the weight. -/
theorem frankl_two_comparable_weighted (F : Finset (Finset α)) (p : Finset α → ℝ)
    (union_closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (nontrivial : ∃ A ∈ F, A ≠ ∅)
    (two : ∀ b, MinimalMember F b → ∀ i ∈ b, ∀ A B C, Irreducible F A → Irreducible F B →
      Irreducible F C → i ∈ A → i ∈ B → i ∈ C →
      A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B)
    (nonneg : ∀ A ∈ F, 0 ≤ p A) (mono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → p A ≤ p B) :
    ∃ b, MinimalMember F b ∧ ∃ i ∈ b, ∑ A ∈ F, p A ≤ 2 * ∑ A ∈ F with i ∈ A, p A := by
  have sub : irreducibles F ⊆ F := fun A hA => (mem_irreducibles.1 hA).1
  have generate := generate_irreducibles F
  -- a minimal member
  obtain ⟨X, hX, hXne⟩ := nontrivial
  obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.1 hXne
  obtain ⟨G, hG, hjG, -⟩ := exists_irreducible hX hj
  obtain ⟨b₀, hb₀, -⟩ := exists_minimal_subset (mem_irreducibles.2 hG) hG.2.1
  by_cases hone : ∃ b ∈ minimalGenerators (irreducibles F),
      ∀ i ∈ b, ∀ j ∈ b, ∀ A ∈ irreducibles F, i ∈ A → j ∈ A
  · -- all points of `b` lie in the same irreducible members: add `b` to the members without `b`
    obtain ⟨b, hb, hsame⟩ := hone
    have hbF := (minimalMember_of_mem hb).1
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 (minimalMember_of_mem hb).2.1
    refine ⟨b, minimalMember_of_mem hb, i, hi, ?_⟩
    have hdis : ∀ A ∈ {A ∈ F | i ∉ A}, Disjoint A b := by
      intro A hA
      obtain ⟨hAF, hiA⟩ := mem_filter.1 hA
      refine disjoint_left.2 fun k hk hkb => hiA ?_
      obtain ⟨B, hB, hkB, hBA⟩ := exists_irreducible hAF hk
      exact hBA (hsame k hkb i hi B (mem_irreducibles.2 hB) hkB)
    have hinj : Set.InjOn (· ∪ b) ({A ∈ F | i ∉ A} : Finset (Finset α)) := fun A hA B hB h => by
      have h2 : (A ∪ b) \ b = (B ∪ b) \ b := congrArg (· \ b) h
      rwa [union_sdiff_cancel_right (hdis A hA), union_sdiff_cancel_right (hdis B hB)] at h2
    have h1 : ∑ A ∈ F with i ∉ A, p A ≤ ∑ A ∈ F with i ∈ A, p A := by
      calc ∑ A ∈ F with i ∉ A, p A ≤ ∑ A ∈ F with i ∉ A, p (A ∪ b) := sum_le_sum fun A hA =>
            mono A (mem_filter.1 hA).1 _ (union_closed A (mem_filter.1 hA).1 b hbF) subset_union_left
        _ = ∑ A ∈ ({A ∈ F | i ∉ A} : Finset _).image (· ∪ b), p A := (sum_image hinj).symm
        _ ≤ ∑ A ∈ F with i ∈ A, p A := by
            refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A hA _ =>
              nonneg A (mem_filter.1 hA).1
            obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
            exact mem_filter.2 ⟨union_closed B (mem_filter.1 hB).1 b hbF, mem_union_right _ hi⟩
    have h2 := sum_filter_add_sum_filter_not F (fun A => i ∈ A) p
    linarith
  · push Not at hone
    have : Nonempty α := ⟨j⟩
    choose! x hx y hy A hA hxA hyA using hone
    set ℬ := minimalGenerators (irreducibles F)
    -- the average form says that `g` has a nonnegative sum over every up-set
    let g : Finset α → ℝ := fun X =>
      ∑ b ∈ ℬ, ((if x b ∈ X then 1 else 0) + (if y b ∈ X then 1 else 0) - 1)
    have hg : ∀ 𝒰 ⊆ F, (∀ A ∈ 𝒰, ∀ B ∈ F, A ⊆ B → B ∈ 𝒰) → 0 ≤ ∑ X ∈ 𝒰, g X := by
      intro 𝒰 hU hup
      have h := average F (irreducibles F) union_closed sub generate
        (fun b hb i hi A hA B hB C hC => two b (minimalMember_of_mem hb) i hi A B C
          (mem_irreducibles.1 hA) (mem_irreducibles.1 hB) (mem_irreducibles.1 hC)) x y
        (fun b hb => ⟨hx b hb, hy b hb, A b, hA b hb, fun h => hyA b hb (h.1 (hxA b hb))⟩) 𝒰 hU hup
      have h' : (#ℬ * #𝒰 : ℝ) ≤
          ∑ b ∈ ℬ, ((#{A ∈ 𝒰 | x b ∈ A} : ℝ) + #{A ∈ 𝒰 | y b ∈ A}) := by exact_mod_cast h
      have h2 : ∑ X ∈ 𝒰, g X =
          ∑ b ∈ ℬ, ((#{A ∈ 𝒰 | x b ∈ A} : ℝ) + #{A ∈ 𝒰 | y b ∈ A}) - #ℬ * #𝒰 := by
        rw [sum_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_sub_distrib, sum_add_distrib, sum_boole, sum_boole, sum_const, nsmul_one]
      linarith
    have h := sum_mul_nonneg hg F (Subset.refl F) (fun _ _ B hB _ => hB) p nonneg mono
    have h3 : ∑ X ∈ F, p X * g X = ∑ b ∈ ℬ, (∑ A ∈ F with x b ∈ A, p A +
        ∑ A ∈ F with y b ∈ A, p A - ∑ A ∈ F, p A) := by
      simp only [g, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun X _ => ?_
      split_ifs <;> ring
    rw [h3] at h
    obtain ⟨b, hb, h⟩ := exists_le_of_sum_le (f := fun _ => (0 : ℝ))
      (g := fun b => ∑ A ∈ F with x b ∈ A, p A + ∑ A ∈ F with y b ∈ A, p A - ∑ A ∈ F, p A)
      ⟨b₀, hb₀⟩ (by rw [sum_const_zero]; exact h)
    refine ⟨b, minimalMember_of_mem hb, ?_⟩
    by_cases h1 : ∑ A ∈ F, p A ≤ 2 * ∑ A ∈ F with x b ∈ A, p A
    · exact ⟨x b, hx b hb, h1⟩
    · exact ⟨y b, hy b hb, by linarith⟩

/-- The statement fixed in `WeightedStatement.lean`. -/
theorem weightedHeadline : WeightedHeadline := fun _ _ F p => frankl_two_comparable_weighted F p

end UnionClosed
