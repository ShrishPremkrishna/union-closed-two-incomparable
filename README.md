# Union-closed families with two incomparable irreducible members through a point

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 5 pages)](paper/union-closed.pdf) · [LaTeX source](paper/union-closed.tex) · [Lean proof](lean/README.md)

Frankl's union-closed sets conjecture says that in every finite union-closed family with a nonempty member, some point lies in at least half of the members. Call a nonempty member *irreducible* if it is not a union of smaller members. The paper proves the conjecture when **among any three irreducible members with a common point, two are comparable** (one contains the other). Any number of irreducible members may pass through a point.

It is enough to assume this for the points of the minimal nonempty members, and then one of these points lies in at least half of the members.

This unites two known cases: at most two irreducible members through each point (Knill 1994), and all irreducible members on two chains in total, which follows from the theorem for lattices of breadth two (Joshi and Waphare 2019; Abdollahi, Woodroofe and Zaimi 2017). It does not contain all lattices of breadth two. It also does not contain the case of at most three irreducible members through each point, which [Mira](https://github.com/Mira-Cult/math/blob/e0f9cb2e/notes/combinatorics/union-closed-families/manuscripts/three-generators.md) treats.

The result also holds with weights: under every probability law on the family that is increasing under inclusion, some point lies in the random member with probability at least one half. For all families together, this weighted form is equivalent to Frankl's conjecture ([Estereg](https://github.com/Estereg/math-results/tree/main/frankl-lean), November 2026, with a Lean proof that we have not checked). That is a statement about all families at once, so it does not by itself give the weighted form under the condition used here.

**Formal proof.** Lean checks both theorems and the corollary with weights completely.

**Provenance.** AI systems (Anthropic Claude and OpenAI Codex) found the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` rebuilds the paper. Licences: [CC BY 4.0](LICENSE-PAPER.txt) for the paper, [MIT](LICENSE-CODE.txt) for the Lean code.
