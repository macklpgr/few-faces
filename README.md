# Edges and low-dimensional faces of centrally symmetric polytopes

A convex polytope is centrally symmetric if it is unchanged when every point x is replaced by −x. The cross-polytope (the octahedron in dimension three) is the simplest one. How few faces of a given dimension can such a polytope have?

> **Theorem.** Every centrally symmetric polytope of dimension d ≥ 2 has at least **2d(d−1) edges**. Only the cross-polytope has exactly that many and, in dimension three, the cube, up to linear maps.

This was conjectured by Ammann and Löh in [their work on minimal geodesics](https://arxiv.org/abs/2311.01626) (Remark 1.4). With their Theorem 1.3, which we have not checked, it follows that a closed Riemannian manifold with first Betti number b ≥ 1 has at least 2b² − b geometrically distinct minimal geodesics.

The paper also proves:

- For d ≥ 14 the next possible number of edges is 2d². The polytopes that attain it are described: a cross-polytope with one more pair of opposite vertices, each beyond exactly one facet.
- For k ≥ 2 and d ≥ 2²⁴k⁶2ᵏ the least number of faces of dimension k−1 is 2ᵏC(d,k), again only for the cross-polytope. The next value is 2ᵏC(d,k) + 2C(d,k−1), attained by the same polytopes as above.
- The second bound also holds for polytopes with 2(d+r) vertices if r ≥ 1 and d ≥ 1024kr.
- For fixed k, a polytope of dimension d with N = o(d²) vertices, symmetric or not, has at least (1−o(1)) (N/k) C(d,k−1) faces of dimension k−1.

For simplicial polytopes the bounds for symmetric polytopes are due to Stanley (1987). Here the faces can have any shape. The results are about single face numbers. Kalai's conjecture that the total number of faces is at least 3ᵈ stays open.

- [Revised paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Hexagon version history](https://hexagonmath.org/2612.10284) · [Interactive example](https://onlytheorems.com/paper/few-faces)
- [Theorem 1 in Lean](lean/FewFaces.lean) · [Axiom report](lean/audit.txt) · [First edition](https://github.com/macklpgr/few-faces/releases/tag/v1.0.0)
- Tests: [edges.cpp](check/edges.cpp), [constants.py](check/constants.py), [relations.py](check/relations.py), with their [output](check/output.txt)

## Check it yourself

**Lean checks Theorem 1 in full.** `FewFaces.ammann_loh` starts with a finite convex hull of full affine dimension in a real normed space of dimension d ≥ 2, invariant under negation. [Geometry.lean](lean/FewFaces/Geometry.lean) counts nonempty convex extreme subsets of affine dimension one. The generators can be redundant. A basis describes the invertible linear map in each equality case.

The proof in the revised Section 3 projects along the difference of two nonadjacent, nonopposite vertices. Their common image cannot be a vertex. At most one edge of the projection passes through that point, and likewise for its negative. [Projection.lean](lean/FewFaces/Projection.lean) lifts the remaining edges and counts those at the four original vertices separately. [Minimum.lean](lean/FewFaces/Minimum.lean) uses induction to reduce equality to at most d+1 antipodal pairs. [Circuit.lean](lean/FewFaces/Circuit.lean) handles the single linear relation and recovers the cube.

The second proof of Theorem 1 and the remaining results are written proofs. The arguments for the second edge count use results of Sanyal, Werner and Ziegler and of Whiteley. The Lean proof uses neither. The geodesic corollary depends on Ammann and Löh’s Theorem 1.3.

With elan installed, the package pins Lean and Mathlib to 4.37.1. From the repository root run

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Audit.lean | diff -u audit.txt -
LEAN_NUM_THREADS=1 lake env leanchecker --verbose FewFaces Audit
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose FewFaces
cd ..
```

The clean build passed. All 15 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay passed for all 18 local modules. The final command rechecked the imported proof closure in a fresh environment.

To rebuild the PDF from the release source ZIP, extract it into an empty directory and run `SOURCE_DATE_EPOCH=1798502400 tectonic main.tex` there. The release used Tectonic 0.17.0.

### Exact arithmetic tests

The original tests need Python 3.8 or later and a C++ compiler. To run them and compare the result with [the saved output](check/output.txt), use

```sh
sh check/all.sh
```

- `edges.cpp` computes the faces of about 14,000 special and random symmetric polytopes of dimension two to seven and checks the theorem on edges and the diagonal inequalities in its second proof.
- `constants.py` checks the finite list of cases for the second value (14 ≤ d ≤ 19), all numerical constants for k ≤ 200, and the bounds on expectations on six polytopes.
- `relations.py` checks the argument for polytopes with few vertices on random spaces of linear relations.

They are tests on small cases and do not replace the proofs.

## Who did what

AI systems run by Mack Grenfell did the mathematics and the writing. GPT-6.3 Astra in Codex found the theorems and the proofs and wrote the first drafts. Claude Opus 5.6 merged them into this paper, checked the proofs again line by line, added a few arguments and examples, found the connection with minimal geodesics and wrote the tests. A further instance of Claude Opus 5.6 read the paper as a referee.

For version 1.1.0, Codex agents found the projection argument, formalized Theorem 1 and reviewed the proof. [Hull.lean](lean/FewFaces/Hull.lean) adapts the recovery and exposure lemmas from [symmetric-polytope-faces v1.0.0](https://github.com/macklpgr/symmetric-polytope-faces/blob/v1.0.0/lean/Kalai/Hull.lean), also under the MIT licence.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
