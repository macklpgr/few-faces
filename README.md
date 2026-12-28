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

- The paper: [PDF](paper/main.pdf), [source](paper/main.tex), [Hexagon 2612.10284](https://hexagonmath.org/2612.10284), [interactive page](https://onlytheorems.com/paper/few-faces)
- Tests: [edges.cpp](check/edges.cpp), [constants.py](check/constants.py), [relations.py](check/relations.py), with their [output](check/output.txt)

## Check it yourself

The proofs are ordinary mathematics, and there is no formal proof. They use a theorem of Sanyal, Werner and Ziegler and one of Whiteley. The tests use exact arithmetic and need Python 3.8 or later and a C++ compiler. This runs all of them and compares the result with `check/output.txt`:

```sh
sh check/all.sh
```

- `edges.cpp` computes the faces of about 14,000 special and random symmetric polytopes of dimension two to seven and checks the theorem on edges and each inequality in its proof.
- `constants.py` checks the finite list of cases for the second value (14 ≤ d ≤ 19), all numerical constants for k ≤ 200, and the bounds on expectations on six polytopes.
- `relations.py` checks the argument for polytopes with few vertices on random spaces of linear relations.

They are tests on small cases and do not replace the proofs.

## Who did what

AI systems run by Mack Grenfell did the mathematics and the writing. GPT-6.3 Astra in Codex found the theorems and the proofs and wrote the first drafts. Claude Opus 5.6 merged them into this paper, checked the proofs again line by line, added a few arguments and examples, found the connection with minimal geodesics and wrote the tests. A further instance of Claude Opus 5.6 read the paper as a referee.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
