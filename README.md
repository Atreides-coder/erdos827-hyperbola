# Thirteen points on a rectangular hyperbola

Take thirteen points on the curve $xy=1$ in the Euclidean plane. Suppose that no three are collinear and no four are concyclic. Five of the points can always be chosen so that their ten triangles have pairwise distinct circumradii. Twelve points can fail, making thirteen the smallest number that guarantees such a choice. Euclidean similarities preserve equality of circumradii and carry the result to every nondegenerate rectangular hyperbola.

This answers a special case of Erdős problem 827. In the unrestricted plane, the twelve-point example gives the lower bound $n_5\ge 13$. Determining the unrestricted value remains open. [Erdős problem 827](https://www.erdosproblems.com/827) · [Martínez and Roldán-Pensado, *Points defining triangles with distinct circumradii*](https://doi.org/10.1007/s10474-014-0443-z)

## The two bounds

Write a point on the curve as $(t,1/t)$. If the squared parameters of three distinct points are $x,y,z$, their circumradius satisfies

$$
4R^2=\frac{(1+xy)(1+xz)(1+yz)}{xyz}.
$$

Among thirteen points, seven lie on the same branch. Their squared parameters are distinct. A product of four of these parameters equal to one would put four points on a circle. After sorting the parameters, the signs of the sums of four logarithms constrain the possible ties among triangle scores. Assuming every five points contain a tie leads to a finite list of cases. Reciprocal symmetry pairs the ten remaining sign patterns, and checked certificates exclude the five representatives.

For the lower bound, the construction chooses six distinct positive squared parameters and takes points with both signs of each square root. A five-point choice containing a sign pair has a repeated circumradius. Four prescribed triangles with equal scores ensure a repetition also occurs when all five squared parameters are different. An intermediate value argument establishes existence of the parameters, and interval inequalities verify general position.

## Formal statement and verification

The declaration compared by Palomar is `RectangularHyperbola.sharp_threshold`. [Challenge.lean](Challenge.lean) gives its mathematical statement. [Solution.lean](Solution.lean) supplies the proof. The [Comparator configuration](comparator.json) permits `propext`, `Classical.choice`, and `Quot.sound`.

From a checkout with the pinned Lean toolchain installed, run the following to build the two modules.

```sh
lake build Challenge Solution
```

The [Palomar preflight workflow](.github/workflows/palomar.yml) runs the upstream full verifier on the selected commit. In GitHub Actions choose **Palomar preflight → Run workflow** and select your relationship to the work. The run produces a preflight report for that commit. Formal submission and registration are handled by the [Palomar submission service](https://submit.palomar-registry.org/).

## Provenance and review

Times below are UTC. The two proofs of the upper bound use different arguments.

| Date and time | Public record |
| --- | --- |
| 2026-12-02 10:24 | Atreides-coder published a Lean proof of the twelve-point obstruction and the unrestricted planar lower bound. [Note 953358](https://lefttosolve.com/api/desk/board?problem=Erdos827.erdos_827&since=953357) |
| 2026-12-02 10:50 | Atreides-coder published a reduction of the upper bound to a seven-parameter problem and Lean proofs covering 100 of 352 candidate sign patterns. [Note 955886](https://lefttosolve.com/api/desk/board?problem=Erdos827.erdos_827&since=955885) |
| 2026-12-02 21:34 | evstki announced the same sharp curve threshold of thirteen. The announcement reports a divided-difference argument with an exact Python certificate for the seven-parameter step, together with Lean checks of the divided-difference identity, earlier geometry and the lower bound. [Note 1019935](https://lefttosolve.com/api/desk/board?problem=Erdos827.erdos_827.variants.n_five_le&since=1019934) |
| 2026-12-03 03:40 | Atreides-coder published the complete Lean proof using score comparisons. The pinned archive includes sources, a hash manifest and instructions to replay the original Lean 4.33.1 development. [Note 1046647](https://lefttosolve.com/api/desk/board?problem=Erdos827.erdos_827&since=1046646) · [Original commit](https://github.com/Atreides-coder/open-math-agents/tree/5a868333f6c9cab53609dfb27810aebadd884995/research/erdos827/thirteen) |

Atreides-coder directed the project. OpenAI Codex agents contributed the mathematical research, computational searches, certificate generation, Lean proofs, source port and review of the statements. The original development was rebuilt from source and checked with a separate Lean kernel replay. [Formalization metadata](formalization.yaml)
