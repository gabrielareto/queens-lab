# Finite certificate at order 11

Run in this directory with Lean 4.37.1 and its bundled standard library.

```sh
lean --version
lean -DwarningAsError=true Width11.lean
```

The same source also passed on Lean 4.33.1. The checks use no Mathlib, native decision procedure, or custom axiom. The checked declarations and their dependencies are recorded in `verification.txt`. A successful invocation exits with code zero. The order and subset of standard Lean axioms printed can vary by version.

## Statement map

The reference is D. Mikhailovskii (2018), [New explicit solution to the N-Queens Problem and its relation to the Millennium Problem](https://arxiv.org/pdf/1805.07329v1), pp. 2–3, 6, 8. All declarations are in namespace `Width11`.

- `Board n` uses coordinates 0 through n−1. `Legal` checks distinct values, sums, and differences at every pair of distinct arguments. An injective self-map of this finite set is a permutation. The two lists `f` and `g` become (5,3,8,6,11,2,10,7,9,4,1) and (11,6,2,10,1,4,8,3,9,7,5) after adding one. The latter is checked to be the two-sided inverse.
- `Composite` uses Definition 2.2, allowing each inner index to have its own outer board. With the `generalized` flag false, the outer boards must coincide as in Definitions 2.1 and 3.1. The conjecture uses this ordinary composition. The theorem `irreducible` covers both choices of the flag at 10 and 11. The proof uses only factorization and impossibility at order 2.
- `Fits` and `WidthLE` encode Definitions 1.3–1.5. A nondecreasing map into r ordered labels specifies at most r intervals by its nonempty fibers. Conversely, label the consecutive pieces in order. Each label has separate affine parameters for the two index classes. Adding one to the stored input, output and slope restores the paper's convention. The intercept already ranges from 0 to n. Unused labels and empty classes impose no equation.
- `Generates h f` maps the graph of h to that of f by optionally swapping coordinates and independently reversing each coordinate. `from_orbit` and `orient_generates` check both directions for this witness. `Fundamental` requires such coverage of every solution as in Definition 3.3, without any requirement of unique representatives.
- `exact_width` proves that every orientation is legal, generates f, has width at most five, and admits no representation with fewer pieces. The lower bound forces different labels at four successive pairs of odd indices, reversed if needed. The upper bound supplies explicit parameters on pieces of lengths 2,2,2,2,3 or in reverse order.
- `counterexample` collects both irreducibility conditions, legality, and exclusion of every representative of width at most four. `refutation` proves the negation of `Conjecture34` restricted to orders greater than three. This suffices for the unrestricted conjecture.

This certificate addresses the finite counterexample. It does not formalize minimality of 11, order 17, any distributional result, or the separate existence theorem for a single solution of width at most three. The correspondence between Lean definitions and the original prose remains a matter for mathematical review.
