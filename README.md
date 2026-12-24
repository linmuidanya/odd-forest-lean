# Anti-Ramsey numbers of odd linear forests

A Lean 4 formalization of the exact anti-Ramsey classification for odd linear forests. The downloadable proof source archive remains unchanged and contains no manuscript. This online README uses GitHub-compatible mathematical formatting.

## Working manuscript

**[Download the AI-assisted working draft (PDF)](Odd-Linear-Forests-AI-Assisted-Working-Draft.pdf)**

**AI-assisted working draft.** Neither the manuscript nor the formalization has undergone human review. This material is made public on the basis of the author’s confidence in the separate machine-checked Lean result. A final manuscript will be released only after the author’s personal review.

A list `F : List Nat` records the numbers of vertices in the paths. Set `N = F.sum`, `q = F.length`, and `b = (N-q)/2-1`. For every `q ≥ 2`, every list of odd orders at least three, and every `n ≥ N`, the maximum number of colors of a coloring of the complete graph on `n` vertices avoiding a rainbow copy of `F` is

$$
1+\max(\binom{N-2}{2}, bn-\binom{b+1}{2}).
$$

## Statement and proof

The [final module](OddForest/Classification.lean) proves the following statement in namespace `OddForest`, with `EvenForest` open.

```lean
theorem classification_explicit (n : Nat) (F : List Nat)
    (hq : 2≤F.length) (horders : ∀ k∈F,3≤k ∧ k%2=1) (hn : F.sum≤n) :
    let b := (F.sum-F.length)/2-1
    antiRamsey n F=max (chooseTwo (F.sum-2)) (b*n-chooseTwo (b+1))+1
```

* `classification_maximum` proves existence of an avoiding coloring with this many colors and the upper bound for **every** avoiding coloring. `sharp` forces a rainbow copy with any larger palette.
* `clique_interval`, `tie_host`, and `linear_interval` give the weak clique range, equality at an integral crossover, and the entire strict linear range.
* `all_triples` proves the all-host statement for disjoint three-vertex paths. The two-component argument, triple induction, and the remaining long-component cases are recorded in [COVERAGE.md](COVERAGE.md).
* [DEPENDENCIES.md](DEPENDENCIES.md) records the graph model, published inputs, and attribution. The coverage concerns the exact classification and the statements identified in these ledgers.

## Reproduction

Run the following in this directory with Lean 4.37.0, Lake, and Git. The only external package is Duo-Lei Wang’s [even-forest-lean](https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416) at commit `9a969f527ebd725c7401e3369b31a91b4520e416`. Lake fetches it on the first build.

```sh
lake build
lake env lean Check.lean
lake env lean Dependencies.lean > dependencies.log
lake env leanchecker --fresh -v OddForest
```

[Check.lean](Check.lean) checks the formula again with both binomial coefficients expanded. A second example expands the coloring, the path lists, and the maximum property. The audit rejects omitted proof modules, new axioms, and any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound` in the loaded project and graph-library declarations. [Dependencies.lean](Dependencies.lean) traverses the exact theorem’s proof term. The last command replays the imported declarations in a fresh Lean kernel environment.
