# Dependencies and attribution

## Mathematical statement

The formal classification is proved in the root theorem. The comparison of the two palette bounds is formalized as `OddForest.minimum_bound` and `OddForest.strict_density`.

The graph model is [EvenForest.Basic](https://github.com/linmuidanya/even-forest-lean/blob/9a969f527ebd725c7401e3369b31a91b4520e416/EvenForest/Basic.lean). A host coloring assigns natural numbers to the unordered pairs of distinct vertices in `Fin n`. A copy has one list of vertices for each prescribed order. The flattened vertex list must have no repetitions. The colors of all consecutive pairs from all lists together must have no repetitions. The number of colors counts distinct values on the whole host. `classification_maximum` exhibits a coloring at the formula and bounds every avoiding coloring by that number. `sharp` gives the forcing convention one color higher.

## Imported proof terms

All declarations in the table are in the namespace `EvenForest` of Duo-Lei Wang’s [even-forest-lean at the pinned revision](https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416). Each has a Lean proof there. [Dependencies.lean](Dependencies.lean) checks that they are reached from `OddForest.classification_explicit` and lists the project and upstream constants reached through types and values. Some inputs occur transitively through the single-even-path theorem.

| Result or method | Declarations | Source module |
|---|---|---|
| Erdős–Gallai bounds on paths and cycles | `egPath`, `egCycle` | Bounds |
| Kopylov’s circumference bound and path-to-cycle estimate | `kopylovCycle`, `kopylovPathCycle` | Bounds, Vines |
| Ore’s degree-sum criterion and the dense Hamiltonian case | `ore`, `denseHamilton` | Bounds, Blocks |
| Hall’s theorem for distinct representatives | `hall` | Bounds |
| Yuan’s single even path of order `2m`, with `m ≥ 3` and `n ≥ 2m` | `yuanEvenPath` | Appendix |
| Füredi–Kostochka–Luo–Verstraëte, [odd circumference stability](https://arxiv.org/abs/1704.02866), odd forms of Theorem 2.3 and Lemmas 3.1 and 4.6 | `fklvStability`, `fklvLift`, `fklvDense` | Stability, Bounds |
| Dense Dirac equality analysis in the stability proof | `diracDense` | DiracEquality |
| Edmonds’ partition formula specialized to graph edges and colors | `partitionFormula` | Bounds |
| Akbari–Alipour and Suzuki rainbow spanning-tree criterion | `spanningCriterion` | Bounds |

The trace follows the main theorem through `evenPrefix` to `yuanEvenPath`. The upstream theorem for a pair of even paths appears in an auxiliary argument. The final classification’s trace uses neither that pair formula nor an upstream classification for odd forests. The [upstream coverage ledger](https://github.com/linmuidanya/even-forest-lean/blob/9a969f527ebd725c7401e3369b31a91b4520e416/COVERAGE.md) gives the source locations of its proofs.

## Other sources

* Duo-Lei Wang, *Anti-Ramsey Numbers of kP₃ ∪ tP₂*, companion Proposition 3.1. The all-triples statement is proved here as `OddForest.all_triples`. The general proof uses the same two-component base and deletion step. The companion supplies no premise.
* Fang, Győri, Lu and Xiao, [On the anti-Ramsey number of forests](https://doi.org/10.1016/j.dam.2020.08.027), *Discrete Applied Mathematics* 291 (2021), 129–142. Proposition 1 supplies the constructions proved directly in [Basic.lean](OddForest/Basic.lean). Corollary 1 gives the eventual all-odd formula and is background.
* Gilboa and Roditty, [Anti-Ramsey numbers of graphs with small connected components](https://arxiv.org/abs/1310.4331), remark after Corollary 4.3. The all-triples prediction uses the forcing convention. The all-host proof here does not assume it.

## Audit scope

The dependency trace records the two project namespaces. [Check.lean](Check.lean) separately collects the transitive axioms of every declaration in all loaded proof modules from both projects, including generated and private declarations. It rejects an added axiom or any dependency outside the three standard axioms named in the README. The kernel replay checks the compiled proofs independently of the arithmetic script in the manuscript archive.
