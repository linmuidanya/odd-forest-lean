# Proof coverage

The final results are in [OddForest/Classification.lean](OddForest/Classification.lean). Names below use the namespace `OddForest`. A long path has at least five vertices. All orders count vertices, and all copies are non-induced.

The proof works with the actual host throughout. A hypothetical exception is reduced first by the presence of a triple, then by the number of long components. Both inductions decrease the list length. For deletion of a triple at a nonspanning host, the smaller forest has order `N−3 ≤ n−4`. For deletion of an actual long component of order `2a+1`, the predecessor host has order `n−(2a+1)`. Both bounds in the maximum are available in the comparisons, so the predecessor may be on either side of the crossover.

## Checked results

| Scope | Declaration | Evidence |
|---|---|---|
| Every admissible forest and host | `classification_explicit`, `classification_spec`, `classification_maximum` | The theorem, its original specification, and a characterization in terms of actual avoiding colorings |
| Upper bound and forcing | `upper`, `sharp` | Contradiction via `reduce_to_five` and `HardCase.impossible`, followed by forcing at any larger palette |
| Every host regime | `clique_interval`, `tie_host`, `linear_interval` | For `A = 5b² + 4bq + q² − b − q`, the last clique host is `⌊A/(2b)⌋`, equality occurs at `2bn = A`, and the strict range starts at the next integer after the last clique host |
| All disjoint triples, every host | `all_triples` | `q ≥ 2`, `n ≥ 3q`, with cover size `q−1`. This is a corollary of the deletion proof |
| Three or four long paths, any number of triples | `at_most_four_long` | Uses `small_dense` and `DenseCut.alternating` after the triple reduction |
| At least five long paths | `HardCase.frame`, `Frame.impossible` | Includes exactly five. The predecessor field is obtained by well-founded descent in `minimal_long` |
| Lower bound, every forest and host in Theorem 1.1 | `attained`, `lower` | Both clique and cover colorings, with an explicit componentwise incidence charge |
| All spanning cases, including fully triple forests | `spanning` | Uniform cycle argument for odd order, even path grouping for even order |
| Even number of components and `4*n ≤ 5*N-6` | `evenPrefix` | Cuts a single even path, using the formalized Yuan bound |
| Any two components including a triple at every host | `pair_with_triple` | `two_odd_with_triple` and `two_triples`. The latter proves the two-copy base of companion Proposition 3.1 by an exterior edge exchange |
| All two-component forests at every host | `two_odd` | `two_odd_long` uses the two successor-loss estimates and the repeated-position bound in addition to the triple branch |

## Checked reductions

- `exact_iff` reduces the upper bound to exactly the forcing palette. `plateau_iff`, `linear_iff`, `tie_iff` distinguish the last weak clique host, first strictly linear host and integer equality.
- `minimum_bound` and `strict_density` implement the corrected Lemma 2.1 comparison by weighting both affine bounds. `cycle_range` implements the circumference interval for a forest with a longer component or at least five triples, subject to a hypothetical avoiding optimal representative. The proof uses the verified upstream `egCycle` and `kopylovCycle`.
- `dense_obstruction` uses a two-color host wedge and a dense cycle. `triple_not_last` excludes circumference `N-2` in the presence of a triple for `b ≥ 2`. `exterior_one` bounds the exterior representatives at circumference `N-3`.
- `twoOrders_bounds` gives a one-color gap for an arbitrary pair before the cycle reduction closes it.

## Actual triples

- `RemovedTriple.budgets` compares both palettes at `n-1` and `n-4`, including the equality case. `RemovedTriple.constraints` merges the deleted colors, takes the recovered copy on the actual subhost, and uses two remaining fresh spokes.
- `four_min_cycle` uses a block estimate and an elementary bound excluding two disjoint exterior triples. This discharges the small four-triple circumference case. `triple_at_one`, `triple_at_two`, and `triple_long` handle the other cycle lengths for `RemovedTriple.step`. At equality for four components, the center has at least four exterior contacts and their matched mates have none on the cycle.
- `reduce_to_long` proves that a failure would already occur for the list of components strictly longer than three at a nonspanning admissible host. This is an inductive implication and does not assume a classification of the reduced list.
- `at_most_two_long` is unconditional for every host and every forest having at most two components longer than a triple. In particular `all_triples` recovers Duo-Lei Wang's companion Proposition 3.1 at every host by a direct formal argument, with no assumed extremal theorem for triples.

## Removing the last cycle length

* `ThreeShifts`, `ShiftGrowth`, `LastDensity` give a direct replacement for the sumset step. Three forbidden translates from the shortest path of order `2a+3` force the representative crossing bound `(2a+2)T ≤ a k w` for a longest cycle of order `k=N−2` and `w≥4` exterior vertices.
* `Window` combines the clique and cover inequalities on the actual host by integer interpolation. `LossShape` implements the two successor losses, `Polynomials` and `EndMargins` certify the piecewise endpoint comparisons, and `LastFalse.long_not_last` (Lean name `OddForest.long_not_last`) rules out circumference `N−2` for **all** no-triple forests with at least three components. This covers either strict branch and equality and needs no shorter-forest premise.

## Exterior peeling and arbitrary odd-component deletion

* `Rim.peel` gives the policy for exterior edges by rooted path extension. `RimCharge` uses the neighbor spacing bound to charge matching edges. `short_spokes` forces at least b spokes for q=3,4 below the longest admissible cycle.
* `drop_budget` proves the exact smaller-host estimate after deleting an actual path of order 2a+1. `forbids_cut` proves that a complete cut with `a` designated vertices on one side and `a+1` vertices of degree at most `b` on the other is impossible if the smaller forest at n−(2a+1) is already classified. It permits one forbidden color after the predecessor is lifted.
* `SpokeExclusion`, `FullRows`, `StrictCut` and `Rigid` combine the two-vertex splice, the count of full isolated vertices, and a strict common-neighborhood estimate. `saturated_exclusion` excludes exactly b spokes when the cycle order is 2b+2 or 2b+3, using the actual shortest path predecessor. `small_reduction` leaves only b+1 spokes for q=3,4 in a minimal failure.

## All forests with at most four long components

* `BothSides`, `TrianglePay`, `Screen`, `SideData` and `Wide` produce the required sparse complement on a disjoint pair of sets in the remaining three- or four-component case.
* `Requests`, `Blocked` and `Seated` prove the Hall bound, including the two-slot equality case, and turn the resulting distinct representatives into actual disjoint paths in the graph.
* `OddForest.at_most_four_long` is unconditional for every admissible host and any number of triples. `OddForest.reduce_to_five` proves that an exception anywhere implies a smaller exception with at least five long components, no triples and correctly classified one-component deletions.

## Strict contact inequality at all remaining hosts

* `Twin` charges both successor sets in the original representative. In the first loss estimate, the backward successors outside the forward successors form an independent set, contributing another binomial term. `SpokeMargins` and `Contact` prove the contact threshold without any edge additions. `Frame` encodes the witness supplied by `HardCase.frame`.
* `Chord` first deletes `a+1` low-degree vertices and then another `a` vertices. The remaining palette still pays for the corresponding predecessor. A host chord can close an alternating path whose representatives avoid its color. `merge_rainbow` and `chord_restore` check the single merged color and reopen the cycle avoiding the obstructing edge. `Chain` consequently limits the number of vertices of total degree at most b with more than (J+a)/2 neighbors in a disjoint set of size J.
* `Bands` proves the separation of high exterior rows. `Borrow` charges incidences from disjoint neighborhoods, and `RaiseMargins` certifies the exact two-variable endpoints. `Frame.positive` proves p>b for every witness to minimal failure, using only the genuine shortest-component predecessor supplied by minimality. This argument replaces the auxiliary closure and its special projection cases for this inequality.

## Projection and retained order

* `HardCase.projection` proves that repeated pairs of common neighbors form a matching when a five-vertex component is available. The witness uses a complete 2-by-3 cut or an alternating five-cycle and its host closing color. `Projected.squares` and `Projected.tangent` prove division-free incidence inequalities.
* `Exterior` records the exact short and tall row deficits. The saturated alternating side with a single missing vertex uses the five-vertex predecessor only when its existence is proved. `Accounts`, `Occupied`, `Silent` and `Retained` give `OddForest.Frame.retained` on the actual host. Removing all short rows leaves strictly more vertices than the prescribed forest requires. The order proof combines the two palette inequalities directly, including equality at the crossover.

## Selecting the hubs and starting the packing

* `Selection`, `Rejoin` and `Billing` use a minimum induced exterior. The one-vertex exchange, both exact missing-edge identities, and the crossover rebate are kernel statements on the original graph. `Frame.ready` records the order, cover and degree budget.
* `Ready.start` supplies a compatible host triple for any prescribed set of at least the cover size of the exterior. If the retained exterior is a matching, the proof switches one representative edge and charges at most one lost crossing. `tight_slots` proves the resulting sufficient assignment condition.

## Hall obstructions and hub order

* `Shadow` charges every forbidden row for sets of slots at least as large as the exterior cover. For the remaining rows the pair-degree estimate treats a successor and a high row together. `HallBook` gives a uniform rebate argument on both sides of the crossover.
* `Ranked`, `SlotLoad`, `Positions` and `SmallSlots` prove the alternating rank order and incidence tests. At a failed gap both ranks have deficit at least the excess of the minimum degree. The gap endpoints occupy the middle interval of these ranks. Counting each hub at most twice on the excess above this threshold gives the uniform `HallBook.small` contradiction.
* `Frame.bank` and `Bank.bad` give the exact consequences of a failed assignment. The slot count must be at least four and the simultaneous raw and strong inequalities of `BadSize` must hold.

## Simultaneous assignment

* `Recruit` and `Obstacle` put the deleted short rows back into the assignment pool. A short row failing the selected slots pays through its missing spokes. Each other short row requires an extra failure in the retained set. The two charges give `Recruits.block`, including its additional inequality at large slot counts.
* `Normalize` and `Central` establish `Recruits.assign` uniformly. The rebate accounts for the actual host, including ties. In the final test the change of variables is `d = 3q − b`, `k = j − 2(b − q)`. For `x = max(0, b + 3q − 3 − m)` the comparison splits at `2x = 4d − 3k`. `bridge_pos` certifies the common lower bound by sums of nonnegative products. This discharge does not require a final low-degree projection.

## Completion

* `Starts` proves that the reduced block can be placed at one distinct start per component by sliding past intact blocks. Each unreduced block has at least two hubs, the seeded block at least one. In `Assemble`, `filled_copy` prepends the triple and checks the path edges and the global vertex list. `Recruits.finish` and `Recruits.fill` choose the appropriate representative and complete the separate components. `Frame.impossible` contradicts the last possible failure.
* `Classification` combines the two constructions with the resulting upper bound. `classification_explicit` takes just the component count, the lower bound and parity for each order, and the host size. `classification_maximum` proves attainability and the universal avoiding bound directly. `sharp` gives the first forcing palette and every larger one.
