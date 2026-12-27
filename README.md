# Maximum locally irregular graphs of nontriangular order

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology. No funding was received.

For every nontriangular integer n ≥ 3, take all simple undirected graphs on n vertices whose adjacent vertices have unequal degrees and whose edge count is largest subject to this condition. We give an inverse construction, a test of ordinary graph isomorphism and the exact number of isomorphism classes. All three conclusions refer to the same family. The deletion optimum and the cut identities are due to Ethan Z. Y. Luo. See the [paper](paper/main.pdf) for references, the derivation and complexity qualifications.

## Run the algorithms

From the repository root, use Python 3.12 with only the standard library.

```sh
python3 -IB python/extremal.py 4 5 8
bash python/test.sh
```

In the Python directory, import extremal. Use budget(n), profiles(budget(n)), IndexedRealizations(profile), encode(n,H), isomorphism(n,H,K), and unlabeled(n). H and K are deletion graphs, represented as sets of ordered integer pairs with smaller endpoint first. Use invert(n,G) for a graph in the original formulation. The row method rank takes a completion on the prescribed classes. The result of unrank uses those classes. Indexing starts at zero. The independent oracles enumerate only small controls and are not called by the algorithms. At orders 4 and 5 there are respectively 4 and 70 labeled optima in 1 and 2 orbits. Order 3 is an out-of-domain control.

## Check the proof

The toolchain is Lean 4.33.1. Use the locked mathlib commit and its built dependencies. With a fresh installation, run the following in lean to obtain the packages and mathlib cache.

```sh
lake exe cache get
python3 -IB check.py ../fresh-check .lake/packages
```

Alternatively, supply the directory of a matching prebuilt package set as the second argument. The first argument must not exist. The checker copies the sources, verifies dependency revisions and tracked files, builds each original module in dependency order with one worker, audits the explicit declaration list and replays every module with leanchecker. A byte comparison against the reference type and axiom transcript is strict. A differing transcript requires inspection. No local project object cache is needed. The reference platform is Linux aarch64. Dependencies are trusted at the locked revisions. The proof does not require the Python results.

## Statement map

* Graph, Cut, Bridge and Upper derive the graph constraints, including the exceptional lower bound. Extremal, Translate, Balance, Allocation, Ready and ThreeCase supply the matching construction. Optimum proves fixed_order. Scan, Shapes and Size cover the scalar scan and size bounds.
* Profiles.good and Profiles.characterization in the P29 namespace bridge the filters. Ranking proves coeff_L, numbering, the inverse laws and exhaustive. The ordered edge list in Lean can differ from the Python order. Each uses the order consistently in both directions.
* Three, AutoIso and Masked establish the compatible-row criterion and two Boolean tests. Force, Rotation and Stabilize treat the optional reductions. The Lean decision procedure needs no refinement. Standard connects the canonical graph to class permutations.
* Quotients proves the equivalence of the original isomorphism quotient with the disjoint sum of row quotients. Orbits, Cycles, Row, Families, Chart, PartitionRow and Active establish the fixed-set coefficient, conjugacy weights and removal of trivial classes. Main29 combines these as P29.Profiles.classification. Canonical (P29.Profiles.solveOriginal of type P29.Profiles.Original) independently assigns the construction, bit-set test and count to an expanded statement.
* Supplement proves P29.Profiles.extended_result of type P29.Profiles.Extended. This includes the main contract, the labelled count from Labelled, the five-class bound and the fixed-class counts for both rows at order 8 from EightRows and EightCounts. ExactCut proves the identity with both missing high edges and mixed low edges counted.
* The controlled finite examples include SmallGraphs, Tables, Controls and separate test modules. Audit records the listed definitions and theorems. Lean checks the mathematics. The Python program and its performance are not formally verified.

## Manuscript and rights

Run sh paper/build.sh with pdfLaTeX and the standard AMS, graphics, geometry, booktabs, microtype and hyperref packages. The source includes a small typeset disclosure in disclosure.pdf. The original code is distributed under the Apache License 2.0. The article and its typesetting files are copyright Bowen Zuo and Xiaojuan Luo, distributed here with the authors' permission. The software license does not cover the article. The dependencies retain their own licenses.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
