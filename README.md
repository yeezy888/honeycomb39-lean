# Non-coverability of the honeycomb at spacing 2/√39

[Zi Ye](https://orcid.org/0009-0005-2698-2932) and [Weiqi Tao](https://orcid.org/0009-0002-1121-4015)

[Preprint in English and Chinese](https://doi.org/10.5281/zenodo.25285014) · [Version 2.0.0](https://github.com/yeezy888/honeycomb39-lean/tree/v2.0.0) · [MIT license](LICENSE) · [Citation](CITATION.cff)

No family of closed unit disks with disjoint interiors covers the vertices of the regular hexagonal tiling of edge length 2/√39. Disk centres are arbitrary and tangencies are allowed. The statement in the original scale is [`Honey.not_coverable`](Honeycomb39.lean).

For the expanding rectangular blocks in the paper, let α∗ be the supremum, over all packings, of the upper limiting covered proportion. The theorem [`Honey.Block.alpha_bounds`](Frequency.lean) gives

$$
\frac{25}{26}\leq \alpha_\ast \leq \frac{75\sqrt{3}}{131}<1.
$$

The lower bound is attained as a limit by an explicit periodic packing. The upper bound holds for all packings. The exact value of α∗ remains undetermined.

## Context and scope

Kittipassorn, Phetmak and Sriamorn [formulated the endpoint problem](https://arxiv.org/html/2611.16894v1#S7) and established the single-disk maximum of 26, the density criterion and the rigidity result used in the first proof. Their work follows the periodic constructions of [Phetmak, Nuntasombat and Fakcharoenphol](https://arxiv.org/abs/2607.19764v2). The paper gives a classification of the extremal centres, a contact obstruction, a periodic partial covering and a quantitative area bound for arbitrary packings.

The formalization proves Theorem 1 by the area argument, both bounds in Theorem 3 and the finite deficits in Corollary 10. The alternative proof in §3.1 using external rigidity, the interval corollary and the compactness discussion are outside its scope. We thank the Lean and mathlib communities for the proof assistant, library and checking tools. OpenAI Codex assisted with the mathematics, formalization and documentation. The authors manually checked the arguments and calculations and take responsibility for the work.

## Reproduction

Use Git, Bash and Lean's toolchain manager with `lake` on the search path. Run these commands in the directory containing this file. Keep the supplied `lake-manifest.json`. Lean and mathlib are pinned to v4.31.0. The mathlib revision is `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. The archive excludes the dependency cache.

```sh
lake exe cache get
lake build
FRESH=1 bash check.sh
```

The build target includes all eight modules. The script compiles each file with `--trust=0` into `build/`, checks all 42 axiom reports from `Audit.lean` and runs `leanchecker` on the project modules. With `FRESH=1` it additionally runs `leanchecker -v --fresh Audit` to replay the imported environment. The reported axiom sets are subsets of `propext`, `Classical.choice` and `Quot.sound`. Finite computations use kernel reduction.

Three local runs with identical sources and pinned dependencies are recorded here.

- [Lake build](lakebuild.log) compiled the eight project modules using cached mathlib dependencies.
- [Default check](lake-check.log) used the Lake environment and the module replay.
- [Full replay](verification.log) used the same pinned toolchain and compiled dependencies, with `PREPARED_LEAN=1` and `FRESH=1`. The prepared environment supplied the executables on `PATH` and the compiled dependencies on `LEAN_PATH`. The final line records successful completion.

## Map of the proof

| Result | Declaration |
| --- | --- |
| Non-coverability for arbitrary centres at unit radius | `Honey.not_coverable` |
| Bound of 26, equality at P | `Honey.Orbit.capacity`, `Honey.Orbit.at_P` |
| Equality orbit and arithmetic characterization | `Honey.Orbit.equality_iff`, `Honey.Orbit.congruences_iff` |
| Lemma 5 for arbitrary packings | `Honey.Orbit.contact_bound` |
| Finite version with disjointness only from the central disk | `Honey.touch_le_four` |
| Lemma 6 for pairwise disjoint assignments | `Honey.Short.checked`, `Honey.close_le_four` |
| At most six neighbours and the two circular caps | `Honey.near_le_six`, `Honey.cap_near`, `Honey.cap_far` |
| Corrected area of a full cell and Proposition 9 | `Honey.cell_gain`, `Honey.packing_bound` |
| Cartesian block, its size and Theorem 3 upper estimates | `Honey.Block.mem_rectangle`, `Honey.Block.rectangle_card`, `Honey.Block.rectangle_bound` |
| At least 9 missed vertices in W₁₅₁₄ and 19,655,208 in W₂₅₀₀₀ | `Honey.Block.small_deficit`, `Honey.Block.rectangle_deficit` |
| A finite witness stated in Cartesian coordinates and distances | `honeycomb39_cartesian` |
| Translation classes, packing, repeated pair and missed residue | `Honey.Pattern.same_class`, `Honey.Pattern.packing`, `Honey.Pattern.repeated_pair`, `Honey.Pattern.covered_iff` |
| Periodic counts, exact ratio for positive multiples of 13, finite error | `Honey.Block.periodic_count`, `Honey.Block.periodic_exact`, `Honey.Block.periodic_error` |
| Limit 25/26 and 25/26 ≤ α∗ ≤ 75√3/131 < 1 | `Honey.Block.periodic_limit`, `Honey.Block.alpha_bounds` |

## Coordinates and implementation

In the rescaled plane the edge length is 1 and the disk radius is √39/2. An oblique index pair (i,j) gives the Cartesian point (i − j/2, √3 j/2). The index set has i + j nonzero modulo 3. The window requires 0 ≤ 2i − j < 6n and 0 ≤ j < 2n. Multiplication by 2/√39 returns to unit disks. `Rectangle.lean` identifies the finite indexed set with the geometric half-open block.

- `Honeycomb39.lean` handles the six fractional-coordinate cases, the contact and close-neighbour bounds, integration of the cap majorant, the area sum and the finite contradiction. The proof of `Honey.packing_bound` reserves six potential transfers per deficient centre and uses degree at most six to bound the total transfers. The paper cancels transfers along actual edges. Both prove the same coefficient 131/100.
- `Orbit.lean` proves the equivalence with the isometry orbit and states the contact result directly for sets of centres. Lemma 5 permits neighbours to share vertices with one another. Lemma 6 uses the stronger assignment condition.
- `Density.lean` and `Rectangle.lean` pass to all blocks and to the upper limit. `StatementCheck.lean` gives an additional existence statement for a finite set with 2,500,000,000 points, without materializing an array of that size.
- `Pattern.lean` computes the image of the 26 central vertices modulo the period lattice. The missing residue is 13 and the repeated residue is 23 for the map (i,j) ↦ 7i − 5j modulo 39. `Frequency.lean` counts the missing class and defines `Honey.Block.alpha` as the supremum of upper limiting covered proportions.
- `Audit.lean` imports the other modules through their dependencies. It prints the axiom sets of the listed results.

## 中文复核说明

在工程根目录依次运行上方三条命令即可重建并完整重放。标准检查与从空环境重放均已通过。首次获取依赖需要网络和足够的磁盘空间。可用 `shasum -a 256 -c SHA256SUMS` 核对仓库中的文件。

第 3.1 节利用外部刚性定理的证明、推论 2 和紧致性讨论未形式化。第 5 至第 8 节的独立定量证明、第 4 节周期构造以及引理 4 的完整轨道刻画、引理 5 的相切限制都已有形式化证明。`Honey.Block.alpha_bounds` 给出上下界，最优值是否为 25/26 仍是开放问题。
