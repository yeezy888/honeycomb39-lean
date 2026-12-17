# Coins on a Honeycomb · the 77/78 bound

[Zi Ye](https://orcid.org/0009-0005-2698-2932) and [Weiqi Tao](https://orcid.org/0009-0002-1121-4015)

Lean 4 formalization · v2.1.0 · [MIT](LICENSE) · [Citation](CITATION.cff) · [Preprint, all versions](https://doi.org/10.5281/zenodo.25285013) · [中文说明](README_中文.md)

## Main result

Take the vertices of a regular hexagonal tiling with edge length one. Pack closed disks of diameter $\sqrt{39}$ with disjoint interiors. Let $M_n$ count the **distinct** vertices covered in the half-open Cartesian rectangle $[0,3n)\times[0,\sqrt3\,n)$. This rectangle contains $4n^2$ vertices. The optimal upper limiting fraction is the supremum, over all such packings, of $\limsup M_n/(4n^2)$. We prove

$$
\frac{117\sqrt3}{154} M_n \le (3n+14)(\sqrt3\,n+14),
\qquad \frac{25}{26}\le \alpha_* \le \frac{77}{78}.
$$

The upper estimate allows arbitrary sets of centers. One explicit periodic packing has limit $25/26$. The exact value of the optimum is undetermined.

Start with [Article78.lean](Article78.lean). Its `Honey.Article` namespace uses the normalization above. Read `mem_W`, `isPacking`, `M`, `fraction` and `alpha` before `finite_bound`, `limsup_bound`, `missed_bound`, `periodic_witness` and `bounds`. The finite example is `finite_example`. The lower limit of the missed proportion is at least $1/78$.

[Statement78.lean](Statement78.lean) gives `honeycomb_77_78_cartesian` with no project-specific definitions in its type. It uses disks of radius one, specifies the exact points in every rectangle, counts tangencies and quantifies over all sets of centers at mutual distances at least two. `Honey.Article.rates_eq` and `Honey.Article.alpha_eq` identify the two normalizations.

## Reproduce the checks

Use Lean and mathlib **v4.31.0**. The files `lean-toolchain` and `lake-manifest.json` pin the versions. With elan, Git and Bash installed, run from the directory containing this file.

```sh
lake exe cache get
FRESH=1 bash check.sh
```

The first command may download the toolchain and dependencies. In a prepared environment with the matching `lean`, `leanchecker` and mathlib on `PATH` and `LEAN_PATH`, use `PREPARED_LEAN=1 FRESH=1 bash check.sh`. The recorded check used that route, an empty local `build/` directory and five Lean threads. Custom paths are unnecessary when using Lake.

The script compiles the 23 local modules with `--trust=0`, inspects the axiom reports for 90 named declarations in [Audit.lean](Audit.lean) and replays the project with `leanchecker`. With `FRESH=1` it also replays `Audit` **and its imports** in a fresh environment. [verification.log](verification.log) records the run. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The finite checks use kernel reduction. No numerical quadrature, unchecked external certificate or unproved project assumption is required.

To compare the files with the bundle, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. The manifest excludes generated build products.

## From the paper to the code

| Argument | Main files and statements |
| --- | --- |
| Capacity, equality centers, 25 covered classes out of 26 | [Honeycomb39](Honeycomb39.lean), [Orbit](Orbit.lean), [Pattern](Pattern.lean), [Frequency](Frequency.lean) |
| A triangle of short edges has a deficient vertex | [TriangleParity](TriangleParity.lean), `Honey.Parity.no_full_triangle`. A second proof, `Honey.Short.no_full_triangle`, is in [FullTriangle](FullTriangle.lean). |
| The two edge counts | [Sweep](Sweep.lean), [SweepOrder](SweepOrder.lean), [SweepLabels](SweepLabels.lean), [SweepRank](SweepRank.lean), [SweepCount](SweepCount.lean) and [ShortCount](ShortCount.lean) |
| Tangent lens, integral bound and area of a circular segment | [LensIntegral](LensIntegral.lean) and [LensArea](LensArea.lean) |
| Area per assigned vertex | [Area78](Area78.lean), `Honey.Refined.cells_bound` and `Honey.Refined.union_bound` |
| Windows, limsup, supremum, liminf and finite examples | [Bounds78](Bounds78.lean) and [Consequences78](Consequences78.lean) |
| Article and Cartesian statements | [Article78](Article78.lean) and [Statement78](Statement78.lean) |

### Two differences in proof method

The article counts faces using Euler's formula. Lean derives the same inequalities without assuming that formula. A generic linear projection orders the centers. The sweep transports the order of noncrossing segments. Each side of an edge is labeled by a linear functional on the space of real circulations. Subtracting the labels on its two sides recovers the flow on that edge. Rank–nullity therefore gives at least $E-N$ distinct labels with a nonzero jump. A label class of this kind contains at least three directed edges. If it has exactly three, they form a triangle. Charging a deficient source one extra unit on each incident short edge gives $2e\le4N+6m$. The directed count for all edges gives $2E\le6N$. These estimates also cover disconnected graphs, bridges and isolated vertices.

The article subtracts the pairwise overlaps. Lean bounds the two half-lenses separately and keeps only points strictly nearer to their own center. These remaining sets are measurable and disjoint. A union bound controls the removed caps even if they overlap. The kernel checks the integral at tangency and the positive saving by exact inequalities.

## Scope and provenance

The earlier [preprint](https://doi.org/10.5281/zenodo.25285014) and [v2.0.0](https://github.com/yeezy888/honeycomb39-lean/tree/v2.0.0) give $75\sqrt3/131$ as an upper bound. Seven original mathematical modules remain byte-for-byte unchanged. In particular `Honey.Block.alpha_bounds` still states the earlier estimate. Use `Honey.Block.alpha_bounds_78` or `Honey.Article.bounds` for this revision. The earlier build logs are in [history/v2.0.0](history/v2.0.0).

The formal proof of noncoverability uses the area estimate. It does not formalize the article's separate argument from the rigidity result of Kittipassorn, Phetmak and Sriamorn, the adjacent intervals, compactness, or any claim of priority. The authors report having manually checked the complete mathematical arguments and calculations including the new bound. OpenAI Codex (GPT-6) derived the new short-edge and area argument during revision, developed this Lean extension and assisted with verification and writing. See the manuscript for the full disclosure.

[中文说明](README_中文.md)
