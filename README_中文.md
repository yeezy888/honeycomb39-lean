# 《蜂窝上的硬币》上界 77/78 的 Lean 证明

叶梓（Zi Ye）与陶纬奇（Weiqi Tao）

v2.1.0 · Lean 4.31.0 · mathlib v4.31.0 · [MIT](LICENSE) · [预印本各版](https://doi.org/10.5281/zenodo.25285013) · [English](README.md)

## 先读定理的陈述

[Article78.lean](Article78.lean) 直接采用论文坐标。蜂窝边长为 1，硬币是半径为 $\sqrt{39}/2$ 的闭圆盘，内部两两不交。半开矩形 $B_n=[0,3n)\times[0,\sqrt3\,n)$ 中有 $4n^2$ 个蜂窝顶点。只要有一枚硬币盖住顶点就计一次，落在圆周上也算。圆心集合可以无限，不要求周期性。

- `Honey.Article.mem_W` 刻画窗口内全部顶点，`card_W` 证明其个数。`M` 数被覆盖的不同顶点，`alpha` 是所有堆积的覆盖比例上极限的上确界。
- `Honey.Article.finite_bound` 证明论文式 (6)，`finite_example` 证明当 $n=1000$ 时，四百万个顶点中至少遗漏 789 个。
- `Honey.Article.limsup_bound` 适用于每种堆积。`missed_bound` 直接证明遗漏比例的下极限不小于 $1/78$。这里没有要求覆盖比例收敛，也不能把下极限改成每一个充分大的窗口均达到同一精确下界。
- `Honey.Article.periodic_witness` 给出极限为 $25/26$ 的堆积。`bounds` 证明论文定理 3 的 $25/26\le\alpha_*\le77/78<1$。`comparison` 验证上下界之差为 $1/39$，且新上界严格小于旧上界 $75\sqrt3/131$。

另读 [Statement78.lean](Statement78.lean) 中的 `honeycomb_77_78_cartesian`。这个定理的陈述不用项目自定义符号，直接给出单位圆盘、圆心距离至少 2、蜂窝间距 $2/\sqrt{39}$、坐标范围和覆盖条件。`Honey.Article.rates_eq` 证明两个尺度下可达到的上极限值集合相同。

## 纸面论证与形式化的对应关系

| 稿件 | 核验位置 |
| --- | --- |
| 第 2 节，容量与取等圆心 | [Honeycomb39](Honeycomb39.lean) 中的 `capacity`、`full`，以及 [Orbit](Orbit.lean) 中的 `equality_iff` |
| 第 4 节，周期构造和计数 | [Pattern](Pattern.lean) 中的 `covered_iff` 及 [Frequency](Frequency.lean) 中的 `periodic_limit` |
| 式 (3)，对顶点作单次分配 | [ShortCount](ShortCount.lean) 中的 `allocation` |
| 引理 4，三个满盘不构成短边三角形 | [TriangleParity](TriangleParity.lean) 按原文证明 `two_lengths`、`two_colours`、`one_colour` 和 `no_full_triangle`。另有 [FullTriangle](FullTriangle.lean) 对六种余数类型独立作有限核验。 |
| 式 (4)，全部边和短边的上界 | [SweepCount](SweepCount.lean) 中的 `weighted_count` 与 [ShortCount](ShortCount.lean) 中的 `all_count`、`short_count`。Lean 两个方向各计一次，故对应 $2E\le6N$、$2e\le4N+6m$。 |
| 透镜面积与少扣的面积 | [LensIntegral](LensIntegral.lean) 中的 `halfLens_at_R`、`halfLens_gap` 和 [LensArea](LensArea.lean) 中的 `segment_near`、`segment_far` |
| 式 (5)，面积下界 | [Area78](Area78.lean) 中的 `accounting`、`cells_bound`、`union_bound` |
| 式 (6)，极限和有限例子 | [Bounds78](Bounds78.lean)、[Consequences78](Consequences78.lean) 和 [Article78](Article78.lean) |

正文按连通分支用欧拉公式数面。Lean 对每条边取两个方向，以扫描线记录每条边两侧的流量。两侧标记之差可以恢复这条边上的流量。由秩与零度定理，至少有 $E-N$ 种有效标记。每类至少包含三条有向边，恰有三条时构成三角形。短边三角形必经缺盘，因此可给每个以缺盘为起点的短边方向多计一个单位，再用短边度数至多为六这一事实得到式 (4)。这里没有假设欧拉公式。

正文用成对交叠的总面积估计并集。Lean 从每枚扩大盘中扣除它与相邻圆盘的半透镜，保留严格更靠近本圆心的部分。这些部分两两不交，重复扣除只会使面积下界变小。`union_bound` 直接陈述原文的并集面积下界。

## 复验

已安装 elan、Git 和 Bash 时，在本目录执行以下命令。第一次可能需要下载编译器和依赖。

```sh
lake exe cache get
FRESH=1 bash check.sh
```

本地记录使用已经备好的同版本工具链和 mathlib，从空的项目构建目录开始，以 `PREPARED_LEAN=1 FRESH=1 bash check.sh` 完成。脚本以 `--trust=0` 编译 23 个项目模块，核对 [Audit.lean](Audit.lean) 列出的 90 项公理依赖，依次回放各模块，随后以 `leanchecker -v --fresh Audit` 从新环境回放全部依赖。见[完整日志](verification.log)。允许的标准公理仅为 `propext`、`Classical.choice` 与 `Quot.sound`。源码中无 `sorry`、`admit`、`native_decide` 或新增公理。可用 `shasum -a 256 -c SHA256SUMS` 核对包内文件。

原有七个数学模块保留，便于复用和对照。原预印本及 v2.0.0 的 `Honey.Block.alpha_bounds` 仍指旧上界。本次使用 `Honey.Block.alpha_bounds_78` 或 `Honey.Article.bounds`。形式化覆盖新的面积证明，不涵盖另一路引用外部刚性定理的证明、相邻区间的推论及紧致性讨论。完整数学论证与计算均由两位作者人工核验。新增短边与面积论证由 OpenAI Codex（GPT-6）在修订中推导，相关 Lean 扩展亦由其编写并参与核验。
