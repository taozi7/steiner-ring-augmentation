# 形式化验证范围

本页对应英文预印本 *A (3/2 + ε)-Approximation for Steiner Ring Augmentation*。225 条命名声明的逐项索引见 [INDEX.md](INDEX.md)。

## 核心定理的精确含义

[Ring.lean](src/Ring.lean) 中的 `RingAug.Ring.conditional_ring_search` 是整套证明的入口。给定非负实数链路成本、有限链路集合、终端位置、全部危险区间的提升割、正的非根终端数 N、可行性和 0 < ε ≤ 1，**还需要给出 build 构造**。在这些条件下，Lean 证明存在一个最优链路集合 T，并证明所定义的搜索首次停止于某个 j，满足

- 对每个 i < j，搜索尚未停止。
- j ≤ 10N/ε。
- 输出是实际链路集合，去掉重复副本后仍覆盖全部危险区间的全部提升割。
- 输出费用至多为 (3/2 + 7ε/10) · cost(T)。[Main.lean](src/Main.lean) 的 `premises.certified_search` 同时给出 (3/2 + ε) · OPT 上界。

这里将根表示为 `none`，其余终端表示为 `some a`。环顶点按线性顺序取 0 到 m−1，环外点的标签至少为 m。算法使用的实际链路集合定义为所有有见证的副本在原始链路上的像。环模型采用割覆盖定义。由此回到三条边不交路径的论证仍在论文中。

### build 究竟要求什么

[Main.lean](src/Main.lean) 中的 `premises` 与 [Input.lean](src/Input.lean) 中的 `tour_input` 逐字段写出了以下要求。它们是定理的显式前提。Lean 的公理审计不会消除这些前提。

1. **状态与初始化。** 给出合法的终端位置、可用副本、合法状态的表示、具有缩短闭包的价格表和用独立副本实现的初始最小价格特殊树。还须提供费用至多为 2·OPT 的比较根树。Lean 把该根树变为特殊树并证明初始化上界。
2. **受限比较解。** 输入各个部分及其费用、替换后的候选超链接和部分总价上界。Lean 证明逐项替换、去重与总价界。Borchers–Du 分解的存在性和度量展开还要从原始最优森林推出。
3. **薄集分解。** 对候选集合、超链接关联关系和可选族，提供余数类和各类对应的分割，满足分离性、可删性和薄集成员条件。Lean 计算最轻的余数类，并把任意非负弧权下的加权界接到近似分析。预印本命题 4.3 给出了构造和 4q 薄性的数学证明，这一步尚未写入 Lean。
4. **一次已接受的交换。** 给出实现树对应的 Euler 段、支撑副本、每个副本至多两次穿行、覆盖和费用界。还要提供各交叠分量的遍历顺序、端点与代表出现位置，并证明结果仍可用状态类型表示。Lean 从给定的环组开始完成换尾合并、开环、压缩、同时回接、最终缩短、见证分配和付费。
5. **一致构造与运行时间。** 当前 `build` 的量词允许数据依赖最优解。需要把分析用的比较对象与不读最优解的算法数据分离，构造统一的输入到程序的映射。现有最大值选择使用经典选择。还需以可执行的动态规划替换该选择，并在位复杂度模型下证明费用。普通数学证明中的“可以构造”不等同于已验证的可运行程序。

## 按论文编号核对

下表中的“已证”针对表内列出的精确数学陈述。“条件式”表示还有构造或外部定理作为前提。“部分”表示已经证明了若干必要环节。证明中的表示差异也写在表内。

| 英文稿 | 状态 | Lean 入口与范围 |
| --- | --- | --- |
| 定理 1.1 | 条件式 | [Ring](src/Ring.lean) 的 `conditional_ring_search`、[Main](src/Main.lean) 的 `certified_search`。得到首次停机、真实链路覆盖和近似比。尚缺上述 build 及统一多项式实现。 |
| 推论 1.2 | 条件式 | [Main](src/Main.lean) 的 `transport` 证明给定双向费用保持映射时的近似比传递。缺从一般图到仙人掌再到环的具体映射。 |
| 定理 1.3 | 部分 | [Prices](src/Prices.lean) 的 `best_price`、[Tightness](src/Tightness.lean) 的 `tight` 和 [StarRatio](src/StarRatio.lean) 的 `asymptotic`。证明价格、状态锁定、任意合规交换无正收益和极限。仍缺实例到通用程序的统一构造及细分图全部投影。 |
| 引理 2.1 | 已证 | [Cuts](src/Cuts.lean) 的 `component_lift_iff` 对任意岸集、任意环外点放置证明路径连通与覆盖等价，`ring_coverage` 对全部区间量化。 |
| 引理 2.2 | 已证 | [Order](src/Order.lean) 的 `descendants_convex` 和 [Responsibility](src/Responsibility.lean) 的 `lca_between`、`unique_first`。责任弧用其头终端表示。 |
| 引理 2.3 | 已证 | [Local](src/Local.lean) 的 `extremes`、`local_unique`、`local_span`、`member_descends`、`flag` 及 [Thin](src/Thin.lean) 的 `flags`。适用于无终端的非空标签集。 |
| 引理 2.4 | 已证 | [Blocks](src/Blocks.lean) 的 `owned`、`root_out`、`blocks` 按成员关系给出式 (4)、(5)。交叠用双方各有一点落入对方跨度表示，连通分量由可达关系给出。 |
| 引理 3.2 | 已证 | [PaperCore](src/PaperCore.lean) 的 `forward`、`backward`、`caps`、`iterate`。对至多两个见证的副本，零、一、二三个上界分别保持。 |
| 定理 3.3 | 条件式 | [Input](src/Input.lean)、[Normalize](src/Normalize.lean)、[Exchange](src/Exchange.lean)。从带有序交叠组和 Euler 段的输入得到新特殊树、割证书、支撑上界及费用。不含从裸实现树生成输入的完整程序。 |
| 引理 3.4 | 已证于弧出现模型 | [Merge](src/Merge.lean) 的 `merge`、[Forest](src/Forest.lean) 的 `batch`。共享顶点可有多个弧出现位置，先合并这些位置，再在压缩阶段保留指定出现。 |
| 引理 3.5 | 已证于弧出现模型 | [Opening](src/Opening.lean) 的 `open_and_compress`。由跨度推导断点，按下降秩找到下一终端或局部根，并证明不同保留弧的来源互斥。 |
| 引理 3.6 | 已证 | [Reassembly](src/Reassembly.lean) 的 `simultaneous`、`parent_exists`。允许多个分量共用局部根，也允许局部根属于其他分量。 |
| 引理 3.7 | 已证 | [Shorten](src/Shorten.lean) 的 `shorten_to_special`。整数位置为终端秩时给出 N² 界。一般位置下 `finish` 给出初始弧长总和界。 |
| 命题 4.1 | 部分 | [Main](src/Main.lean) 的 `Initial.pricing.comparison_bound` 及 [Algorithm](src/Algorithm.lean) 的 `initial_bound`。尚缺一般实例的价格完成、比较树生成与 O(k³) 初始动态规划。 |
| 命题 4.2 | 部分 | [Residues](src/Residues.lean) 的 `comparison.restricted` 证明替换和去重。受限 Steiner 树定理及精确求解器尚未接入。 |
| 命题 4.3 | 条件式 | [Residues](src/Residues.lean) 的 `residues.cheap`、`weighted`。需要不含权重的依赖图分割和薄性结论。 |
| 命题 4.4 | 部分 | [Thin](src/Thin.lean) 已证目标恒等式、边界恢复、子问题相容、标志合并及合并计费。缺交叠分量的完整状态充分性、表最优性归纳和实现。 |
| 引理 5.1 | 已证 | [Accounting](src/Accounting.lean) 的 `exchange_bound` 对任意有限副本集求和。[Exchange](src/Exchange.lean) 由实际见证分配推出该引理的费用前提。 |
| 引理 5.2 | 已证 | [Decomposition](src/Decomposition.lean) 的 `representatives`、`representative_gain`、`compare_best`。从分割中选出至多 N 个不同部分，保留覆盖和费用界。 |
| 引理 6.1 | 已证 | [StarPrice](src/StarPrice.lean) 的 `exact_price`。对全部合法 P、S 求下界并构造达到最小值的集合，允许空目标集。 |
| 引理 6.2 | 已证于紧例状态模型 | [StarState](src/StarState.lean) 的 `supported.trap` 和 [Barrier](src/Barrier.lean) 的 `barrier`。从单点与相邻两点提升割推出独占支撑条件，逐副本证明预算及含星边时的严格不等式。 |

## 附录和方法差异

- 第 5.4 节的特定误差参数由 [Stopping](src/Stopping.lean) 中的 `inexact_stop` 检查。[Resource](src/Resource.lean) 检查副本累积、支撑出现次数、状态数表达式的多项式封闭性及条件式用时上界。它没有为所有原语提供位操作计数。
- 引理 6.1 采用独立的计数证明。每条未购买的目标路径边对应其右侧第一条已选星边，任意两个这样的目标对应不同星边，最左目标还要求一条额外的左侧星边。
- `Star.subdivision` 检查偶数位置端点上对应提升割的逐边等价。由任意新割回推旧割以及对初始化价格闭包的完整对应仍需证明。
- 附录 A 的已证公式见命题 4.4。附录 B 的具体数值算例没有单独编码。附录 C 的 Z3 和有限测试单独复现，不计入本次 Lean 声明数。
- 全部已检查的定理和文件行号见 [INDEX.md](INDEX.md)。独立导出核验只保证所列 Lean 命题在其精确假设下成立。逐条检查定理签名和英文论证之间的数学对应仍然必要。
