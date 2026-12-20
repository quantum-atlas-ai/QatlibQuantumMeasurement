# 历史 D 复核暂停记录

截至 2026-12-20 UTC，第 34 轮收口。暂停后不自动续批。本次复核以[起始提交 48ea69e](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/tree/48ea69e709715600ccb28c23c9b2e7d9e39134fb)为基准，最后一轮对应 [Lean 提交 bb91f54](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/commit/bb91f54ee03e5f08afd5afe47cec786be13ab9a6)。本记录只覆盖历史 D，不改变 [C01 规划](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/1)、[台账](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/15)及 [C01](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/49)、[C06](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/37) 当前计划的验收状态。

[逐篇交接表](checkpoint-2026-12-20.csv)列出 258 篇的固定版本、原始 D 维度、原评审未覆盖项、当前整篇等级、逐条等级、增删编号和勘误。先按 `paper` 查找，再打开同目录的 `<paper>-review.json` 看原文定位与证明边界，`<paper>-report.json` 看整篇及逐条结果。[当前论文记录](../../../metadata/papers/)给出原文、声明和勘误。编号沿用时命题范围也可能变化，请核对 `scope_revision`。表内字段以空格分隔多个编号。

## 复核范围

起点有 216 篇公开维度含 D。另有 42 篇的当时有效逐条评审含未覆盖项，公开维度不含 D。两组取并集得到 258 篇。已复核前一组的 52 篇和后一组全部 42 篇。剩余 164 篇在表中标作 `pending`，保留原评分。94 篇的处置如下。

| 表内标记 | 篇数 | 认定依据 |
|---|---:|---|
| `new_support` | 79 | 新增绑定中有声明进入正面评分，可能只覆盖部分命题 |
| `new_finding` | 2 | 新增 Lean 证据只用于反例，正面评分沿用原证据 |
| `reassessment` | 12 | 依据原文纠正范围或重评既有证据 |
| `screened` | 1 | [NoisyFour21 筛查记录](NoisyFour21-screening.json)和[逐条依据](NoisyFour21-review.json)表明没有符合准入要求的原创理论目标，不计证明或评分 |

与起点比较，新增 238 个论文模块和 2 个共用模块。94 篇中共新增 613 个声明绑定，其中 500 个用作正面证据，80 个用作勘误证据，其余 33 个为补充结果。这些数目按不同声明计。30 篇共移出或合并 46 个旧编号，修订后另有 103 个新增编号。旧版评审仍可从[历史目录](../)和起始提交追溯。新登记的 134 条勘误包括 69 条反例、35 条适用边界和 30 条笔误。

## 评分与未完项

| 对象 | A | B | C | D |
|---|---:|---:|---:|---:|
| 整篇（93 篇） | 19 | 28 | 15 | 31 |
| 逐条（405 条） | 210 | 110 | 44 | 41 |

B 和 C 的未覆盖范围见各维度 `boundary`。D 不计正面证明。41 条 D 中，37 条关联反例，3 条关联边界或笔误，1 条未关联勘误。关联反例可能只否定一个推理或某个量词。应逐条核实其影响，不可一概认定整篇错误，也不可用修正版抵销原命题。

公开维度与整篇等级统计口径不同。此次触及原有的 83 个 D 维度，其中 28 个改评 A、15 个改评 B、23 个改评 C、15 个改为不适用、2 个仍为 D。仍为 D 的是 [FourierPure20 的电路](FourierPure20-review.json)和 [PetzRuppert12 的渐近结论](PetzRuppert12-review.json)。全库公开含 D 的论文从 216 篇变为 166 篇，D 维度从 374 个变为 293 个。即使公开维度中已有实质证明，某条原断言仍可能未证，整篇仍可能为 D。

## 接续位置

- 继续前先查[A/B/C/D 复核规则](https://github.com/quantum-atlas-ai/qatlib-dev/blob/13d3ce24a456957e86a21c67e19d5c13682f26e3/.agents/skills/qatlib-domain-batch/references/claim-extraction.md)。从固定版本中确认作者明确提出的原创数学结论和适用维度。保留真实缺口，分开登记反例、修正版与辅助计算。
- 本轮四篇的边界见 [FinitePureEst05](FinitePureEst05-review.json)、[DerkaFinite97](DerkaFinite97-review.json)、[BaganPure04](BaganPure04-review.json)、[BaganMixed03](BaganMixed03-review.json)。其中等距极角网格对任意拷贝数的可解性，以及混合态估计的两个首项系数仍待证。
- 下一轮尚未开始。已定位的候选是 [GenericPure17 第 2 页定义 3](https://arxiv.org/pdf/1711.10878v1#page=2)与第 4、8 页的竞争算符条件，以及 [MeanKing05 第 17 页表 2 和读出向量](https://arxiv.org/pdf/quant-ph/0502138v1#page=17)与第 10–14 页一般构造的对应。两篇仍在 `pending` 中，没有计入交付。

## 复查统计

从起始提交读取每篇的四维等级，并在当时的 `workflow/source-reviews/*.json` 中仅取 `library_commit` 与该篇 `coverage_review.library_commit` 相同的逐条输入。按公开维度为 D 或任一条目 `extent=open` 取并集。对照本目录中每篇的新报告或筛查记录核对工作状态，待办篇的元数据应与起点相同。按论文统计新绑定与正面评分声明、勘误证据的交集，两类证据互斥。同一声明在多个维度重复使用只计一次。

## 发行状态

本轮已在领域仓收口。Lean 使用 v4.35.0，唯一直接依赖为 Qatlib v2026.12.11。全量导出核实了 7,806 个已编译声明，Metadata v4 覆盖 360 篇和 373 个阅读器文件。

暂停时未发布新正式标签。线上论文索引仍使用 [v2026.12.3](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/tree/v2026.12.3)，共 343 篇。现有[跨仓链接校验](https://github.com/quantum-atlas-ai/qatlib/blob/3ddfa8275bac877ca18a585e7594c6e8b3b4fc6b/scripts/build_live_portal.py#L68-L83)要求历史 Claim 编号仍在现行列表。31 篇转入记录中有两篇的下列编号已经撤出或合并。两篇的原始归档均通过同一链接校验，原有公开勘误编号全部保留。

| 论文 | 旧编号 | 处置 |
|---|---|---|
| [BuresRank16](BuresRank16-review.json) | c001、c013 | 定义、前人结果，见[转入归档](transfer/BuresRank16.json) |
| [BuresRank16](BuresRank16-review.json) | c014、c015、c016 | 同一例子的证明步骤，已合入 c005 |
| [FidSuscQFI14](FidSuscQFI14-review.json) | c001 | 引用和定义，见[转入归档](transfer/FidSuscQFI14.json) |

正式发行前需让论文索引支持有证据的撤出和合并，旧链接应能访问归档或对应的现行命题。保留校验中对来源、未经解释的缺号及勘误链接的检查。兼容性修复通过后再核对稳定标签和线上索引，旧标签保持原指向。
