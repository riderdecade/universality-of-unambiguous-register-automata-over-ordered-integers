# 有序整数上无歧义寄存器自动机的全域性问题

**TCS500 题目编号 TCS-0136** · 由 Karin Quaas 在 Dagstuhl Seminar 21452 提出 ·
使用 Lean 4 与 Mathlib 形式化

[English](README.md)

| 链接 | 指向 |
| --- | --- |
| **本题网页** | [TCS-0136 · Universality of unambiguous register automata over ordered integers](https://vaclavrozhon.github.io/atlas/index.html?q=Universality+of+unambiguous+register+automata+over+ordered+integers) |
| **TCS500 的 GitHub 仓库** | [github.com/vaclavrozhon/atlas](https://github.com/vaclavrozhon/atlas) |
| TCS500 的 Lean 题目陈述 | [分支 `codex/tcs500-lean`](https://github.com/vaclavrozhon/atlas/tree/codex/tcs500-lean) · [全部 500 题索引](https://github.com/vaclavrozhon/atlas/blob/codex/tcs500-lean/Atlas500/INDEX.md) |
| 本题在该仓库中的 Lean 陈述 | [`Atlas500/GroupA/Trees.lean` 中的 `AtlasA.TCS0136`](https://github.com/vaclavrozhon/atlas/blob/ef13e623eee2c6fdc4e65c769774b02d034de743/Atlas500/GroupA/Trees.lean#L107) |

> **原问题。** *Is the universality problem for unambiguous register automata
> over the integers with order and constants decidable? If yes, what is the
> complexity?*
> —— Karin Quaas，[Dagstuhl Seminar 21452 报告](https://doi.org/10.4230/DagRep.11.10.57)
> 第 5.9 节（CC BY 4.0）

| | 本仓库证明的答案 | Lean 定理 |
| --- | --- | --- |
| 是否可判定？ | **是** | [`universality_decidable_by_tm`](RegisterAutomata/Results.lean) |
| 复杂度？ | **PSPACE 完全** | [`universality_pspaceComplete`](RegisterAutomata/Results.lean) |

> [!IMPORTANT]
> **哪些已经检查，哪些没有。**
>
> - **计算机已检查：**在 [`Statement/`](RegisterAutomata/Statement/) 给出的定义下，
>   证明是正确的，由 Lean 机械验证。
> - **还没有任何人检查：**这些定义是否真的就是 Quaas 提出的那个问题。目前没有人类
>   专家审查过。如果某个定义有细微偏差，定理回答的就是一个略有不同的问题。
> - **已与 TCS500 的 Lean 版本打通：**TCS500 网站对这道题有它自己的 Lean 陈述，
>   使用了不同的机器模型和输入格式。本仓库也证明了它（`RegisterAutomata.Atlas.atlas_tcs0136`），
>   用到的是对方定义的原样拷贝。对方的陈述是否忠实于问题本身，同样需要人类专家审查。
>   详见 [docs/benchmark.md](docs/benchmark.md)。
> - **不主张优先权：**我们没有通过文献检索来确认是否有人更早做过。

## 问题是什么

### 直观描述

*寄存器自动机*读入的每个字母都带一个整数。它有有限个状态和有限个寄存器，每个
寄存器存一个整数。读一个字母时，它转到新状态并更新寄存器；转移条件只能**比较**
数值（`=`、`<`），新的寄存器值可以**猜测**。

如果任何输入词都没有两条不同的接受运行，它是*无歧义的*；如果它接受所有输入词，
它是*全域的*。问题是：给定一个保证无歧义的自动机，能否用算法判断它是否全域？
代价有多大？

### 精确定义

| 对象 | 定义 |
| --- | --- |
| 数据词 | 有限序列 $(a_1,x_1)\cdots(a_n,x_n)$，$a_i \in \Sigma$（有限非空），$x_i \in \mathbb{Z}$；包括空词 |
| 自动机 | 状态集 $Q$、初始状态 $q_0$、接受状态 $F \subseteq Q$、寄存器 $r_1,\dots,r_k$（$k \ge 0$）、整数常量 $c_1,\dots,c_m$（其中一个是 0），以及对每组 $p,q \in Q$、$a \in \Sigma$ 的一个守卫公式 $\varphi_{p,a,q}$ |
| 守卫 | $\varphi ::= \mathrm{true} \mid u = v \mid u < v \mid \neg\varphi \mid \varphi \wedge \varphi$，其中 $u,v$ 是当前输入 $x$、旧寄存器 $r_i$、新寄存器 $r_i'$ 或常量 $c_j$ |
| 一步转移 | 当 $\varphi_{p,a,q}(x,\bar r,\bar r',\bar c)$ 在 $\mathbb{Z}$ 中成立时，$(p,\bar r) \xrightarrow{(a,x)} (q,\bar r')$；任何满足守卫的 $\bar r'$ 都允许 |
| 运行 | 从 $(q_0,0,\dots,0)$ 出发、每个字母走一步的格局（状态，寄存器值）序列；终点在 $F$ 中即为*接受* |
| 无歧义 | 每个数据词**至多一条**接受运行（猜测值不同也算不同运行） |
| 全域 | 每个数据词**至少一条**接受运行 |

**判定问题。** *输入：*一个无歧义自动机的二进制描述（无歧义是前提承诺，不需要
检验）。*输出：*它是否全域。

### 一个例子

一个寄存器。自动机在开头猜测这个词最后一个数是什么。

```mermaid
stateDiagram-v2
    direction LR
    [*] --> s0
    s0 --> s1 : guess r (any value)
    s0 --> s2 : new r = x
    s1 --> s1 : new r = r
    s1 --> s2 : x = r, new r = r
    s0 --> [*]
    s2 --> [*]
```

`s0`、`s2` 是接受状态，`s2` 没有出边。对长度至少为 2 的词，猜测有无穷多种，但
只有猜中最后一个数的那条运行能走通。所以每个词恰有一条接受运行：这个自动机既
无歧义又全域。这两点在 [`RegisterAutomata/Example.lean`](RegisterAutomata/Example.lean)
中由 Lean 验证。

## 自己运行验证

需要 [elan](https://github.com/leanprover/elan)（会自动安装指定版本的 Lean）、
`git`、`bash`，以及约 10 GB 磁盘空间。

```sh
git clone <本仓库地址> register-automata
cd register-automata
scripts/verify.sh
```

脚本先下载预编译的 Mathlib，然后依次：

1. 检查源码中没有 `sorry`、新增公理或 `native_decide`；
2. 编译全部模块；
3. 检查主定理的陈述，并确认只用到标准公理 `propext`、`Classical.choice`、`Quot.sound`；
4. 从空环境开始用 Lean 内核重放证明。

最后输出 `VERIFICATION PASSED`。编译需要一些时间（普通台式机上为几十分钟）。

没有 `bash` 时可以直接运行：

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

## 要相信结果，需要读什么

证明由 Lean 检查。Lean 无法检查的是：这些陈述是否就是你理解的那个问题。相关内容
全部在 [`RegisterAutomata/Statement/`](RegisterAutomata/Statement/) 中，该目录只
依赖 Mathlib：

| 文件 | 内容 |
| --- | --- |
| [`Automaton.lean`](RegisterAutomata/Statement/Automaton.lean) | 守卫、自动机、运行、无歧义、全域 |
| [`Input.lean`](RegisterAutomata/Statement/Input.lean) | 带常量的整数自动机，寄存器初值为 0 |
| [`BinaryCodec.lean`](RegisterAutomata/Statement/BinaryCodec.lean) | 数和列表的二进制编码 |
| [`Encoding.lean`](RegisterAutomata/Statement/Encoding.lean) | 描述自动机的比特串 |
| [`Complexity.lean`](RegisterAutomata/Statement/Complexity.lean) | PSPACE、PSPACE 难与两条定理陈述 |

复杂度概念基于 Mathlib 的多栈图灵机（`Turing.FinTM2`，字母表有限）；空间是所有栈
的总长度（含输入）；难度用多项式时间多一归约。详见 [docs/problem.md](docs/problem.md)。

## 与 TCS500 条目的对应关系

| | atlas 条目 [TCS-0136](https://vaclavrozhon.github.io/atlas/index.html?q=Universality+of+unambiguous+register+automata+over+ordered+integers) | 本仓库 |
| --- | --- | --- |
| 模型 | 有限字母表、任意多寄存器且初值为 0、`=` 与 `<` 守卫、常量、猜测、按完整运行定义无歧义 | 相同 |
| 主要目标 | 可判定性；紧复杂度分类是后续问题 | 可判定性**和** PSPACE 完全性 |
| Lean 陈述 | [`AtlasA.TCS0136`](https://github.com/vaclavrozhon/atlas/blob/ef13e623eee2c6fdc4e65c769774b02d034de743/Atlas500/GroupA/Trees.lean#L107)，使用它自己的机器模型和输入编码 | 已证明为 `Atlas.atlas_tcs0136`；上面的主要定理则基于 Mathlib 的机器模型 |

文字定义一致，并且 atlas 自己的 Lean 陈述在本仓库中也已证明：对方的定义被原样拷贝到
[`Atlas/AtlasDefs.lean`](RegisterAutomata/Atlas/AtlasDefs.lean)，`scripts/verify.sh`
会检查 `AtlasA.TCS0136` 成立。做法见 [docs/benchmark.md](docs/benchmark.md)。

## 尚未确立的内容

- 定义与证明的专家审查；
- 相对已有文献的优先权；
- 寄存器初值为空的变体的复杂度（只证明了可判定性）；
- 无猜测自动机的 PSPACE 难性（上界对它们成立）。

## 其他

目录结构、全部主定理和参考文献见 [English README](README.md)。证明思路见
[docs/proof-overview.md](docs/proof-overview.md)。本形式化在 AI 辅助下完成，欢迎
审查与指正（[CONTRIBUTING.md](CONTRIBUTING.md)）。许可证：[Apache 2.0](LICENSE)。
