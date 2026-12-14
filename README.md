# Three-colouring graphs of diameter two

> [!IMPORTANT]
> **AI-generated research draft · No author listed · Not peer reviewed**
>
> This draft is public for scrutiny. The hosting account is not an author credit. No priority or institutional endorsement is claimed. The argument may contain errors. Please check the mathematical claims and the scope of the formal statements before relying on them.
>
> **AI 生成的研究草稿 · 未署名 · 未经同行评审**
>
> 本稿公开供讨论和核查。GitHub 账号仅用于托管仓库，不代表作者署名。本稿不主张研究优先权，也不代表任何机构的认可。论证可能存在错误。引用或使用本文结论前，请独立核查数学证明及 Lean 形式化验证的范围。

[English paper (PDF)](output/pdf/paper-en.pdf) · [中文论文 (PDF)](output/pdf/paper-zh.pdf) · [中文说明](README.zh-CN.md) · [Reproduce the checks](VERIFY.md)

## What the draft claims

Given a finite simple undirected graph in which every two distinct vertices are adjacent or have a common neighbour, can its vertices be coloured with at most three colours so that adjacent vertices have different colours?

The draft proposes a deterministic polynomial-time algorithm for this problem. It takes an explicit adjacency matrix and either finds a proper colouring or reports that none exists. The proposed bound is $O(n^{124})$ word operations for an $n$-vertex graph. Even a single branch on 16 vertices can try $3^{16}=43{,}046{,}721$ assignments. The bound is of theoretical interest.

## Where to examine the argument

Algorithm 1 is on page 3. The five-cycle example on page 4 illustrates how the search can reject a default colouring without rejecting the graph.

- **Small sets, page 5.** When no free set of size 16 exists, choose a default colour that preserves the most small free sets. If the defaults fail, [at most two defaults witness failure](D2/Default.lean#L92). Each alternative branch [at least halves the count](Review/TimeAudit.lean#L18).
- **Large sets, pages 6–7.** Any assignment on 16 vertices has six of one colour. [Two common-neighbour chains](D2/Geometry.lean#L55) let each signed vertex in a separated family at the child produce two distinguishable copies at the parent. The resulting [halving bound](D2/Rank.lean#L86) uses a maximum that the algorithm never has to compute.
- **Cost, pages 8–9.** Combining the bounds gives fewer than $2(2n)^{78}(n+1)^{30}$ nodes for $n\ge 1$. The paper separately accounts for $O(n^{16})$ work per node using precomputed tables and 2-SAT.

## What Lean checks

| Question | Statement |
| --- | --- |
| Does the Boolean procedure accept exactly the valid matrices admitting a proper three-colouring? | [`D2.Matrix.decide3_iff`](D2/Matrix.lean#L36) |
| Does this match Mathlib's graph definitions? | [`Review.exact_spec`](Review/MathlibAudit.lean#L53) |
| What if the diameter must be exactly two? | [`Review.strict_chromatic`](Review/ExactLanguage.lean#L60) |
| Do the decision and node counter use the same recursion? | [`D2.Compute.visit_run`](D2/Algorithm.lean#L49) |
| Where is the sharper node bound used in the paper? | [`Review.stronger_tree`](Review/TimeAudit.lean#L120) and [`Review.rechecked_matrix`](Review/TimeAudit.lean#L132) |
| Does the binary clause encoding capture the trial? Are early returns sound? | [`PaperCheck.trial_sat`](Review/PaperCheck.lean#L105) and [`PaperCheck.checked`](Review/PaperCheck.lean#L259) |

The executable Lean entry point returns a Boolean. The additional proofs cover the logical encoding of trials and the rules for returning a colouring. The word-RAM analysis, the implementation of the 2-SAT solver and the Python program remain outside the machine-checked claims. Proof replay and finite tests do not constitute peer review.

## Try a small instance

With Python 3.10 or newer, run these from the repository root. The solver uses only the standard library.

```sh
python solver/d2color.py tests/cycle5.json
python solver/d2color.py tests/wheel6.json
```

The five-cycle admits a colouring such as `[1, 0, 1, 0, 2]`. Adding a universal vertex gives the second example, which needs a fourth colour. The input uses zero-based vertex numbers, undirected edge pairs and optional `pins` of the form `[vertex, colour]`.

For a short proof replay with the pinned Lean toolchain, run `python verification/check.py`. See the [verification guide](VERIFY.md) for prerequisites, source builds, test records and the precise trust assumptions.

## Reporting a problem

Please open an issue with the page or declaration, the disputed inference and, if possible, a counterexample or a command that reproduces the problem. In particular, reports distinguishing a mathematical gap, a mismatch in the formal statement and an implementation error are useful.

The [manuscript sources](paper/) include the references. The proof export contains dependencies from Lean and Mathlib. Their [third-party notices](notices/) are included.
