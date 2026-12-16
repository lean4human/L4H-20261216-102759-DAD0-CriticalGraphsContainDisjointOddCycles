# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s question on disjoint odd cycles in large chromatically critical graphs

## Original statement

    For every integer $k\ge 2$, does there exist a threshold $n_0(k)$ such that every $(3k-1)$-chromatic critical graph $G$ with $|V(G)|>n_0(k)$ contains $k$ pairwise vertex-disjoint odd cycles?

## Source or original work

    Paul Erdős, Problem 2, first paragraph, printed p. 361 in Theory of Graphs, Proceedings of the Tihany Colloquium (1968).

## Definitions and assumptions

    All graphs are finite and simple. The threshold $n_0(k)$ is a nonnegative integer. An $r$-chromatic critical graph has $\chi(G)=r$ and every proper subgraph $H\subsetneq G$ satisfies $\chi(H)<r$. A proper subgraph may omit vertices or edges. Each odd cycle is simple and has odd length. The cycles have pairwise disjoint vertex sets.

## Source attribution

Authors: Paul Erdős

Location: Theory of Graphs, Proceedings of the Tihany Colloquium (1968), printed p. 361, Problem 2, first paragraph, general order-threshold question.

W. G. Brown and H. A. Jung, 1969, Theorem 1 and its proof in Section 3.2, settle the threshold question for every nontrivial parameter. The chromatic number itself is a sharp threshold because the complete graph of that order is critical and has too few vertices. Their Lemma 2.6 gives the five-chromatic case directly.

Previous manuscript commit: `d439b0e3de9c5c7afca7c074ba90c040ccecdd08`

## 中文题名

Erdős 关于大阶色临界图中顶点不交奇圈的问题

## 中文题面

对每个整数 $k\ge 2$，是否存在阈值 $n_0(k)$，使得每个满足 $|V(G)|>n_0(k)$ 的 $(3k-1)$ 色临界图 $G$ 都含有 $k$ 个两两顶点不交的奇圈？

## 中文假设

所有图都是有限简单图。阈值 $n_0(k)$ 为非负整数。$r$ 色临界图满足 $\chi(G)=r$，且每个真子图 $H\subsetneq G$ 都满足 $\chi(H)<r$。真子图可通过删顶点或删边得到。每个奇圈都是长度为奇数的简单圈，各圈的顶点集两两不交。
