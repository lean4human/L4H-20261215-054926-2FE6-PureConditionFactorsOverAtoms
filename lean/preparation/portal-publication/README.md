# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Factorization of the pure condition over atoms

## Original statement

    For every such decomposition, the normalized pure condition of the graph is $\pm\prod_A[A]$ over the distinct leaf sets. Equivalently, the tied rigidity determinant equals this product times the tied determinant on the complete graph of anchors, up to one overall sign.

## Source or original work

    Oren Dubin and Yuval Peled, arXiv 2612.01128v1, Theorem 1.4.

## Definitions and assumptions

    Fix $d\ge2$ and a simple graph on $n\ge d+1$ vertices with $dn-\binom{d+1}2$ edges that can be completed by adding one edge at a time to form a new $K_{d+2}$. Recursively split along separators of size $d$, allocating missing separator edges between sides so each remains minimally weakly saturated. Stop at $d+1$ vertices. For a leaf set $A$, let $[A]$ be the determinant with columns $(p(v),1)$ in increasing label order.
