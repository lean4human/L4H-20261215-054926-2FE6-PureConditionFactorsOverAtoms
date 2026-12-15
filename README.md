# Factorization of the pure condition over atoms

## Original statement

For every such decomposition, the normalized pure condition of the graph is $\pm\prod_A[A]$ over the distinct leaf sets. Equivalently, the tied rigidity determinant equals this product times the tied determinant on the complete graph of anchors, up to one overall sign.

## Source or original work

Oren Dubin and Yuval Peled, arXiv 2612.01128v1, Theorem 1.4.

## Definitions and assumptions

Fix $d\ge2$ and a simple graph on $n\ge d+1$ vertices with $dn-\binom{d+1}2$ edges that can be completed by adding one edge at a time to form a new $K_{d+2}$. Recursively split along separators of size $d$, allocating missing separator edges between sides so each remains minimally weakly saturated. Stop at $d+1$ vertices. For a leaf set $A$, let $[A]$ be the determinant with columns $(p(v),1)$ in increasing label order.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 3, Theorem 1.4

Theorem 1.4. Let r≥4 and let Gbe a minimally Kr-weakly saturated graph on at least
r−1 vertices. Then the pure condition polynomial of G is
$P_G=\pm\prod_{A\in\mathcal A(G)}[A]$.
