# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shibata et al.’s Conjecture on Binary Cartesian-Tree Squares of Length at Least Eight

## Original statement

    Does there exist a one-sided infinite binary word $w\colon\mathbb{N}\to\{0,1\}$ such that for every $i,h\in\mathbb{N}$ with $h\ge 4$, the adjacent length-$h$ factors $w[i..i+h)$ and $w[i+h..i+2h)$ have distinct ordered Cartesian-tree shapes?

## Source or original work

    Hiroki Shibata, Takuya Mieno, Dominik Köppl, and Shunsuke Inenaga, Relaxation of Square-Freeness, arXiv:2607.00674v2, 14 July 2026. DOI 10.48550/arXiv.2607.00674. Table 2, printed p. 11 (PDF p. 11), Cartesian-Tree Equivalence, row σ = 2 and column ℓ = 4, the waved ∞ entry. Table 1, printed p. 2 (PDF p. 2), marks the same cell with ?. §2, printed p. 3 (PDF p. 3), defines the half-length threshold.

## Definitions and assumptions

    Positions start at $0$, and the alphabet has order $0<1$. The Cartesian tree of an empty factor is empty. For a nonempty factor, the root is the leftmost occurrence of its minimum symbol. Recursively build the left and right subtrees from the symbols before and after the root, respectively. Compare the ordered tree shapes with vertex labels omitted. A Cartesian-tree square consists of two adjacent factors of equal positive length with identical shapes.
