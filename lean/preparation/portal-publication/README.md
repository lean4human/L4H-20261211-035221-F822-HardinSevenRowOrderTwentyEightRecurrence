# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s order-28 recurrence conjecture for seven-row arrays

## Original statement

    Let $a(k)=T(7,k)$ be the number of arrays of seven rows and $k$ columns that satisfy the rules below. Hardin’s empirical assertion is that there exist integers $c_1,\ldots,c_{28}$ with $c_{28}\ne 0$ such that, for every integer width $k\ge 35$,
    $$
    a(k)=\sum_{j=1}^{28} c_j\,a(k-j).
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A233256, entry dated 6 December 2013. The seventh entry in the empirical row list in the FORMULA section. The NAME defines the array count, and COMMENTS displays the first values in row seven.

## Definitions and assumptions

    For each positive width $k$, use entries in $\{0,1,2,3,4,5\}$ and number rows and columns from zero. The upper-left entry is $0$. At every horizontal pair $(r,j),(r,j+1)$ and every antidiagonal pair $(r,j+1),(r+1,j)$ within the array, the two entries are unequal and their sum differs from $5$.
    
    Read the array from left to right in each row and from top to bottom across rows. Every occurrence of $2$, $3$ or $4$ must have a strictly earlier $1$, and every occurrence of $3$ must have a strictly earlier $2$. Colours may be absent. Count every array satisfying these rules once.
