# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229691 recurrence for five-column three-colour arrays with two defects

## Original statement

    For each positive integer $n$, let $a(n)$ count the $n\times 5$ arrays with entries in $\{0,1,2\}$ that satisfy the following two conditions.
    
    - Exactly two bonds join cells of the same colour. Using zero-based coordinates, the bonds are the horizontal pairs $(i,j)$ and $(i,j+1)$ and the antidiagonal pairs $(i,j+1)$ and $(i+1,j)$, with both cells in the array. Each bond is counted once.
    - Colours are introduced in row-major order. Whenever a colour occurs, each smaller colour has already occurred in an earlier cell. A colour need not occur.
    
    Prove that for every integer $n\ge 8$,
    $$
    \begin{aligned}
    a(n)={}&45a(n-1)-729a(n-2)+4995a(n-3)\\
           &-13122a(n-4)+14580a(n-5)-5832a(n-6).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229691 (2013), FORMULA, first empirical recurrence.

## Definitions and assumptions

    The strip has open boundaries, with only the specified horizontal and antidiagonal bonds. The sequence starts at $n=1$. The recurrence is an equality in $\mathbb{Z}$.
