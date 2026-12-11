# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Generating function and recurrence for cyclic-successor event words

## Original statement

    Let $\mathcal A_q=\{0,\dots,q-1\}$. For a word $w=(w_1,\dots,w_n)$ over $\mathcal A_q$, an equality event is an index $i<n$ with $w_i=w_{i+1}$, with label $w_i$; labels are listed in increasing order of $i$, keeping overlapping pairs (so $000$ has labels $0,0$). The word is admissible if each label after the first equals the preceding label plus one modulo $q$ (empty or one-element label lists qualify). Let $a_q(n)$ be the number of admissible words of length $n$, with $a_q(0)=1$, and $S_q(x)=\sum_{n\ge1}a_q(n)x^n$. For every integer $q\ge2$: $S_q(x)=\frac{qx(1-(q-3)x-(q-1)x^2)}{(1-(q-1)x)(1-(q-2)x-qx^2)}$ in $\mathbb Q[[x]]$; $a_q(0)=1$, $a_q(1)=q$, $a_q(2)=q^2$; and for all $n\ge0$, $a_q(n+3)=(2q-3)a_q(n+2)+(-q^2+4q-2)a_q(n+1)-q(q-1)a_q(n)$.

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    $q\ge2$.
