# weak_compositions — weak compositions of a number into parts, the uniform means of a function of their first part, and the binomial waiting-time sums that bound the smaller of two column sums

A weak composition of $D$ into $n$ parts is a function on the natural numbers that vanishes from the index $n$ on and whose first $n$ values sum to $D$: the exponent vectors of the monomials of total degree $D$ in $n$ variables. `weak_compositions(n, D)` is the finite set of them (`WeakCompositionsFinite`), and `composition_mean(n, D, h)` the mean of $h$ at the first part of a composition chosen uniformly. The chapter studies that mean under the peeling of one unit from the first part, and the mean of a function of one column over a table whose rows are compositions with prescribed totals: `rowTables(J, u)` is the set of tables with a row of total $u(i)$ for each $i$ in $J$ and `columnMean(J, u, f)` the mean of $f$ at their first column.

The counting lemma `CompositionFirstPartTail` says how many compositions of $m$ into $n$ parts have a first part at least $h$, and bounds that proportion by the geometric tail $(m / (m + n - 1))^h$. What the chapter proves from the definitions is the finite counting argument below: a lower bound, uniform in the row totals, for the mean of the smaller of two block sums of a column, which is where a table of two blocks of $k$ rows pays for its smaller side. The bound is stated through the waiting time expression `waitMin(a, b)`, a sum of binomial terms `weightedGap`, whose recursion, bounds and telescoped value are the three `ExponentialMinSum` members.

**The finite counting argument.** In a row of total $a>0$ distributed uniformly over weak compositions into $n>0$ parts, the first part vanishes with probability $p(a)=(n-1)/(n-1+a)$. On the complementary event, removing one unit gives the uniform law for total $a-1$ (`CompositionMeanPeel`). To compare two rows, inspect the left first and inspect the right only if the left part is positive. With $r,s\ge 1$ rows remaining on the two sides, write $z=f(r,s)$ for the waiting time expression in `ExponentialMinSumRecurrence`, and $x=f(r-1,s)$, $y=f(r,s-1)$ for the values after discarding a row on the left or right. For $s\le k$, `ExponentialMinSumBounds` gives $x,y\le z\le k$. Write $q(a)=1-p(a)$. For totals $a,b\ge M\ge 1$, the two losses are $p(a)M(z-x)$ and $q(a)p(b)(M-1)(z-y)$. Since the drops are nonnegative, each loss is at most $q(a)(n-1)$ times its drop. Their sum is at most $q(a)(n-1)$ because $(z-x)+(z-y)=1$. The bound $z\le k$ then gives the comparison with $q(a)(n+k-z)$ in `CompositionMinStep`. At $r=s=k$, the subtracted sum in $f$ telescopes to $k\binom{2k}{k}/4^k$ (`ExponentialMinSumBinomial`).

Suppose that every row total is at least $M$. Condition on the two rows as above using `CompositionProductPeel`. In the first branch a zero on the left removes that row. In the other two branches a positive left part allows the common lower bound to decrease to $M-1$. A zero on the right removes a right row, while two positive parts contribute one to the minimum. Thus $M+r$ decreases in all three branches. Reserving $s$ in the error pays for the right removal and gives the lower bound $M f(r,s)/(n+k)-s$ in `CompositionMinimumLowerBound`. With $r=s=k$, subtract the extraction threshold and exchange the first column with each of the other columns (`CompositionColumnsSum`). This gives `CompositionMinGain` for the whole table without requiring equal row totals. The family `marked_system` reads a table of two blocks as the exponents of a monomial in two blocks of variables, and its diagonal weight $γ^d$ at the total gain $d$ has the logarithm $dν(γ)$: averaging these logarithms gives its mean logarithm bound `DiagonalMean`.

## Definitions

| Member | Statement |
|---|---|
| `WeakCompositionsDef` | `weak_compositions`: num → num → set(num → num) |
| `CompositionMeanDef` | `composition_mean`: num → num → (num → real) → real |

## Members

| Member | Statement |
|---|---|
| `WeakCompositionsFinite` | Every part is bounded by the total, so there are only finitely many weak compositions for a given total and number of parts. |
| `CompositionFirstPartTail` | The weak compositions of m into n ≥ 1 parts number binomial(m + n − 1, n − 1), and those whose first part is at least h ≤ m number binomial(m − h + n − 1, n − 1). So the first part of a composition chosen uniformly is at least h with probability at most (m / (m + n − 1))^h: a geometric tail, uniform in the number of parts and the total. — card |
| `CompositionMeanPeel` | In a uniform weak composition of $m+1$ into $n$ parts, the first part is positive with probability $(m+1)/(m+n)$. Given this event, subtracting one from it leaves a uniform composition of $m$. |
| `CompositionColumnsSum` | Summing a function of one column over all columns and all tables of weak compositions gives $n$ times the sum for the first column. |
| `CompositionProductPeel` | Condition the mean over a product of rows on the first part of one row. A zero removes that row, and a positive part reduces its total by one and shifts the function being averaged. |
| `ExponentialMinSumRecurrence` | The binomial expression $f$ for two waiting times satisfies $2f(r+1,s+1)=1+f(r,s+1)+f(r+1,s)$. |
| `ExponentialMinSumBounds` | The waiting time expression vanishes on both axes and increases by at most one in each coordinate. In particular $0\le f(r,s)\le s$. |
| `ExponentialMinSumBinomial` | The sum of $(k-j)\binom{k+j-1}{j}/2^{k+j}$ over $j<k$ telescopes to $k\binom{2k}{k}/4^k$. |
| `CompositionMinStep` | The first-arrival recursion bounds the loss from a zero first part when the two rows have possibly different totals, both at least $M$. |
| `CompositionMinimumLowerBound` | If each row total is at least $M$ and the right side has at most $k$ rows, the mean of the smaller first-column sum is at least $M f(r,s)/(n+k)-s$. A constant shift and a pointwise majorant are allowed. |
| `CompositionMinGain` | For two blocks of $k$ rows with totals at least $M$, the positive part of the smaller column sum minus $B$, averaged over all tables and columns, is at least $\frac{Mk}{n+k}(1-\binom{2k}{k}/4^k)-k-B$. |
