# Two turns saved in the 3n ± 1 game

In [Ingo Althöfer's game, Prize 3](https://althofer.de/collatz-prizes.html), a move from an odd integer $n>1$ chooses $3n-1$ or $3n+1$ and removes every factor of two. Whoever first reaches 1 wins. We treat 1 as a loss for the player to move.

**Theorem.** For $x\ge1$ and either sign, the positions $32x\pm1$ and $36x\pm1$ have the same outcome. If the outcome is decisive, the smaller position needs exactly two more moves to force a decision. Thus a least draw cannot be of the form $36x\pm1$.

**Finite check.** Every positive odd start below $10^{10}$ resolves. Counting the terminal 1 among the losses gives 2,636,237,262 wins and 2,363,762,738 losses. The theorem is formalized in Lean. The finite check uses two separate programs. The question for all odd starts remains open.

## Why three moves reduce to one

Let $V_d(n)$ be the outcome that can be forced in at most $d$ moves, or $U$ if neither player can yet force a decision. For even arguments evaluate the odd part. In the order $L<U<W$, write

$$R(a,b)=-\min(a,b),$$

where negation exchanges $L$ and $W$ and fixes $U$. One step combines two children's outcomes by $R$. Three overlapping layers satisfy

$$R(R(R(a,b),R(b,c)),R(R(b,c),R(c,d)))=R(b,c).$$

Indeed $R(R(a,b),R(b,c))=\min(b,\max(a,c))$. The smaller of this and $\min(c,\max(b,d))$ is $\min(b,c)$.

For either fixed sign $s=\pm1$ the children of $4m+s$ are the odd parts of $6m+s$ and $3m+s$. Follow the successive rows starting at $32x+s$. Each adjacent pair in a row gives the children of the position immediately above it. Take odd parts where needed.

| Depth | Positions from left to right |
| --- | --- |
| 0 | $32x+s$ |
| 1 | $48x+s,\quad 24x+s$ |
| 2 | $72x+s,\quad 36x+s,\quad 18x+s$ |
| 3 | $108x+s,\quad 54x+s,\quad 27x+s,\quad 27x+2s$ |

The central pair in the last row are the children of $36x+s$. Applying the identity gives $V_{d+2}(32x+s)=V_d(36x+s)$ for $d\ge1$. It holds at $d=0$ as well since the first three rows avoid 1. Iteration yields

$$V_{d+2k}(4\cdot8^k x+s)=V_d(4\cdot9^k x+s).$$

[Game.lean](Game.lean) proves these identities and persistence once a decision has been reached. `ThreeGame.first_shift` gives the exact difference between the earliest decisive depths. `ThreeGame.draw_iff` handles outcomes that stay unresolved at every depth.

```sh
lake build
lake env lean Check.lean
```

Only Lean 4.36.0 and its standard library are needed. [Check.lean](Check.lean) prints the axioms of the main results.

## Reproducing the count

Both searches use the original moves, independently of the shortcut. A position wins when one child has a proved loss. It loses when both children have proved wins. Every cached decision therefore follows from earlier decisions, starting at 1. Encountering a live recursion, reaching a resource limit or approaching integer overflow returns an unknown value. An unresolved starting position stops the run with a nonzero exit code.

* [C++](sweep.cpp) extracts the odd part of the numerator divisible by four and computes the other child by rounding. It stores five ternary outcomes per byte for odd inputs coprime to three.
* [Rust](scan.rs) takes both odd parts directly and keeps a single bit per earlier start coprime to three. All earlier starts have already resolved. Both programs can omit multiples of three from their main tables because a move never reaches one.

Cache entries for large arguments retain the entire key. A collision can replace an answer and cause extra work. The reported recursion depth measures the program's stack, which uses previously settled positions. It gives no bound on optimal game duration.

Use a positive multiple of 16 up to ten billion. For a quick check replace the limit in both calls by 1000000.

```sh
set -eu
c++ -std=c++20 -O3 sweep.cpp -o sweep
rustc -O -C overflow-checks=yes scan.rs
./sweep 10000000000 > cpp.bits
./scan 10000000000 > rust.bits
cmp cpp.bits rust.bits
sha256sum cpp.bits
```

Bit $j$ records the outcome of $2j+1$, with a one for a win. Within a byte the lowest bit comes first. The full run writes 625,000,000 bytes per program. The SHA-256 digest is

```
0e5389776c7b8f98fb20a05ffc5f816214a267676c0a3d3de6e272645b4525da
```

The first billion positive integers contain 263,841,910 odd winning starts. [Counts by billion](counts.tsv) gives cumulative values and the largest argument expanded. The searches can use positions well beyond the bound on starting values.

## Cross-checking a table

The [C audit](audit.c) reads a full ten-billion table from standard input.

```sh
cc -O3 -std=c17 audit.c -o audit
./audit < cpp.bits
```

It checks the entire two-child recurrence at 3,333,333,332 nonterminal starts. When a child is beyond the table, it checks the implication from a known losing child to a winning parent. It also checks 555,555,554 instances of the shortcut. The finiteness argument for positions whose moves leave the table uses the order of decisions in the two searches.
