# MO 415350 | Exact reduction and finite search

[Question](https://mathoverflow.net/questions/415350) · [Left to Solve](https://lefttosolve.com/p/mo-415350)

**Open.** Does there exist a positive integer solution of
`x³ + 1 = (x − k)y³` with `0 < k < x`? This branch records partial progress by
@lee-young-jik with Codex. It contains no proof of global nonexistence.

## What Lean proves

For each x > 1 and y > 0, a suitable k exists if and only if there are natural
numbers a, b satisfying all five conditions below.

1. y = ab
2. a³ divides 3(x+1)
3. b³ divides f = x² − x + 1
4. x² < y³
5. x < 3b³ + 2

See `Bounds.lean`, theorem `CubicSearch.exact_test`. Checked with Lean and
Mathlib v4.34.0. With this version of Mathlib in a Lake project, run
`lake env lean Bounds.lean` using the path to the file. Both axiom checks
report only propext, Classical.choice and Quot.sound.

For necessity put t = x+1, a = gcd(y,t), b = y/a and c = t/a.
Cancelling a from y³ | tf gives b³ | cf. Since gcd(b,c)=1 we have b³ | f.
Also a³ divides both t³ and tf, hence their difference 3tx.
Cancel x since gcd(a,x)=1. Now x² < y³ ≤ 3(x+1)b³ gives the stated bound.

Conversely write 3t = a³u and f = b³v. Either 3 divides u, or 3 divides a.
In the second case 9 divides t, so f = t² − 3x is 3 modulo 9. Thus 3 divides
v. In both cases d = uv/3 is an integer and dy³ = x³ + 1. From x > 1 and
y³ ≥ x² + 1 we get 0 < d < x. Take k = x − d.

## Computation

For B = 10^9 the program checked every possible x from 2 through
31,622,776,601,683, the largest integer with x² < B³. It found no solution.
This finite calculation is separate from the Lean proof. It makes no claim
about x above this range, even for small b.

* b³ ≤ f ≤ x² implies b ≤ B. For b = 1 only x = 2,3,4 need checking.
* Every prime dividing b is 1 modulo 3. Indeed f has no root modulo 2 or 9.
  At any other prime the negative of a root has order 3. There are exactly
  two simple roots at each such prime. The code combines the prime-power
  roots by CRT and lifts each residue modulo b twice to obtain a root modulo b³.
* For b > 1 the residues 0 and 1 are impossible. Each root therefore gives
  at most three candidates by adding 0, b³ or 2b³. Discard x above the limit.
* For fixed x,b take the largest a with a³ dividing 3(x+1), by extracting
  prime cubes. This maximizes (ab)³ and preserves all other conditions.
  The program compares x² with y³ by dividing x = qy + r and computing
  floor(x²/y²) = q² + floor((2qr + floor(r²/y))/y). If y > 10^9 the inequality
  holds immediately. All comparisons use integer arithmetic.

### Reproduction

Build with a 64-bit C++17 compiler, e.g. `cl /O2 /EHsc /std:c++17 search.cpp`
in an x64 developer prompt. Allow about 4 GB of memory. Run
`search.exe 1000000000` and `python verify.py 1000000000`.

```text
B=1000000000 X=31622776601683 roots=275664420 tested=27192 hits=0
275664420
```

The independent Python check counts roots for 2 ≤ b ≤ B, before the cutoff
on x. It checks the count, not the individual residues or the final tests.
For b coprime to 3, the count at b is the sum of μ²(d)χ₃(d) over divisors d
of b, by the two-root rule above. Expand μ²(d) as the sum of μ(k) over
k² dividing d, then count the remaining pairs by a hyperbola split.
The verifier also checks this formula by direct enumeration through b = 31.
