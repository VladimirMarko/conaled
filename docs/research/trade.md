# Buy a directory earlier when retry ranks can change

Keep the [paired counter's price](paired-credit.md#price-and-state).
For a positive tail length t, a hit of rank e+1 costs 1+e
until purchase. A purchase after answering costs t+1 including
the write. Later hits cost one. Otherwise a changed state costs
one write. Take N ≥ 1 successful hits with excesses below t.
For total excess S and first
excess a the minimum with advance knowledge is

    N + min(S, a+t+1).

No one gets to avoid the first scan. Start at zero credit.

## A threshold alone suffices

Keep exact credit below a positive threshold H ≤ t. Advance by e
on each hit and buy when the new credit reaches or exceeds H.
Zero excess is a self-loop. Even the cheapest positive excess
changes the selector. This is the [exact counter](retry-budget.md)
with its decision threshold detached from the fee.

For a suffix with maximum excess at most M beginning at credit i,
[Trade.bounds](../../Applications/Durability/Trade.lean) gives
both inequalities for its price P.

    P         ≤ 2N + S + (t if i+S ≥ H, otherwise 0)
    P + i + 1 ≤ 2N + t + H + M

For the first, each hit can pay its own write. A purchase then
needs only the remaining t. For the second, before a purchase
the excess paid advances the credit by exactly that amount.
At purchase the old credit is at most H−1 and the last scan
adds at most M. These bounds charge every write, including
consecutive writes of distinct credits at excess one.

Take H = ⌈pt/q⌉ with 0 < p ≤ q. Against scanning, a purchase
requires S ≥ H and hence t ≤ qS/p. The first bound gives
factor 1+q/p. For constant ranks use M = a and H ≤ t in the
second bound. This gives factor two against buying immediately,
so 1+q/p covers either choice. For changing ranks take M ≤ t+1.
Using qH ≤ pt+q gives factor 2+p/q against buying immediately.
The larger of 1+q/p and 2+p/q covers either choice.
The Lean lemma `mixed` combines them directly at factor 2+p/q
when qt ≤ (q+p)H. The maximum for arbitrary p/q follows from
the two separate estimates above. With p = 2
and q = 3 the [checked bounds](../../Applications/Durability/Trade.lean)
are 5/2 on stable ranks and 8/3 on changing ranks.

A sequence of zeros can last forever. Every finite prefix still
has price N. A sequence of ones reaches purchase after H hits.
Ignoring ones would also avoid buying but requires a different
analysis. The exact update already suffices.

## How far a stable guarantee can go

Assume an arbitrary deterministic selector with no free clock
and stable factor 1+q/p. Give it m hits of excess e for which

    q m (1+e) < p (t+m).

It cannot buy during that prefix. Buying on hit r ≤ m requires
changing state on all r−1 earlier hits, since an unchanged state
would repeat forever at that excess. Its price through purchase
would be r(1+e)+r+t, so comparison with scanning would require
p(t+r) ≤ qr(1+e), contradicting the displayed inequality since
q ≥ p. Now append two hits of excess t−1. The first costs t and
either purchase or the second scan costs at least t.
[Trade.forced](../../Applications/Durability/Trade.lean) thus
gets a lower bound m(e+1)+2t even dropping earlier writes.

For fixed positive p ≤ q choose m = pk, e = k and
t = qk(k+1), for positive integers k. The strict condition holds
because q m (1+e) = pt. These ranks are available. Buying
after the first hit costs m+2+e+t+1. Dividing both prices by
t and letting k grow shows that no mixed factor below 2+p/q
works uniformly under the stated stable guarantee. In particular
8/3 is sharp for a stable allowance of 5/2. This limiting
argument uses the finite inequality proved in Lean.

The two factors coincide at p/q = (√5−1)/2. This is the
infimum of the uniform mixed bound over deterministic readers,
namely (3+√5)/2. Indeed a smaller mixed guarantee would also
apply to stable inputs. Choose a rational p/q just above the
crossing so that 1+q/p still exceeds that guarantee. The lower
bound then contradicts it. Rational thresholds approaching the
crossing achieve the infimum arbitrarily closely.

## The finite choice at 31 records

At t = 31 use H = 21. [Trade.worst31](../../Applications/Durability/Trade.lean)
bounds every history at 86/35 times the minimum. Against scanning
the first price inequality gives at most 54/22, using N ≥ 1
and S ≥ 21 when the fee is charged. Against buying immediately
we need only consider S ≥ a+32. With e ≤ 30 this takes at least
three hits. The second inequality gives P ≤ 2N+81. If a = 0
the initial self-loop saves one from this bound. The result is
at most 86/35 at N = 3 and decreases thereafter. With a positive
the extra term in the denominator more than covers the write.

The sequence 0,20,30 attains the bound. In fact no deterministic
reader under these charges improves it, even with unlimited state.
[Trade.adversary31](../../Applications/Durability/Trade.lean)
needs at most six requests. Start with excess zero. A purchase
already costs 33 against one. Otherwise inspect whether this
step changes state.

* If it leaves the initial state intact, try excess 20. A purchase
  there can also be triggered by 20 alone, costing 53 against 21.
* If the first step changes state, try 19. A purchase on this
  second request costs 54 against 21, including the first write.

If the second step stays in place, repeat that excess until five
copies have been seen. Determinism prevents buying, so even the
cheaper such run costs over 100 against 38. Otherwise the reader
has paid exactly 23 for the first two hits, including writes.
Jump to 30. Buying costs 86 against 35. If it waits, append two
more hits of 30. Those last two alone cost at least 62, giving
at least 116 against 37. All decisions see just current state
and current excess. A free clock or an uncharged write would
change the argument.

## Journal comparison

The [counter adapter](../../Examples/PairedRetry.lean) runs either
counter through the same policy. Its `counter_cost` uses the successful
hits and fixed tail of the [paired reader](paired-credit.md#run-a-real-selector).
Reply and keyed read agreement still apply to any requests from
a valid represented start. Arithmetic, payload staging and physical
durability are outside the logical charge.

Before purchase the new reader has 21 possible credits, requiring
five bits. The paired reader uses 16 states in four bits. The old
exact reader uses 32 in five bits. Purchase is visible from the
selected directory. No reader has a free clock.

Run the [examples](../../Examples/Balance.lean).

```sh
direnv exec . lake build Examples.Balance
printf 'import Examples.Balance\n#eval StyleRepair.Publication.Restart.Maintenance.Budget.Balance.display\n' | direnv exec . lake env lean --stdin
```

Columns give N, first excess, total excess, old exact charge,
paired charge, new charge and minimum.

```text
[80, 0, 0, 80, 80, 80, 80]
[20, 1, 20, 60, 40, 60, 40]
[21, 1, 21, 63, 42, 94, 42]
[80, 1, 80, 175, 160, 153, 113]
[10, 2, 20, 40, 40, 40, 30]
[11, 2, 22, 44, 44, 75, 33]
[7, 3, 21, 35, 35, 66, 28]
[3, 7, 21, 27, 27, 58, 24]
[1, 21, 21, 23, 23, 54, 22]
[2, 20, 50, 85, 85, 85, 52]
[3, 0, 50, 86, 86, 86, 35]
[3, 0, 60, 96, 96, 65, 35]
[6, 4, 76, 88, 88, 88, 42]
[8, 5, 90, 106, 106, 69, 45]
[16, 2, 98, 85, 85, 77, 50]
[16, 30, 98, 81, 81, 78, 78]
```

At 21 hits of excess one, buying on the last request costs 94
against 42 for pairing. After 80 such hits, earlier purchase
wins at 153 against 160. Six hits of excess five followed by
two of excess 30 cost 69 against 106. This trade makes sense
when changing ranks matter enough to give up one bit and the
stable factor of two.
