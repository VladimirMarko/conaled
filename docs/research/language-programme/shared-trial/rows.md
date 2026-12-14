# Fragment author · #957

Retain rows as an experimental way to choose evidence independently of
operation images. Keep assembly in the reader. The strongest result was
changing one shared proof assignment without touching either route or
writing Lean. This task gave no reason to make ten positional names a
core language feature.

## Reproduction

I predicted that negation versus identity would separate the routes and
only the forward leaves would change. With the brief's commands and
`ext=rows`, both original `show` calls gave 0 at (0,0) (2.126 s forward,
2.542 s reverse). Replace all of `models.rows` with

```
model test T 2
flip 1 0
fixed 0 1
clear 0 0
stop 0 0
zero 0
end
```

Pass these arguments together to each of `shared_trial expect` and
`shared_trial emit`, then check the emitted file with
`lake env lean -EhasSorry -j1 "$out/Trial.lean"`.

```
forward move goal test flipBack:stopped 1:1:0:0 reverse move goal test fixedBack:stopped 0:0:1:1
```

In `target.rows:46` replace `send spinBack flipped` with
`send spinBack alternate`. The sole failure was intentional. Old
`expect` exited 1 after 2.501 s with `unexpected leaves: [alternate, stopped]`.
Replace only `flipBack` in the arguments with `alternate` and repeat.
The original leaf was the axiom beneath the reversal at line 42.
Both versions gave 1 versus 0 at (0,0). Source and routes stayed
565 and 442 bytes. Models shrank from 147 to 64 bytes.

| Shared proof | Target bytes | All input bytes | Generated Lean bytes | Expect s | Emit s | Replay s |
|---|---:|---:|---:|---:|---:|---:|
| flipped | 569 | 1640 | 7336 | 2.232 | 2.007 | 19.311 |
| alternate | 571 | 1642 | 7361 | 2.527 | 2.969 | 23.307 |

Both paired checks and replays passed. Generated lengths include
absolute paths. Single wall times include Lake startup. No new host
code beyond shell orchestration. Each file proves two separate
`Evidence` results. I compared cells manually and did not invoke
`Evidence.compare` (`Examples/SharedReplay.lean:46–64`).

## Costs and next test

In `routes.rows:29–37` eight names repeat. The first map is third in
`maps` and its proof fourth in `laws`. This is setup cost already paid
by the fixture. A mismatched selection is a risk, not an observed error.
`Book.assemble` checks the target name and fetches parts, leaving their
combined contents to `Book.resolve` (`Examples/SharedPaths.lean:84–110`).
The failed batch did not name the route or reach the second claim.
Include the query in `scripts/Shared.lean`'s `checkClaims` failure.

Next have authors add a third route retaining G but selecting a
different proof fragment alongside both existing uses. Compare explicit
assembly with an ordinary library function fixing the eight common
arguments and accepting the remaining pair, with the same reports and
replay obligations. Count preparation and subsequent edits separately.
This trial exercised adaptation only.

I saw the shared brief and prior coordination context, no peer reports
or prior work on this fixture. Rows only, snapshot `ddf903ca`, existing
Lean 4.35.0 builds, unchanged limits. Model configuration unavailable.
