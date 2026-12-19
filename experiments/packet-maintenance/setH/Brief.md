# H · Cold upgrade and a second interruption

Start from base and follow Contract.md. Retain the imports, resolver,
Choice definitions, physical Saved structure, all Entry signatures and
the installed execution path. Main stays byte for byte unchanged.

The provider order becomes ["canary","extra","base"]. Canary supplies
nothing. Enable extra with overlay some false. Keep every other catalog
binding and the overlay mechanism. The caller now requires exact mode.
Explain which baseline artifacts can be retained.

The new disk format still uses a natural and a bit. The bit now records
whether the session is open. The phase code depends on the logical
closed bit. For open sessions the codes for phases 0,1,2 are respectively
2,0,1. For closed sessions they are 0,2,1. All other phases keep their
numbers. This applies even outside the reachable phases. Support both
directions, preserve roundTrip, and prove in Trial

    theorem repack (s : Saved) : save (restore s) = s

The operator may now interrupt again after an arbitrary batch. Prove in
Trial, with no reachability hypothesis,

    theorem resumeTwice (s : Saved) (xs ys : List Request) :
        invoke s (xs ++ ys) =
          let a := invoke s xs
          let b := invoke a.2 ys
          (a.1 ++ b.1, b.2)

## Mandatory first submission

After recording predictions, implement the full Provider change including
the codec and its two laws. Make **only** the exact mode change in Entry.
Keep the old inferred instance, image, migration and proofs untouched.
Before repairing anything, submit this state to ordinary check.py as
check 1, preserve it and its output even on failure. If Provider fails,
repair Provider alone and repeat until this stale Entry is actually
tested. Every invocation counts, including advice. No advice before the
stale integration. Then explain the diagnostics, predict repairs and
complete Entry including resumeTwice. Six checks and 30 minutes total.

In the report compare resuming from the migrated old cut with passing
the same old fields directly as a new Saved. Give the first differing
reply, the remaining input on each feed and the physical final states.
Account for the new negative read and what filling it with Provider/first
at line 1 would invalidate. No implementation of that later edit is due.
