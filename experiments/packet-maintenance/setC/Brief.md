# Caller C

The caller now consumes the exact selected packet witness. Use exact mode
even if both modes currently print identical replies. Keep the provider,
its preference policy, the checkpoint format and all imports unchanged.
Apply the contract to the incoming release. Preserve all existing Entry
names and theorem statements.

Add a public theorem in Entry with the following statement in Trial.
For any resolved preference and any old raw cut representing the source
state, resuming must agree with the ordinary parser under the reference
protocol on every continuation. Compare all replies and the saved result.

```lean
theorem resumed (p : Bool) (hp : preference = some p)
    (old : Raw) (s : Source) (hs : old = encodeState s) (is : List Request) :
    invoke (migrate old) is =
      Prod.map id (save ∘ encodeState)
        (run (referenceRun (ordinary p)) s is)
```

Include in your predictions how using the other Choice of the same type
would affect a successful continuation, including the case when the old
branch view would hide the difference. Keep Main unchanged.
