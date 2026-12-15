# Transfer with two uses of cross

Keep positional calls available for repeated use. Prefer explicit source on this single client. Labelling each call helped explain traversal direction but did not pay for itself, and the repair needed no change to the pattern.

## Prior exposure and procedure

I wrote the independent author assessment for #1040 and saw #1028's solutions, the original brief, issue and inherited project coordination. I knew the proposed table idea. The frozen protocol, problem, CLI and example entries were supplied for this follow-up. This was my first encounter with this problem. No peer drafts, post-problem coaching or mechanism changes. I used the project shell, supplied call script, ordinary text utilities and a local counter. Author configuration details were unavailable. This measures one exposed agent's matched drafts, without independent authors per condition.

I wrote ordinary.forms first. The explicit theorem cross uses xy followed by symmetry of zy. I left it intact, copied join from the table, and gave cross a local pattern meet with forward and reverse as roles. I wrote guess.forms independently of the expander. Both pos and via passed --check against it before any offers. The ordinary reference was supplied separately via --reference. I used five of six allowed offers, in the order logged in attempts. No unplanned failures. The three initial variants and repair passed both builds and both checks, filling twelve arguments each. Their expanded.forms files have identical bytes. I inspected the expansion and checked that the two applications use ab with cb and cd with ed, all applied to t. The independently written ordinary proof was checked via the reference and ordinary rebuild of each expansion, without a separate timed invocation on the reference alone.

## Source and checking

Each pair gives normalized ASCII bytes and identifier occurrences. Totals include all imports, definitions, statement, proof, omissions and one LF per form. Body excludes declaration closing parenthesis and trailing LF. See count.py and measurements, where the body column includes these two extra bytes.

| Route | Body | All setup | With join available |
|---|---:|---:|---:|
| Explicit | 124 / 35 | 674 / 165 | 674 / 165 |
| Individual | 136 / 26 | 686 / 156 | 686 / 156 |
| Positional | 73 / 17 | 734 / 165 | 681 / 156 |
| Labelled | 128 / 23 | 789 / 171 | 736 / 162 |

The separate exact reference costs 674 / 165 once if newly authored. The existing join costs 53 / 9 and meet costs 58 / 9. Positional use saves 51 bytes per identical body, so the second such body would pay for meet with join available, the third for both from scratch. This extrapolation assumes identical savings and shared declarations. All routes retain the same proof steps. Summed CLI phase times were 15.289, 15.142 and 15.178 seconds for individual, positional and labelled. The deliberate failure used 10.519 and the repaired offer 15.250 seconds. Logs retain separate phases. Single serial runs do not resolve small speed differences.

## Reading and repair

See reader.md for my pre-run predictions. One lookup of join sufficed. I could follow the two paired witnesses and the common binder without inspecting generated code. I had to settle whether reverse described a proof's orientation or what cross does with it. The definition settles that. Positional calls pair the witnesses economically. The labelled role is useful for explaining a disagreement even if omitted in everyday calls.

I replaced cb by other only in the first meet. Both Lean builds succeeded. The reference check stopped at across. The CLI reported the original call at 18:14, argument 6, role reverse, actual (other t) and requested (cb t). That identifies the right site directly. “With an explicit application” could suggest expanding the whole call. Replacing one identifier in place sufficed (repair.diff). The failed draft cost three additional bytes. The repair restored via.forms byte for byte. This was a planted error known to me, so the diagnostic result demonstrates location and repair, without measuring discovery time or proving labels necessary.
