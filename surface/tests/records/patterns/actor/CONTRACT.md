# Record pattern effect discriminator — bounded proposal

Reuse the admitted Numbers/vector actor without changing provider declarations,
resource duties, explicit acquisition/release or the two-input scalar ABI.
A private retained-edit `tick_result` wraps existing `tick` in `Ok`. Ordinary
`match` and `Ok(saved) := ... else { release; return 0; }` then project the same
copyable Pair. The accepted wrong-policy neighbor calls the wrapper twice and
uses first.left/second.ready. All programs drain and release the single owner.
There is no `using` marker and no new ownership or resource profile.

For [7,1], the ordinary-match and pattern versions each push once and return
7 + drained length1 = 8. The duplicate policy pushes twice and returns9. These
are explicitly reused old actor values/Reference predictions: one allocation,
no held elements and no fault after release. Both pushes fit the old four-word
initial growth capacity. They are not new blind independent numeric histories.

The wrapper deliberately preserves tick's existing push-refusal policy:
Pair(0,false), now inside Ok. The terminal Err fallback's owner settlement is
Source admission coverage; these rows do not observe that branch at runtime.
No invented provider refusal or raw pointer/call counter is introduced.

Root should check ordinary-match admission first, then existing pattern admission,
and only then replay the three finite effects with the same provider and observer.
If either Source needs admission widening, stop and report the missing composition
instead of altering the feature. No compiler execution or implementation/output
inspection was performed by the author. Scalar/native output plus Reference heap
observations can discriminate this concrete duplicated effect; they establish no
universal evaluation-count or native cleanup theorem.
