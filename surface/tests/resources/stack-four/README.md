# Four ordinary opaque acquisitions

The [scan](program.vive) finds the least byte among three or four files.
Failure handlers close the files in reverse order. After an ordinary
provider refusal the first error survives later valid cleanup errors.
A malformed ordinary cleanup result still refuses the call.

```sh
./vive check surface/tests/resources/stack-four/observe.vive
python3 -m unittest surface.tests.component.test_owner_stack
```

The [client](observe.vive) adapts both scans to the shared C test harness.
Its two names select the harness slots for three and four files. The
[provider](../compound-failure-scopes/provider.vive) and [observer](observer.c)
record each read, close and live file. The suite compares the scripted
Reference and native C results with all 29 [file histories](CASES.json)
and both [invalid inputs](ENTRY-GUARDS.json). Swapping the first two
reads preserves the minimum but changes the recorded events.
The [transfer example](transfer.vive) retains the middle input while a
helper takes the two other owners.

## Historical qualification

The #408 packet was frozen before changing the ordinary acquisition cap from two
to four. The
actual Core wrapper checks12 procedures; Source rejects the third acquisition
with S_RESOURCE, as expected. Baseline receipt: `/tmp/vive-owner-stack-baseline-408.json`.
Source admission and three initial physical-file development probes now pass.
The first full receiver at `c6d5beae6` failed before execution (command45) from
mixed local Lean IR/reference artifacts. A targeted Run/Load dependency refresh
and the unchanged failing call passed. The complete retry at `3bb5b8990` passes
with actual runner and isolated supervisor exit0:407 commands (388zero,19expected2),
62 Reference/124 native observations from the29 manual+2 entry histories.
Eight new negatives/two positives, one explicit historical Source-only adoption
and11 old refusals pass. The separate admitted read-order mutation preserves
words but fails the native event oracle (one additional Reference/native run).
All161 project Lean import artifacts remain unchanged before/after. Five ELF
outputs retired:152,896 logical/167,936 allocated bytes; the earlier smoke ELF
was retired separately,28,672 allocated bytes.
The failed receipt stays at `/tmp/vive-owner-stack-runtime-408/report.json`;
no source or oracle was adjusted to repair the tool installation.

The [contract](CONTRACT.md) chooses existing explicit using keep semantics,
29 manually authored histories, a separate data-only Core model and an actual
four-file observer. CASES.json uses compact field formatting with exactly the
same parsed values as the independent author's original packet. Two separately
labelled [entry controls](ENTRY-GUARDS.json) require unused input domain guards
before any file is acquired. All ordinary callback outcomes remain in the native
event log even when keep retains the first public cause.

[Neighbor controls](NEIGHBORS.json) preserve one-owner count/helper/provider
limits, LIFO and no-copy rules. [Adoption](ADOPTION.json) preserves the historical
third-owner refusal and the untouched42 two-owner histories/model/observer.
No new default error policy, native owner ABI, concurrency or OS-adapter theorem
is proposed. The 77 affected Source methods pass normally and under optimized Python.
Full raw receipts: `/tmp/vive-owner-stack-runtime-408-second/report.json`.
These finite tests establish no native/OS refinement, cancellation, performance
or whole-agent token result. [Immutable retention](../../../../docs/research/results/owner-stack-four-linux.json)
preserves165 release members,404 exact source/Git captures and161 compiled-import
identity records as metadata. Fresh download, exact inventory, isolated restore
and optimized saved inspection exit0 without target reruns. No compiled Lean
cache, private configuration or credentials are bundled; original failure and
repair receipts remain distinct from the successful retry.
