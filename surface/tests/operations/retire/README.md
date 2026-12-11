# Private typed units: consume Ready, retain its view

This bounded connector accepts one private `view` and one `take` duty tied to
that view. Private `resource` declarations without `using` select no implicit
finalizer. The checked Core terminal must consume the duty on both ordinary
exits and retain the original view. Its source declaration returns a closed
Result with explicit singleton payload domains.

`candidate.vive` consumes the incoming duty. `candidate-trap.vive` then takes
a real `n + 1` domain failure in `Done = 0..0`. `candidate-values.vive` uses
checked locals and branches before consumption. Surface rejects checked
arithmetic and numeric conversions while the duty is live, even for constant
operands. Literals, copies and comparisons of checked values have no refusal
edge. A bitwise operation or shift can also run there if it needs no guard.
For example, `~n` on a full word is safe. On a domain of `0..10`, move
`~n` after the terminal so a range failure can return without losing the duty.

After consumption the usual guards apply. In `n + close_ready(slot,ready)?`,
the terminal settles the duty before addition. If it refuses, propagation
returns before adding.

Emit and admit a private unit through the normal authoring command:

```sh
./surface/vive emit-core-unit surface/tests/operations/retire/candidate.vive \
  --entry retire --core-library core/bench/resource/owned-read/protocol.vive \
  --output /tmp/retire.vive
core/.lake/build/bin/vive check /tmp/retire.vive
```

The emitted `surface_retire` stays private. This is not a native host entry,
public owning ABI, constructor grant, general pending-operation finalizer or
async scheduler. The empty backing view and logical permit are not an OS read.

## Two source origins

The client contains the private sink and a test-only ordinary forwarder accepting
an already-owned `Ready@slot`. The provider contains the original private issuer
and a scripted scalar driver. Only that provider mints Ready. Core links each
canonical file once, so these test origins can mutually import without merging
private authority. This adds no Surface module-cycle support.

The Surface replay queries the original provider before appending the driver,
then admits the complete graph with Core. The published `close_ready` body always
succeeds. A separate controlled provider changes only its final return to `err`
after the same consumption. Success produces `Ok(0)` and this controlled refusal
produces `Err(0)`; both are ordinary Surface results. The post-consumption trap
publishes neither output, leaving the host's **777/888** sentinels untouched.

The five generations exercise full-word Core driver transport. Surface never
receives that generation word; this does not widen Surface numeric domains or
provide event-authentication guarantees.

## Reproduce both controls

With the matching Core tools already built:

```sh
.venv/bin/python surface/tests/operations/retire/control.py \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION \
  --artifacts /tmp/vive-retire-control

.venv/bin/python surface/tests/operations/retire/control.py --surface \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION \
  --artifacts /tmp/vive-retire-surface
```

The original hand-Core control requires 20 Reference and 80 native observations,
plus two private-boundary refusals. Frozen `47fc0239` passed on tools `15193fa1`;
[its original record](../../../../docs/spec/results/surface-retire-control.json)
remains hand-Core evidence.

The generated Surface route requires **30 Reference and 120 native observations**
across Clang O0/O2, GCC O2 and fatal Clang ASan/UBSan. It additionally requires
seven literal source refusals and four generated-program boundary refusals:
private issuer, private sink, a different empty sibling view and raw trampoline
host export. The paired sibling control uses two zero-length views of the same
backing. Equal bounds do not make their identities interchangeable.

Every command, input and output is retained in the chosen artifact directory.
Generated C, binaries and copied fixture modules stay outside Git. A failed or
interrupted report is not a pass; original controls are never relabeled as
Surface execution.

Frozen implementation and Core tools `4d36c1e8` pass the generated route and
the independent peer receiver. The [retained qualification](../../../../docs/spec/results/surface-private-duty.json)
contains every command receipt and observation; `evidence.py` reconciles them
with the literal expected outcomes. The original control retains its own pin.

A separate [Core-carry replay](../../../../docs/spec/results/surface-private-duty-reconciled.json)
repeats both receivers at source/tools `4a656d24`. Its command receipts and
observations are identical to the frozen run; only the five provenance fields
differ. `expand_reconciliation` reconstructs and validates the complete new
record without duplicating those receipts. This is a separately executed run,
not a replacement of the original evidence. Surface compiler source is unchanged.

The [independent Core-team receiver](peer/README.md) keeps a different scalar-73
observer, real allocation denial before minting and exact release assertions.
Its explicit Result adapter counts as test glue; its evidence stays separate.

## Independent zero-step holdout

`candidate-zero.vive` is the Core reviewer's original source, preserved unchanged.
It changes only `n = n+1` to `n = n+0` in the trap candidate. A compiler that
unconditionally fails after the terminal can satisfy the original trap oracle,
but fails this neighbor: zero must preserve `Ok(0)` or `Err(0)` according to the
provider while one must leave the host output sentinels untouched.

Run the same receiver with `--surface --include-zero`. It retains all original
checks and additionally executes ten Reference/forty native zero-step cases.
The combined cohort has 40/160 observations; the earlier 30/120 report is never
relabeled or replaced. The source holdout is independent of the Surface emitter.

Frozen source/tools `684f68b6` pass the complete 40/160 cohort. The
[paired holdout record](../../../../docs/spec/results/surface-private-duty-zero.json)
retains the twenty Reference/eighty native observations for the zero-step and
unchanged trap neighbors, including all 114 command receipts. Its validator
requires both behaviors, the actual candidate paths and fatal sanitizer flags;
the retained subset is not reported as all forty/160 observations.
