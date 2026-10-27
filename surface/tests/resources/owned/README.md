# One opaque owner, explicit ordinary finalization

The first synchronous opaque-owner slice is implemented experimentally. Its
source was frozen at `e8a06d8` before implementation. Its independent oracle is the
unchanged thirteen-case [exit-policy corpus](../exit-policy.json), frozen at
`ee586cc`. The original hand-authored Core client remains a control. This directory
exercises actual Surface generation, checked Core admission and execution,
and native stdio events through the original provider and adapter.

`resource ExitResource using close_owner;` binds an opaque Core nominal and
explicitly selects the finalizer for modeled Surface traps. `using` reuses an
existing reserved word; it does not introduce `finally` as a new keyword.
Ordinary completion is explicit: match the operation and finalizer Results and
choose the public `Report` value in source. The compiler must neither choose an
error-precedence policy nor lose zero-valued errors.

Acquisition initially appears only as a direct match scrutinee. Its successful
arm binds one noncopy owner. `edit` retains exclusive custody on both ordinary
exits; `take` consumes it on both. All ordinary paths must consume the owner.
Arithmetic/domain guards and checked Surface-helper trap returns must invoke the
selected finalizer once while the owner is live. Acquisition refusal has no
owner to finalize. After a consuming call, even an invalid returned payload must
not cause a second finalization. A trap publishes no ordinary output.

The original checked Core forwarding library remains a control. The direct
binding in `direct.vive`, frozen at `40c83ca`, calls the original provider without
that adapter: the unique owner formal is selected by exact nominal type and
custody mode, independently of its Surface parameter name. Scalar inputs still
match exact Core names. Both source argument order and Core physical formal
order remain significant. A name difference alone needs no forwarding function.
Provider origin and host grants are unchanged; no immutable snapshot is implied.

Required source rejections are frozen in `rejections.json`. They target owner
copying, abandonment, repeated consumption, branch disagreement and unsupported
escape. Complete generated programs must also pass Core's independent checker.

This first slice excludes Core Fault, native faults, process death, asynchronous
cancellation, multiple simultaneously live owners, owner containers/transfers,
loans and general automatic ordinary-return cleanup. No resource guarantee is
claimed outside the tested synchronous profile. It does not complete all 24
resource profiles or change the public word-only export ABI.

## Reproduce

Build Core's `Vive.Values.Declarations`, `vive` and `nativeC` targets first, then
run from the repository root with its pinned Lake installation:

```sh
python3 surface/tests/resources/owned/replay.py --lake PATH_TO_LAKE --cc clang \
  --artifacts /tmp/vive-owned-clang --report /tmp/vive-owned-clang.json
python3 surface/tests/resources/owned/replay.py --lake PATH_TO_LAKE --cc gcc \
  --artifacts /tmp/vive-owned-gcc --report /tmp/vive-owned-gcc.json
python3 surface/tests/resources/owned/holdouts.py --lake PATH_TO_LAKE \
  --artifacts /tmp/vive-owned-holdouts --report /tmp/vive-owned-holdouts.json
```

Use fresh artifact directories. Neither harness silently skips missing native
or reference stages. The main replay preserves the original provider, adapter
and literal oracle. Later holdouts are labeled separately: narrower boundary
domains, invalid acquisition/read/finalizer payloads, a shared helper's trap,
and an argument trap before a consuming call. They test both compilers at O0,
O2 and with ASan/UBSan. Three admitted semantic mutations must differ from the
oracle; deleting either ordinary or trap finalization must fail Core custody
checking, whether at a join or the function exit.

The source checker tracks original binding identity, branch agreement and
short-circuit consumption. A function may acquire a new owner after consuming
its previous one; it may not hide a second live owner inside a Surface helper.
An ordinary branch that consumes and returns does not force a continuing branch
to consume prematurely. Owner assignment, parameter escape and loop use remain
rejected. Generated Core keeps owner slots nominal, never initializes them from
word zero, and never substitutes generic dropping for the selected finalizer.

For the direct provider replay, add `--binding direct` to `replay.py`. Run
`holdouts.py --mapping` for the separately labeled mixed owner/scalar cases:
reversed physical scalar order, a zero error, invalid output after consumption
and acquisition refusal. A mutation that swaps actual scalar arguments must
still pass Core admission and fail the independent expected result.
