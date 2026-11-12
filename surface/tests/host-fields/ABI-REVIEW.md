# Baseline raw-publication gate — stopped before build

Command, run before any C/Rust build:

```
core/.lake/build/bin/nativeC bind-rust \
  surface/tests/host-fields/direct-core.vive \
  /tmp/vive-host-fields-runtime-1112/marshal-review \
  core_run vive_host_fields_review
```

Untouched generated `.c`/`.rs` are retained in that output directory. The generated
Rust raw declaration is `entry(api, root, gate) -> Output`, where Output is repr(C)
`{ok:bool,f2:u64}`. The same public C symbol returns that struct BY VALUE. Its false
path is explicitly `{.ok=false}`, which zero-initializes f2. The safe Rust adapter
maps true to Some(f2) and false to None.

There is no caller result pointer at this boundary. Calling this same symbol with
an observer-only raw companion cannot test untouched987654321 caller storage:
that storage is not an argument. The internal static worker vv_p_0 has an output
pointer, but it is a different private symbol/boundary. An external publication
cell written only on successful return would test caller adapter policy, not an
untouched output slot of the existing public symbol.

Frozen physical_output sentinel predictions have NOT been changed. Root was
notified for explicit boundary/oracle review. No generated production code was
modified, no companion fabricated a sentinel, and no C/Rust compile or runtime
was launched. The retained output directory occupies3588 logical bytes, entirely
source evidence; no build cache/executable/object/archive was created.

## Root adoption before runtime builds

Preserve all original CASES values and physical_output forecasts. The selected
public host ABI is by-value, with no caller output pointer. At this boundary,
compare actual status and meaningful success payloads; on failure, inspect the
raw public carrier separately (current generated C initializes its inactive word
to zero). That word is not a meaningful Source result. The untouched987654321
caller-storage gate is not applicable and remains unqualified, rather than being
simulated with observer-owned publication logic. No ABI or worker change.

An observer-only companion may call the SAME entry/host_api marshaling from
inside the generated binding module and return `(ok,raw_word)`. Keep the original
binding and companion/diff, compare safe Option results separately, and reset
legal callback state before each call. Never call private vv_p_0 as a substitute
for the public ABI or infer caller memory from None.
