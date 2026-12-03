# Four continuations for an owned read

An owned read can finish its target while a cancellation acknowledgement is outstanding. On that path the caller may use the returned buffer, but the identity still has an acknowledgement duty. The Surface team's whole-read experiment isolated four distinct results. This Core control runs its actual provider and sends each result to a separate procedure with the corresponding resource types. [Original Surface cases](../../../../surface/tests/operations/whole_read/cases.json) · [Owned-read provider](../owned-read/protocol.vive)

| Selected continuation | Live resources on entry, in addition to the exact slot view | Observation for the frozen case |
| --- | --- | --- |
| Stale target | `Read<Both>`, unused `Receipt<Ack>` | The pending operation retains word 99 at generation 9. The unused acknowledgement still names 9. |
| Stale acknowledgement | `buffer<word>`, `LateAck` | The caller owns word 0. Identity 9 still awaits acknowledgement. |
| Reusable | `buffer<word>`, `Ready` | The caller owns word 0 and can use generation 10. |
| Retired | `buffer<word>` | The caller owns word 0. The last generation has no successor. |

The client takes both receipts explicitly, including the independently supplied acknowledgement. It calls `target_first`, then `late_ack`, then `recycle` only on the paths where those operations are valid. The four caller continuations are statically named procedures. Their input frames keep their distinct owners and anchors. The paths join after those procedures finish their work and produce compatible observations. [Checked client](finish.vive.in)

All four continuations have the same external test purpose. Each samples its incoming roles and settles any remaining operation using the original provider. Setup and observation have access to the scripted provider's private representation. The client lives in a separate module and calls public operations. The scalar probe exposes the observations **after** the continuation consumes its resources. The control exercises immediate branching. Stored linear sums, captured continuations and a Surface connector remain separate design questions. Both receipts are already present at the start of this particular client. A receipt arriving later needs a later call with retained state. [Fixture](fixture.vive.in) · [Entry](entry.vive.in)

## Checked execution

The Lean observer follows the reference interpreter into the selected procedure and reads its live slots before any sampling or cleanup. A second check constructs witnesses from the actual checked `finish_read` body. For every ordinary callee return, its machine theorem shows that the chosen successor receives exactly the caller slot that was absent from the argument list. The target call preserves the unused acknowledgement in slot 3. The acknowledgement and recycle calls each preserve the returned buffer in slot 9. The two machine lemmas use `propext` and `Quot.sound`. They cover call entry and ordinary return. The original provider has its own source-bound receipt and generation proofs. [Frame observer](Trace.lean) · [Call proof](Custody.lean) · [Provider proof](../owned-read/ReceiptCallers.lean)

The reference and native cases cross five generations with independently matching or stale target and acknowledgement inputs. Values include zero, nine, 2³², and both ends of the final generation transition. The 20 ordinary calls reach all four continuations. Denying the single backing allocation in each of 20 additional calls returns failure, keeps every host output at its sentinel, and enters no continuation. Each ordinary native call frees the original backing pointer once with the expected final word. The reference finishes with zero held elements in every case. Three source variants separately fail at the missing acknowledgement, premature merge with a vacant `Ready`, and attempted recycling of a `LateAck`. [Reproducer](check.py) · [Native observer](host.c)

The checked program has 25 procedures including provider and observation code. Normal issuers at `07792f6d` and the D57 byte-position source `c7cb6a58` emitted byte-identical C (15,799 bytes). Clang 18 ran the ordinary and fault inputs at `-O2` and under fatal ASan/UBSan. The uninstrumented complete probe object reports 630 text bytes at `-O3` and 692 at `-Oz` with GNU `size` on x86-64. This count includes setup, observers and cleanup. The one allocation creates the test read's backing. The control dispatch allocates nothing. Runtime latency and physical device completion remain unmeasured.

## Replay the four handlers

For a general custody check, start with [the resource harness](../README.md). To replay this historical control from `core/` with the [compiler built](../../../README.md#try-it), pass a Lean launcher that resolves the workspace dependencies. The original runner sets `LEAN_PATH` to the root build directory, which causes an `unknown module prefix 'ViveSourceIO'` error during the Reference check. Running Lean through `lake env` restores the dependency search path.

```sh
out=$(mktemp -d)
cat > "$out/lean" <<'EOF'
#!/bin/sh
exec lake env lean "$@"
EOF
chmod +x "$out/lean"
python3 bench/resource/read-continuations/check.py . "$out/replay" --lean "$out/lean" --cc gcc --sanitize
```

The launcher runs from the same `core/` directory. The replay writes its products under `$out/replay` and reports 20 ordinary calls, 20 denied allocations and 40 Reference outcomes. The command uses GCC with its address and undefined-behavior sanitizer runtimes. Omit `--sanitize` for the optimized native run.
