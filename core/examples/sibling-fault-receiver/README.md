# A callback fault with live sibling views

The receiver holds a shared view of the left half of a buffer while a callback
edits an owned element in the right half. The callback then succeeds, ordinarily
refuses, or faults. [Callback](callback.vive) · [Sibling client](siblings.vive) ·
[Distinct-backing control](distinct.vive) · [True overlap](overlap.vive)

On issuer `f5551dfd306629c3c6decf6c91daa1833be03f9c`, the sibling and distinct
clients both check and execute under GCC 13.3 AddressSanitizer and
UndefinedBehaviorSanitizer. The unchanged host [audit](audit.c) observes every
release and checks that each allocation is released once.

| Callback outcome | Source observer/caller continuation | Native output |
| --- | --- | --- |
| Success | Reads the left payload and records success | `true`, 911 |
| Ordinary refusal | Reads the left payload and records refusal | `false`, output sentinel unchanged |
| Modeled fault | Neither source continuation executes; host release callbacks still run | `false`, output sentinel unchanged |

The sibling fault releases the edited right payload, the other right payload,
both left payloads and finally their backing allocation. All five allocations
are released once. True overlap still rejects through both checker and native
export. The earlier `8cb65a78` baseline rejected both sibling disjointness and
overlap; its distinct-backing control already distinguished refusal from fault.

This is finite receiver evidence, not a general native-safety proof. The model
stops after fault unwinding; it does not resume an ordinary library cleanup
continuation. A library requiring transaction settlement must express that
obligation through the resource rules. The baseline parked-duty control rejects
a reachable fault that would abandon that duty; its ordinary-record control
rejects storing a borrowed slice. These constraints are separate from observable
host release work during unwinding.

The library defines the callback, edits and ordinary outcome behavior. The
compiler must preserve borrow/disjointness facts through calls and specialization,
check ownership on every exit, and implement fault propagation and destruction.
It has no special knowledge of `Cloner` or database transactions. No language
syntax, compiler source, library implementation or host ABI is changed by these
receiver files.

From the repository root, reproduce the sibling native run with the existing
selected issuer; generated files stay outside the checkout:

```sh
receiver_issuer=/tmp/vive-core-sibling-loans-01a16eb3/source/core
receiver_dir="$PWD/core/examples/sibling-fault-receiver"
receiver_out=$(mktemp -d /tmp/vive-sibling-receiver.XXXXXX)
export VIVE_STDLIB="$receiver_issuer/std"
"$receiver_issuer/.lake/build/bin/vive" check "$receiver_dir/siblings.vive"
"$receiver_issuer/.lake/build/bin/nativeC" export "$receiver_dir/siblings.vive" run vive_receiver > "$receiver_out/siblings.c"
gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -I"$receiver_issuer/runtime" "-DGENERATED=\"$receiver_out/siblings.c\"" "$receiver_dir/audit.c" -o "$receiver_out/siblings"
"$receiver_out/siblings"
"$receiver_issuer/.lake/build/bin/vive" check "$receiver_dir/overlap.vive"
```

The last command intentionally exits 1 with a live-read-span diagnostic.
Repeat the export/host compilation with `distinct.vive` for the separate-backing
control. The [full report](RESULT.md), [actual commands](evidence/commands.json)
and [sibling release trace](evidence/siblings.native.stdout) retain the measured
functional outcomes and source/build-attribution limits. The witness sources
were frozen before the new issuer was supplied and were not edited for replay.
