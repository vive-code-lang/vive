# Validate the tag, skip empty payload dispatch

An exported outcome containing only nullary variants needs its tag bound checked;
it has no payload or padding to dispatch over. `e21b35a8` applies Mogball's
reviewed two-line shortcut after that bound. A nullary variant inside a mixed
sum still takes the original active-field and padding path. Both emitters keep
all input checks before the body, including unused and forwarded parameters.

The language, ABI, nominal distinctions and paired D37/C36 contracts are
unchanged. This is a lowering optimization, not a new source notation.

The later proof-import reconciliation at `493e9bd0` repeats only the unused
bounds and real-policy artifact comparison. Its [exact retained record](../../../../docs/spec/results/surface-nullary-reconciled.json)
matches the earlier independent observations, including all four sanitizer
batch logs and byte-identical policy machine code. The committed
`reconcile.py` validates and normalizes those earlier run files without rerunning
anything. Full public/physical qualification keeps its original `f6fff5c4` pin.

## Independent checks

The [physical corpus](PROTOCOL.md) is frozen at `8ab8d6d9`; forty-five additional
unused one/three/five-tag and singleton-payload cases are frozen at `449fa142`.
The original emitter passes the new physical and Clang bounds corpora at
`e90a99b9`. The optimized emitter is qualified at `f6fff5c4`, using coherent
Core tools `e0a6a02a` throughout. After the later proof-import cleanup, tools
rebuilt at `493e9bd0` repeat both bounds corpora (90 Reference /270 native per
compiler) and the artifact comparison unchanged. This limited reconciliation
does not relabel the earlier full qualification.

| Optimized corpus | Reference | Native | Additional checks |
| --- | ---: | ---: | --- |
| Maintained public outcomes, per Clang/GCC | 182 | 546 | 11 source refusals, 3 standalone refusals, 6 admitted mutations |
| Unused tag/singleton bounds, per Clang/GCC | 90 | 270 | 4 admitted missing-bound/padding mutations |
| Physical first/last tags, both compilers combined | 136 | 544 | 16 native delayed-guard detections |

The first two corpora include O0, O2 and ASan/UBSan. Physical cases use O2 and
ASan/UBSan. All corresponding sanitizer execution logs are empty. In all eight
physical guard mutations, Reference still reports the expected trap. Native
file observations detect five forbidden operations in each host execution.
Correct result words alone would miss that defect.

[Full retained evidence](../../../../docs/spec/results/surface-nullary-inputs.json)
contains the original and optimized observations. [The writer](retain.py)
normalizes private paths and pools repeated structures reversibly; its
`expand()` function reconstructs the complete retained fields. It omits physical
command timestamps, PIDs and affinity, keeping command receipts, actual exit
codes and stderr sizes. [The validator](evidence.py) checks the independent
literal cases, current and historical pins, controls and sanitizer logs. Earlier
public-outcome failures remain in their original evidence; they are not relabeled
as attempts at this optimization.

## What became smaller

The real five-event Defra stream policy loses four equality tests, nine labels
and eighteen generated Core lines in each emitter:

| Artifact | Before | After |
| --- | ---: | ---: |
| Inline Core | 824 bytes | 639 bytes |
| Shared Core | 828 bytes | 643 bytes |
| Generated C, either emitter | 1,610 bytes | 1,331 bytes |
| GCC O2 `.text` | 71 bytes | 71 bytes, identical |
| Clang O2 `.text` | 56 bytes | 56 bytes, identical |

The [comparison](compare.py) runs archived source from both Git revisions through
the same Core tools and host compilers. This removes compiler input while
preserving the observed machine text; it does not establish a smaller linked
application, faster execution or a source/whole-agent token win. Peer compiler
instruction measurements motivated the patch but were not reproduced locally.

To replay the artifact comparison, start from a clean checkout of
[`f6fff5c4`](https://github.com/vive-code-lang/vive/tree/f6fff5c41dcc80c1c48f0bf4797a186c736d6af3)
with `e90a99b9` in its Git history. The script reads each Surface emitter
and its five-event policy from that revision's Git tree. Build Core in the
same checkout so it accepts the historical emitters' output.

```sh
work=$(mktemp -d)
(cd core && lake build nativeC vive)
python3 surface/tests/public-outcomes/nullary/compare.py \
  --before e90a99b951bbee6adf00c0a49b50889f91ea4ede \
  --core-tools-built-from f6fff5c41dcc80c1c48f0bf4797a186c736d6af3 \
  --artifacts "$work/policy" --report "$work/comparison.json"
```

## Reproduce

Build the coherent Core tools first and choose fresh ignored directories:

```sh
python3 surface/tests/public-outcomes/nullary/bounds.py \
  --lake /path/to/pinned/lake --cc clang \
  --core-tools-built-from FULL_BUILD_COMMIT \
  --artifacts /tmp/nullary-bounds --report /tmp/nullary-bounds.json
ARTIFACTS=/tmp/nullary-effects LAKE=/path/to/pinned/lake \
  CORE_TOOLS_BUILT_FROM=FULL_BUILD_COMMIT \
  python3 surface/tests/public-outcomes/nullary/effects.py
```

Repeat the bounds and maintained public-outcome replay with GCC. The physical
runner executes both compilers; `GCC`, `CLANG` and `CLANG_SANITIZER` can select
their actual paths. It uses the explicit compiled declaration-query option.
The 34 physical cases are development holdouts, not a general foreign-fault,
concurrency or native-refinement proof. No aggregate token gate is complete.
