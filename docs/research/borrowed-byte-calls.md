# Borrowed bytes and structured library outcomes

**Internal word-only and synchronous byte slices qualified; normal byte admission closed.** Core's real
AV1 packet reader supplies the bounded caller. Its actual Source header now
executes through the host packet loop. Source typing, borrow lifetime, ordinary
outcomes and host publication retain distinct qualification below.

The [matched header cost study](../../surface/tests/libraries/borrowed-bytes/av1/costs/README.md)
adds an equally guarded hand-Core control, independent domain holdouts and
uninstrumented artifacts. All six Surface forms match Core's O2 complete sizes,
but warm compilation costs more (224–261 versus 147 ms), and charging common
parser/setup erodes the small-client token saving. Path normalization alone
raises the client ratio above 0.50. Raw runtime ranges overlap. Next improve
startup/repeated setup without weakening source/host checks; no whole-agent or
deployment improvement follows from this header study.

The subsequent [bounded export-group study](../../surface/tests/libraries/borrowed-bytes/av1/batch/README.md)
retains 30 exact original clients and 78,858 newly executed native header cases.
Across 36 alternating five-export groups / 864 full commands, setup reuse lowers
summed command time 24.6–28.1% with the same provider query frequency, generated C
and paired artifact sizes. This is an internal fixed-source experiment. Public
modules, provider/body invalidation and publication/crash tests remain admission
gates; no persistent cache or whole-agent gain is implied.

## Inspected boundary

Core publication `73cc91b3`, retained by `ce08afb7` and current `a255992e`, adds
`av1_sized_obu_header` in [header.vive](https://github.com/vive-code-lang/vive/blob/a255992e601870673b86143a55babe5a0ea7e043/ports/ffmpeg/av1_obu/header.vive).
The [probe](https://github.com/vive-code-lang/vive/blob/a255992e601870673b86143a55babe5a0ea7e043/ports/ffmpeg/av1_obu/probe.vive) calls it on a read-only remaining
window. FFmpeg's [packet adapter](https://github.com/vive-code-lang/vive/blob/a255992e601870673b86143a55babe5a0ea7e043/ports/ffmpeg/av1_obu/ffmpeg.patch) also calls
the checked header and leaves I/O and packet allocation with FFmpeg.

The actual Core declaration query reports:

| Formal | Type | Entry | Success | Refusal |
| --- | --- | --- | --- | --- |
| input | bytes | present | present | present |
| span | word | absent | present | absent |
| payload | word | absent | present | absent |
| kind | word | absent | present | absent |

The old `av1_obu_header` has six output words and checks payload containment.
It is a different contract. The sized endpoint accepts a header-only buffer:
`span` includes the declared payload and can exceed available bytes. `payload`
is declared byte length; `kind` is the four-bit kind. Unsized/forbidden headers
refuse through mask `0x82`. The eight-group length rule and `INT_MAX` limit must
remain those of the checked endpoint, including unusual accepted bit patterns.
Header validity, currently available extent and caller progress are separate facts.

Core reported 4,381 portable header decisions, including 2,807 refusals, across
its C/value interfaces and architectures. The exact tape and runner, 18 packet
inputs and both original 72-row tables were received from Core; those observations
have now been inspected. At local receiver `136e1001` with tools `4fd3233b`, the
original tape, 24 extra literals and 12 window cases pass **4,417 Reference /
13,287 native Core observations**, including 72 read-only guarded-page windows.
The [retained baseline](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/core-baseline.json) is separate
from the later Source and packet comparisons below. No Surface byte parity,
cross-architecture execution or performance result follows from this source review.

## Gap and bounded sequence

Surface already has closed named outcomes with zero to three scalar payloads.
Its normal library binder accepts ordinary words and one Result payload
per exit. The opt-in word-only structured binder now passes 160 Reference and
480 native observations at `ac184c72`, with tools `8341a339`; see the
[qualification](../../surface/tests/libraries/multi-output/PLAN.md).
Normal borrowed bytes and multi-payload library results remain excluded. An
opt-in [byte-source prototype](../../surface/tests/libraries/borrowed-bytes/PLAN.md)
now preserves one synchronous read-only root and ordered call-local windows;
its five clients across six storage/call forms pass actual Surface execution at
`e8b21783` with tools `4fd3233b`: **26,934 Reference / 81,018 native observations**,
including 432 guarded read-only window calls. The [receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/surface-qualification.json)
remain separate from later admission/cost gates. The six byte mutants are now
detected in 72 Reference / 432 guarded native correct/mutant observations; host
publication adds 126 native controls. The actual host packet receiver at
`ffcf5a7a` passes 432 histories, 288 complete local stock/Core/Source record
comparisons and 7,600 verified Source header calls. See the
[packet qualification and source limits](../../surface/tests/libraries/borrowed-bytes/av1/packet/README.md).
Its private operation units use a distinct word-view/dependent-duty contract. Do
not manufacture a pending duty or erase a view to a word to reuse that route.

1. Freeze a word-only internal experiment for structured ordinary outcomes.
   Check exact output arity/order, selected-field guards, canonical inactive
   padding, repeated calls and restoration of call-local words. Snapshot all
   selected temporary outputs before dropping any one of them.
2. Add one read-only byte input and call-local windows only after agreeing its
   source spelling and lifetime. Reject writes, view escape, capture, owner
   erasure, malformed ranges and unsupported borrowed/generic shapes. Core
   remains admission authority; query facts do not grant foreign execution.
3. Run the real packet loop against the original independent portable cases.
   Preserve header-only success, unavailable declared payload, invalid headers,
   progress, partial prefix behavior, and output nonpublication on refusal.
4. Review both specifications and VC-003/004/005/012/015/018/019 before any normal
   admission. Compare matched full authoring/tool/runtime costs, including losses.

An internal word-only candidate may use a closed named sum with `Ok` and `Err`
alternatives, each with zero to three scalar payloads. Explicit constructor names
would map Core's boolean exits; source declaration order would still determine
its canonical tag. This is a candidate to test, not a new frozen source rule.

Core's [host wrapper](../../core/Vive/Core/Native/HostABI.lean) already describes
read-only C pointer/length parameters and result/view range checks. Preserve its
staging and alias admission rather than inventing a second unsafe ABI. Passing
an address/length does not prove arbitrary memory readable; host obligations and
native faults remain distinct from ordinary checked source failures.

The [Surface plan](../../surface/PLAN.md), [checkpoint](../../surface/STATE.md) and
[word-call control](../../surface/tests/libraries/README.md) retain the prior
profiles. The frozen loop terminal-sharing work remains queued separately.
