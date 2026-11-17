# Independent logical-signature acceptance packet

This packet freezes observable contracts for two logical signatures first frozen before this packet
ran their Source elaborator. It does not adopt the token-syntax grammar, change a
production compiler/specification or select production defaults. Current lane results are recorded below. The proposal
inputs come from [the syntax design](../../design/token-syntax/README.md) and
[its complete sketches](../../design/token-syntax/sketches.md). Their spellings
are review inputs; there is no test that requires them to remain unsupported.

`CASES.json` contains 16 backward-cursor and 63 uvarint histories, specified
as literal inputs and exact outputs before implementation. The expected values
come from manual contract reasoning, never generated Core or observed output.
The plain Core controls are unchanged imports from the two immutable pins in
`controls/ORIGINS.json`. Imported controls and generated outputs are not newly
authored implementations. Original Vive work retains the root
[LICENSE](../../../LICENSE) and [NOTICE](../../../NOTICE); no upstream material
is relicensed. Preserve these notices in any distributable evidence bundle.

## Backward cursor: exit and payload both matter

The four input words are consumed on both ordinary exits. Zero `populated`
requests a fill: nonzero `indexed` gives OK/action0, zero gives OK/action1,
independently of state/count. Any nonzero populated word, including2 and u64MAX,
selects the populated branch. State0 with nonzero count gives OK/action2; state0
with zero count or state1 gives OK/action3. Any other state with a populated
cursor gives **ERR/action4**. There is no legal OK/action4.

Cases include nonboolean populated/indexed values, ignored invalid states in
the fill branch, zero/high-bit/u64MAX counts and invalid high-bit/u64MAX states.
A same-payload OK4 implementation must fail the status observation even though
the action observation is still4. Native export's outer success bit is not this
internal status: the observation adapters catch both ordinary exits.

## Uvarint: refusal publishes the exact partial results

The input is an immutable borrowed byte view. Empty input gives ERR/width0/
value0. A first byte00..EF gives OK/width1/value(first). For F0..F7, publish
width2 and value(first-F0) before attempting the single payload read. Only a
successful payload read publishes the accumulated result and adds bias240:
F000 gives240; F0FF gives495; F7FF gives2287. A lone F3 gives ERR/width2/value3,
without prematurely adding240 or shifting the prefix.

F8..FF request one..eight payload bytes, for total width2..9. They have no bias.
Leading-zero/noncanonical forms are accepted at every long width: F800 is
OK/2/0, while F8FF is OK/2/255, distinct from the biased compact family.
EF is OK/1/239. Successful width9 results include the signed boundary, u64MAX-1
and **18446744073709551615**. No result may be narrowed, signed, converted through
floating point or clipped into a packed score.

For a missing payload byte, retain the expected width and only the prefix
already accumulated before that failed read. FA1234 gives ERR/4/4660, not0
and not1192960. FF01020304050607 gives ERR/9/283686952306183. The corpus includes
every empty long marker, all seven partial positions for width9, compact-prefix
truncations and additional intermediate long truncations. Staging all outputs
until success, prechecking the whole length, adding bias before the read, or
publishing the next left shift on a failed read changes the contract.

An assignment may compute a shifted temporary before an input read, but a
refused right-hand side must leave the previous destination intact. Error
payloads are not public-host successful results unless an authored caller
captures them. The existing storage-uvarint Missing/Found fixtures deliberately
hide those physical partial outputs and cannot substitute for these tests.

## Caller and observation plan

The five small hand-authored Core callers in `callers/` capture the real
callee's ordinary continuation. Each caller root returns OK with exactly one
word: status is1 for callee OK and0 for callee ERR; the other roots return the
callee's full action/width/value from either continuation. Compare **both**
cursor accessors and **all three** uvarint accessors. A status-only oracle,
value-only oracle or packed status/width/value score is insufficient.

These are pure decoders. Repeating one input through two/three accessor roots
creates two/three observations of one history, not two/three independent
histories. Their native roots avoid inventing a multiple-word host ABI.
`CALLERS.json` freezes the export names, materialization, observer paths,
request formats and canary plan. The cursor observer is HostReference. The
uvarint observer is the existing exact-octet stdlib/bytes Reference reader;
HostReference's text/UTF-8 input transport is not a substitute for arbitrary
F8..FF octets. Their exact source blobs and revision are pinned in ORIGINS.

Reference gates must check the actual concatenated Core, invoke the maintained
observer and compare ordinary host OK plus its one exact output word. Native
gates must render those actual checked callers, inspect the actual generated C
prototype, compile/link and compare unsigned64 values with ctypes.c_uint64 or
equivalent. The three uvarint reads receive the same read-only backing extent.
Check the full input and prefix/suffix canaries after **every** call, including
ordinary refusal in the inner decoder. Output storage guards must also survive.

First qualify the imported plain Core plus authored callers with prebuilt Core
tools, without new Frame syntax. Only after a separately recorded candidate
elaborator/build exists may a second lane replace the callee with its emitted
candidate Core. Retain that exact Source/compiler revision and generated Core.
A generated candidate file is derived output, never an authored Core baseline.
Both the imported-control and separately pinned logical Source lanes now
qualify below. Do not count unavailable stages as passes.

`FAULTS.json` independently freezes same-payload OK4, nonboolean input,
premature-bias/shift, staged-output, leading-zero rejection and clipping faults.
The separate fault gate below checks admission and the unchanged complete
oracle. A malformed mutant is a compiler refusal, not observed oracle detection.

No native grant, foreign/OS adapter, new ownership rule, memory layout, ABI,
performance, token gain, complete agent cost or database-parity claim follows.

## Positive Core baseline checkpoint

The imported controls and authored callers now pass at `a40606c38`: eight
commands exit 0, yielding 221 Reference and 442 native observations over the
79 histories. Both O0 and O2 pass. All 378 native byte observations retain the
readonly backing/canaries; all 442 output guards remain unchanged. Cursor words
cross by value and make no input-region preservation claim. Five actual C
prototypes were checked before ctypes setup. Two owned shared libraries were
retired, recovering 32 KiB of allocated storage.

[Current qualification](QUALIFIED.json) separates this positive baseline from
the later Source elaboration and separate eight admitted fault witnesses. The
original import/case statuses record the pre-run freeze. Prebuilt tools declare
source `7d47d780e`; there is no fresh SDK/build or native-refinement claim.
Existing Core words are a control, not a chosen default numeric type for Vive.

## Admitted fault sensitivity

Receiver `250749a1a` now passes 50 commands. All eight mutants admit, then produce
21 Reference and 42 native O0/O2 observations over eight witness uses of seven
existing histories. Twenty-four complete tuple comparisons reach the exact wrong
outputs frozen in `FAULTS.json` and detect their differences from `CASES.json`.
The same-payload OK4 fault preserves action4; only the status accessor catches it.
Malformed-program refusal is not credited as detection. Sixteen owned shared
libraries were retired, recovering 256 KiB. These are separate fault observations,
not additional positive histories or a proposed-frontend qualification.

[Issue #433](https://github.com/vive-code-lang/vive/issues/433) remains open until
the actual logical-signature elaborator emits callees that pass the same callers
and unchanged full oracles. Keep the imported controls, fault witnesses, Source
candidate runs and their compiler/build pins distinct.

[Retained baseline/fault receipts and restoration](../../../docs/research/results/logical-exit-baseline-linux-20261116.json)
keep both producing revisions, source/tool boundaries and preparation failures.

## Actual logical Source replay

The locally built compiler at `2aa35762d` now elaborates the two Git-bound
Source inputs with the same authored callers. All eight commands exit 0; all
221 Reference and 442 native O0/O2 observations match the 79 literal histories.
A separate Core-control replay using the same compiler also passes. These two
lanes repeat the same histories and must not be added as independent cases.
Their five generated C files differ: no byte identity, binary-size or runtime
win is inferred from matching outputs.

The replay adapter's default Core program remains byte-identical. A causality
control using the old pinned compiler rejects the actual `fn` declaration
before Reference/native execution; no fallback substitutes the imported Core.
The first validation expected the diagnostic to quote `fn`; the old parser
instead reports its accepted declaration kinds. The corrected predicate is
checked against that pinned parser source. Both validation attempts are retained.

[Verified Source/control replay receipts and restoration](../../../docs/research/results/logical-source-replay-linux-20261116.json)
retain the exact producing/build pins, matched repetitions and first failures.
