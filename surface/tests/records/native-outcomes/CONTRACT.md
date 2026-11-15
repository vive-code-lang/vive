# Prospective native record-bearing outcome producers (#425)

Shahzad/CompoundOutcomeCases; Root reviews/freezes and implements. These four
scratch files were authored before production or target execution. All eight
raw word arrays are new manual oracles for this exact public Source fixture.
No compiler, emitter, reference interpreter or model computed them. No harness,
Core control, build, timing or qualification result is supplied.

## Selected boundary

Only public scalar/Bool-input producers are proposed: `produce_result` returns
`Result[Payload,Code]`, `produce_reverse` returns `Result[Code,Payload]`, and
`produce_named` returns `Report`. Every boundary domain, `Payload` and `Report`
is explicitly public. Helpers remain private. `input_boundary` is deliberately
Source-only: record-bearing outcome inputs are not promoted by this packet.

`Payload` declaration order is `value:Negative`, `raw:U`, `ready:Bool`, with
relative leaf offsets0/1/2. Negative is[-9,-2], excluding0; U spans the full u64
carrier. No application C record shape, byte offsets or padding is specified.

The tag occupies word0. Active payloads flatten in logical payload order, then
recursive record declaration order. Remaining words are physical zero padding,
not values of inactive nominal types. Maximum active payload width determines
one fixed width per outcome:

| Boundary | Tags | Total words | Active/padding |
| --- | --- | ---: | --- |
| Result[Payload,Code] | Ok0, Err1 | 4 | Ok has3 leaves; Err hasCode plus2 zeros |
| Result[Code,Payload] | Ok0, Err1 | 4 | Ok hasCode plus2 zeros; Err has3 leaves |
| Report | Empty0, Have1, Mixed2 | 6 | Empty has5 zeros; Have has3 leaves plus2 zeros; Mixed hasCode +3 record leaves +Bool |

Mixed has three logical payloads and five active leaves, within the current
bounded logical-payload form. Code3 differs from tag2. Its record Boolfalse
and trailing Booltrue differ. Neither fields nor alternatives are alphabetized.
Close public record-word metadata through every outcome arm, including the
record-bearing **error** arm. Old scalar-only outcome and plain-record API
bytes remain their own compatibility controls; do not add new metadata to them
merely because these selected APIs gain layouts/lose `surface_only`.

## Manual words and publication

Use 2^64=18446744073709551616. Thus -7, -5, -3 and -1 encode respectively as
18446744073709551609, 18446744073709551611, 18446744073709551613 and
18446744073709551615. Positive UMAX has the same last bit pattern as signed-1,
but its U domain retains unsigned meaning. Physical Booltrue/false is1/0.

The eight cases cover successful record construction/snapshots, ordinary Err0,
an active Negative(-1) guard trap, reversed Result scalar success/record error,
and named Empty/short Have/mixed scalar+record output. Empty and Err/Ok scalar
padding must not be rejected because inactive Negative excludes0. All-zero
successful Ok0 and Empty require outer native true; Source Err is likewise not
outer native false. Semantic JSON descriptions do not grant compound CLI JSON.

On the active range trap, Reference publishes no words. Pointer outputs retain
each distinct prefilled sentinel; value-root payload words are all zero on false.
Widths4/6 and their full sentinel/zero arrays are literal in CASES. The numeric
trap uses valid scalar S input-1 and valid Bool inputs, isolating the narrowing
record-leaf obligation without claiming first-guard ordering. This producer
packet does not isolate an invalid output Bool2; malformed compound-input tags,
active Bool/range and padding controls require a later input freeze.

## Static controls and fault

Three unexecuted forecasts are separate actors: native record-outcome input
S_ENTRY, equal-leaf Other-versus-Payload S_TYPE, and private producer selection
S_ENTRY. Root must review diagnostics before freezing/execution; preserve any
actual earlier refusal without changing the prospective packet retrospectively.
Only the nominal actor changes Source, using explicit public Other to avoid a
visibility-confounded type mismatch. Every recipe selector must occur once.

The prospective admitted fault selects `built.raw` instead of `saved.raw` after
record replacement. Both are valid U values; only that field routes incorrectly.
Reuse the first unchanged oracle. Manually predicted wrong words are
[0,18446744073709551609,0,1], versus original
[0,18446744073709551609,18446744073709551615,1]. Actual admission/API/Reference/native
statuses remain future evidence; this plan supplies no observed fault result.
