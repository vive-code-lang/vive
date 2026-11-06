# Focused wire protocol /0 — independent fixture contract

Shahzad/FocusedWireOracles, 2026-11-06. Root integrates and qualifies. No imports,
executions, tests or builds by the author. This refines contract
`023262577db4fa22aaa08289550709af91d78545` without changing captured compiler38,
Source syntax, admission, defaults, revisions or edit authority. Future authored
commits remain Conventional Commits. Freeze literal materialization below before
implementing the presenter; approve its actual source separately after commit.

## Exact frames and identities

Let C(x) be compact canonical integer-JSON UTF-8 with no trailing newline:
object keys sorted by Unicode code point; arrays in original order; no whitespace
outside strings; comma/colon separators; exact null/Bool/integer/string/list/object
types. Integers have ordinary shortest decimal spelling. Strings use JSON's short
escapes for quote,backslash,backspace,formfeed,LF,CR,TAB; other controls below U+0020
use lowercase `\u00xx`; other valid Unicode is UTF-8, including `/`. No Unicode
normalization, ASCII-escaping of other text, BOM, duplicate keys, surrogates,
fractional/nonfinite numbers or Python-only values. This is the current bounded
JSON profile, not a semantic checker. Object equality is type-sensitive.

Define J(x)=C(x)+one byte 0A. **All frame counts and SHA256 digests below include
that final LF.** A string's escaped `\n` is not an extra physical frame LF.
Raw original worker wire W has exactly one terminal physical LF, no other
physical LF, valid strict UTF-8/JSON and <=16384 bytes. It need not be canonical:
valid key order/horizontal spacing must survive explicit expanded delivery.

Receipt body B has exactly these five keys:

```json
{"schema":"custody-receipt/0","request":{},"reply":{},"presenter":{"schema":"custody-focused/0","source_identity":"EXPLICIT_SOURCE_IDENTITY"},"original_wire":{"algorithm":"sha256","digest":"LOWERCASE64HEX","bytes":1}}
```

Here request is the complete original validated request; reply is the complete
strictly parsed W, preserving all fields/values/types/list order; the empty objects
above illustrate slots only. Require type-sensitive equality between supplied
reply and parsed W. No field filtering of runtime,dependencies,unknown metadata,
trust or nested facts boundary. The presenter identity names the presentation
source separately from the installed compiler. Pure serialization does not
approve either identity or establish that this was a checked request/worker.

`original_wire.digest=sha256(W)` and `original_wire.bytes=len(W)` are exact.
The physical receipt bytes are R=J(B), with `len(R)<=32768`.
Its reference is exactly `{algorithm:"sha256",digest:sha256(R),bytes:len(R)}`.
The reference is outside B, avoiding self-hashing. Digests are 64 lowercase hex
characters; counts are exact positive JSON integers, never Bool. The original
wire is a separate immutable companion addressed by its own digest, not repeated
inside B. Keep it inspectable for original transport/expanded accounting.

Reordering in-memory request/reply/body keys, while keeping W and its reference
unchanged, produces the same R and receipt identity. Changing W's physical key
order/spacing changes its digest and thus the receipt identity, even if parsed
reply is equal. These are different experiments. Reordering array elements or
changing true to1 changes the semantic value and canonical bytes.

## Focused and expanded delivery

The focused frame F=J(the following record) has exactly six keys and <=16384bytes:

```json
{"schema":"custody-focused/0","status":"observation-only","core_admission":"not-run","public_basis":false,"facts":{},"receipt":{"algorithm":"sha256","digest":"LOWERCASE64HEX","bytes":1}}
```

Facts is the **entire** existing `custody-facts-local/0` record, including f,b and
every v field: status,site,live,function_return_requires,loop,trap_duty,
name_resolution,return_contract,domains,core_admission and verbatim boundary.
Use the existing codec's explicit `custody-facts-expanded/0` fallback for valid
unrepresentable/unknown facts; retain its entire v. No new fact selection/default
is introduced. Decode must equal the full original facts exactly, with independent
manual expectations as well as a round-trip. Malformed references refuse; they
are not a reason to guess expanded data. Preserve existing codec work ceilings.

Explicit expanded delivery is **W byte-for-byte**, with no new envelope, receipt
reference or canonical re-encoding. It remains the original unwrapped baseline.
It can succeed without a receipt-store dependency when explicitly requested.
A failed focused request must not silently become a successful expanded request.
Explicit facts failures retain the actual worker/Source/provider failure category;
source-format/auto fallback cannot disguise them as valid empty facts.

Both modes retain the original complete-worker 16 KiB prerequisite. A preexisting
outer reply-budget refusal has no complete successful observation to extract.
Smaller focused F cannot rescue it. The pure presenter consumes a complete
already admitted observation; actual sealed-worker admission/final freshness
remain a separate receiver gate. A syntactically convincing reply is insufficient.

## Store and lookup rules

For focused success: copy/freeze inputs, verify W/reply agreement, construct all
three frames/references and check all budgets; stage W and R; read back and
verify **both exact physical byte strings** before releasing F. A write/readback
failure or any mismatch releases no focused facts/reference. Partial private
staging objects may be retained for failure evidence; they confer no successful
delivery or edit authority. Trusted test storage faults are not client hooks.

Persisted R must remain byte-for-byte J(parsed R). Lookup accepts only the exact
receipt reference, verifies canonical bytes, byte count and digest, and verifies
the named original-wire companion and its type-sensitive parsed equality to
B.reply. Return **R verbatim**, without another lookup envelope. Physical key-order
rewrites, added spaces, CRLF, missing/additional LF or an identity/key/count
mismatch refuse; lookup does not normalize corrupted storage after the fact.
Even a noncanonical file rekeyed under its own hash fails the canonical-store rule.
Original-wire lookup returns W verbatim after exact digest/count/frame checks.
Do not reparse current source/provider files or perform a fresh query on lookup.

A newly created consistently changed object can have its own new identity; this
does not authorize it or replace a previously named receipt. Missing/corrupt
objects have explicit lookup failures. No shorter manifest, latest-object alias,
reconstructed live substitute or partial facts result is permitted. Repeated
lookup and caller mutation cannot change the immutable baseline. Retain objects
while their views are promised inspectable in this local task; no general service
or distribution policy is selected.

Proposed pure failure labels: `reference-schema`, `wire-frame`, `wire-budget`, `reply-mismatch`,
`format-budget`, `receipt-budget`, `focus-budget`, `store-write`, `store-readback`,
`lookup-missing`, `lookup-mismatch`, `lookup-noncanonical`, `wire-companion-missing`
and `wire-companion-mismatch`. The pure failure frame is exactly
`{schema:"custody-delivery-failure/0",status:"unavailable",phase:PHASE,reason:LABEL,
core_admission:"not-run",public_basis:false}`, canonicalized with LF under 16 KiB.
PHASE is one of precondition,format,store,lookup; it identifies the failed step.
There are no facts,receipt or expanded-success fields. These names describe protocol
controls, not new actual Core/Source diagnostics. Preserve original real failures
instead of mapping all of them to one presentation error.

## Literal packet and independent cases

`examples.json` is a fixture transport, **not a sendable wire message**. It reuses
the independently frozen four manual pairs at `7c3232850`, blob `34210de5`. The common
outer reply/request/presenter/dependency metadata is explicitly protocol-only;
it is neither an actual checked bridge result nor native/runtime evidence.
An actual receiver must reject those fixture provenance claims as production
input. The original four facts literals retain all identity/domain/duty values.

Before implementation, Root must freeze one ordinary data materialization from
the committed packet and addressed old pairs: install each old expected_full into
the complete reply shell; use the literal compact record as expected focus facts;
serialize W=J(reply); compute its digest/count; construct B and R; compute receipt
digest/count and F; retain these exact three frames. Compare copied compact facts
with the addressed old pair, never compiler output. Unfilled null identity/count
slots remain explicit unmet gates; they are not wildcards or accepted messages.
Use no future presenter code to derive these expected records. The fixed synthetic
presenter identity permits protocol tests; real presenter-source approval happens
only after its actual authored source is committed and independently reviewed.

| Case | Independent required result |
| --- | --- |
| W01–W04 | A04,A09,A11,A01 produce their complete manual facts and exact sealed F/R/W literals; expanded returns W unchanged. Owner/shadow,empty loop,retained caller duty and owner-free error return stay distinct. |
| W05 | In-memory key-order permutations with fixed W yield identical R/identity; physical R rewrite refuses. A physically different but equal-valued W has a different identified companion/receipt and expanded preserves that W. |
| W06 | true→1,array reorder,unknown metadata omission or reply/W mismatch cannot pass as the original receipt. Complete unknown fields survive serialization and explicit expanded facts fallback. |
| W07 | Bool/dangling Binding references and altered A04/A09/A11 meanings distinguish malformed-reference refusal from valid-shaped semantic corruption detected by the manual oracle. |
| W08 | Missing/corrupt R,wrong reference,count/key substitution,noncanonical rekey and missing/changed W companion refuse exact lookup; no live fallback. |
| W09 | Failed first/second stage write or either readback mismatch suppresses focused publication. Explicit expanded request remains its independent W-only path; no automatic conversion after focused failure. |
| W10 | Repeated lookup/caller input or decoded-output mutation leaves stored bytes and original identities unchanged. |
| W11 | Complete focused frame at 16,384 bytes accepted;16385 refused. Complete receipt frame at32768 accepted;32769 refused. Component boundary controls are protocol-only, not claims that the fixed worker admits those synthetic facts. |
| W12 | Repeat W11 using UTF-8 é and JSON-escaped quote/LF padding; count actual UTF-8 plus terminal LF, not Unicode characters. Missing/extra LF fails physical lookup even below the cap. |
| W13 | Raw worker frame at 16,384 bytes is within the input framing budget;16385 is refused before a focused object/receipt exists. Actual unchanged-worker long-path refusal remains a separate real receiver check. |
| W14 | Unfilled digest/count slots,null,negative/Bool count,wrong digest syntax/algorithm or extra reference keys refuse; fixture markers grant no runtime provenance. |
| W15 | Actual presenter source identity/approval,approved38,artifact/record and final checked freshness remain separate prerequisites in the real receiver; pure formatter/lookup success is insufficient. |

For W11–W13 the packet freezes padding construction and target lengths. Root
independently computes the literal ASCII padding counts from committed templates
before implementation and retains the resulting exact frames. No measuring a
formatter-under-test to select a passing size. With an ASCII-padded frame at cap,
replace two x characters by é for the same bytes; replace only one x by é for
cap+1. An escaped quote or LF also occupies two JSON bytes. Preserve known codec
scalar/value/depth ceilings; report cases that hit an earlier prerequisite
separately rather than counting them as output-cap passes. No timeout is a
successful byte-budget check.

These tests qualify only pure delivery/canonicalization/storage behavior. The
later real sealed-worker receiver must supply trusted actual observations,
preserve their complete statuses/dependencies and exercise only named qualified
freshness causes. Public context/edit/default authority and agent-task cost gates
remain open. Count teaching/schema,receipt retrieval/verification and all failed
captures/repairs; neither this packet nor component size counts establish 2×.
