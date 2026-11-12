# Proposed #74 slice: direct incoming host scalar fields

Status: Root-selected one-hop candidate after Source/Core coordination broadcast.
No new implementation or target execution. Core owners have not supplied a new
acknowledgement; no Core implementation or ABI edit is proposed.
This extends S-LIBRARY-005's existing incoming host roots; it does not replace
checked provider authority with a Source-declared schema.

## Small useful surface

For an explicitly declared `view row:host Row`, recommend `Count(row.value)`
when checked Row.value is Core `word`, and `row.ready` when it is Core `bool`.
The word leaf must be the immediate operand of an explicit named Source numeric
domain conversion. No raw-word local, arithmetic on an unconverted field, range
inference from Core word metadata or automatic choice of Count is admitted.
After conversion, the ordinary local is a scalar snapshot with existing rules.
A Bool leaf already has exact Bool semantics; a word field is never reclassified
as Bool because it currently contains zero or one.

Keep one or two explicit incoming roots, exact retained read-only host parameters,
private helper forwarding and the existing all-graph exclusions. Root identity
comes from the checked incoming binding, not a Source record with matching fields.
Readonly Surface records keep their own nominal projection rules. Host functions,
module-qualified calls and host field chains must resolve by their checked kinds.
No new public syntax marker is necessary beyond the existing dot expression.

Only direct word/Bool leaves of an existing authorized whole incoming host root
are in this gate. Nested host-record chains remain deferred. Existing root-count,
signature/helper and graph exclusions remain unchanged. No indexing, strings,
slices, mutation, resource mixture, host construction/outcomes, derived-view
forwarding or returned loans. Bare word reads are unsupported even under an
explicit typed binding; the immediate named domain conversion is mandatory.

## Meaning and authority

Every field step must exist in the exact complete public checked `hostView:true`
schema, including transitive host records. Preserve canonical provider names,
field order, leaf kinds and host closure in API fingerprints and structured
context. A native/schema/source edit requires fresh checked tool results under
the existing projection/snapshot protocol. Retained or synthetic metadata is
only a separately labelled Source-test fixture, never current tool authority.
Missing/false/malformed host markers, missing transitive definitions, unavailable
fields and ordinary nominal lookalikes cannot grant reads. `constructible` does
not grant construction or access. Do not recover hidden fields by parsing source.

Lower to existing checked Core `field` operations and typed Bool-to-word
transport. Resolve the actual binding and checked schema, not a matching name or
Source record shape. Keep the raw host word kind distinct from the conversion's
Source domain until both runtime bounds pass. Bool temporaries start vacant,
are cleared after extraction and do not become Source host locals.

Preserve logical expression/guard/publication order and existing Host callback
semantics. Unmapped fields call safe Rust Host methods at original checked reads;
getter purity is not checked. A bounded unprojected Cell log returning stable
field values is a lawful finite native callback observer. Direct-member mappings
may permit ordinary memory-load optimization. Never equate callbacks or Core
read-site evidence with physical machine-load counts, and do not fabricate
invalid host memory, ordinary getter Err edges or purity guarantees. A skipped
conversion does not trap; an evaluated out-of-domain word traps before caller
output publication. Each selected conversion evaluates its field operand once.

Call-scoped root and nested backing must stay live. Rust borrows/generated accessors
and original-object member mappings retain their existing obligations. Schema
facts prove neither getter purity nor stable interior state. Require the same
stable field-only object contract as the existing #74 controls. Accessor/native
rendering, Rust/C compilers, FFI and observers remain trusted boundaries.

## Compact independent gates before any performance claim

1. Freeze three corresponding policies before implementation: proposed direct
   Surface fields, explicit Source accessor wrappers, and handwritten direct Core
   field reads. Accessor bodies must transparently read the same leaf, not hide
   decision logic. Their ordinary result wrappers are adapter ceremony, not
   fabricated host-field failure. Normalize only that declared transport.
2. Source cases: word zero/domain endpoints/one-over/full-u64, exact Bool false/true,
   two same-shaped nominal roots with asymmetric values, repeated read sites,
   selected/skipped conversions, and scalar snapshot surviving another read.
   Use unknown fields, wrong leaf/domain context, missing authority, host aliases,
   derived-child escape and existing resource-mixture fences as refusals. Exact
   diagnostic codes are adopted before implementation, not guessed from output.
3. Both emitters must pass ordinary Core admission. Compare generated/Core types,
   API/context closure and maps at each distinct authored read. A selected domain
   trap publishes no meaningful result at the existing by-value host ABI; the
   original caller-sentinel forecast is inapplicable there, as reviewed in
   ABI-REVIEW.md. Skipped invalid data may return without its conversion. Valid false/zero, domain trap,
   Source refusal and host ABI rejection stay separately reported.
4. Reuse the original-object Rust flow: construct genuine Rust host records, bind
   directly to their members/accessors, call the generated worker and compare
   independent scalar expectations. No repacking, cached mirror or unsafe fake
   Bool. A full-u64 word is valid host data even when Source Count rejects it.
   Keep direct-Core and explicit-accessor results matched on the selected domain.
5. Freeze the lawful stable-return Host callback observer before execution.
   Compare finite native callback traces with matched explicit Core controls;
   Reference HostInput compares logical values and grants no callback trace.
   Physical load counts and a universal callback/native theorem remain open.

Charge complete declarations, accessor/control providers, bindings and generated
deployment in later costs; field punctuation alone proves no twofold agent gain,
smaller binary, no-copy property or speedup. Existing Core ABI, checked call
admission and native publication contracts remain unchanged.

References: surface/spec/SPEC.md S-LIBRARY-005;
core/spec/SPEC.md VC-013; surface/tests/host-ordering/source-plan.json;
surface/tests/host-ordering/algorithm/CONTRACT.md and accessor-wrappers.vive.

Actual callback contract: core/spec/SPEC.md Host methods at original checked
reads; core/bench/defradb-ordering/INTEROP.md getter purity boundary;
core/Vive/HostView/Projection.lean and core/Vive/Core/Native/BorrowedABI.lean.
