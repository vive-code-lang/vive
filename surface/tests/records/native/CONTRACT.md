# Public plain-record callable proposal

Independent fixture role Shahzad/Codex-RecordEntryCases. Review base573e169d9.
Scratch only; Root owns the one canonical entry layout plan, API/native mapping,
implementation, specs, generated headers, integration and publication.

The proposed slice permits public plain copyable scalar-leaf records at pure
Source callable boundaries. It reuses the existing flattened Core word ABI:
parameter order then depth-first declaration field order, with one word for each
numeric/Bool leaf. No logical record tag or application-record C struct is added.
Imported canonical records are declared/nested within shapes, then imported by
native_records. Equal-shaped peer nominal types remain distinct.

source.vive and shapes.vive define eight bounded entries and CASES.json freezes17
new manual histories. LAYOUT.json independently freezes logical field paths/types,
including repeated Pair children. flip tests saved parameter snapshots; make
narrows a valid scalar input into a record; expand/project/reduce have unequal
input/output widths; unused Bool input leaves remain guarded. late narrows only
the final constructor stamp with five-result nonpublication. Raw preserves one
full-u64 leaf via canonical decimal-string test data. No target-derived oracle
or first-failing-constructor-order proof is claimed.

Token(Done0..0) has one physical word0 and rejects1. Source parser currently
rejects empty scalar records. prepare_records recursively appends every scalar
leaf, including singleton domains; nonempty acyclic admitted products therefore
have at least one leaf. No zero-leaf/empty record grant is selected.

Pointer false leaves every result place untouched. Existing Core value-root
false instead returns zero payload members. CASES records both expectations
separately. CONSUMER.md requires actual generated declarations/member names,
compares semantic mapping against the independent paths, and checks members
without assumptions about C padding or application struct representation.

MISUSE.json separates private exposure, private selection, equal-layout nominal
mismatch, empty records, standalone scalar-only observation and record-bearing
outcomes. It includes two bounded pointer-place misuse plans. Provider/owner/host/
view mixtures and record-bearing outcomes stay outside this slice. Standalone
JSON records/flattened standalone inputs remain unsupported; proposed refusal
code S_UNSUPPORTED matches the existing scalar-only outcome boundary, subject to
Root's preimplementation code freeze.

ADOPTION.json preserves exact old public-record native S_ENTRY rows/Source and
build-lib refusal recipe, recording their deliberate prospective callable-only
acceptance. It does not edit historical packets or receipts. Private record
visibility and record-bearing-outcome S_ENTRY controls remain refused.
REUSED-CONTROLS.json keeps the old scalar-only API bytes/fingerprint and existing
scalar/Bool/bytes/words/outcome library consumers; their old values are reused,
not additional new histories or record/view profile admission.

The JSON contract uses safe integer numbers and canonical unsigned decimal
strings above2^53-1, up to the full u64 maximum. This test encoding follows the
existing exact public integer policy; it does not select standalone record JSON.

No Source/Core/provider checks, emission, C consumer, Reference/native execution
or build was run. No tracked/index/HEAD edit, commit, board post or Rust output
was made. A native compiler/OS wrapper remains trusted; this packet establishes
no native theorem, size/performance or whole-agent efficiency claim.

Suggested eventual Conventional fixture subject:
`test(surface): freeze public native record leaf contracts`.
