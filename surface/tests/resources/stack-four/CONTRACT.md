# Prospective ordinary owner stack cap4 packet (#408)

Owner: Shahzad/Codex-OwnerStackCases. Integration owner: Root.
Producing base: `e59a00ee80642c35fab644fcc9866fd07e8f8f92`.
This scratch packet proposes an ordinary acquisition admission change from two
live owners to four. No production source, index, HEAD or historical fixture was
changed by this role. No runtime was executed and no acceptance result is claimed.

`program.vive` is a **four-source minimum scan**, a single lookahead step over
four independently owned one-byte file cursors. It acquires A/B/C/D, reads each
once on the ordinary successful path, picks the smallest scalar byte and closes
D/C/B/A. It neither advances only the winning cursor nor implements a complete
merge, EOF handling or persistent iteration. `run3` independently exercises three
live owners. The scalar `lesser` helper takes no owner.

The Source uses existing explicit `using keep`, existing scalar propagation and
explicit consuming finalizers. It introduces no syntax or policy default. All
errors use the same declared Code0..63, including valid Err0. The public
`Result[Byte,Code]` returns the first ordinary error: acquisition/read refusal,
or the first explicit close refusal after successful work. Later cleanup errors
do not replace it. Every invoked operation/finalizer result remains observable
in the independent native event log, including discarded ordinary close errors.
There is no attempt to fit five errors into the old three-payload Report.

## Provider boundary

`library.vive` is the proposed checked Core fixture declaration/wrapper shape,
adapted from the existing two-owner library without changing that library. Its
Core/native admission is **unrun**. `PROVIDER.json` states data and identity rules.
The new private fixture foreign names are `vstack408_a`, `_b`, `_c`, `_d`,
`_read` and `_finish`; they are neither public language ABI changes nor a new
production runtime. There is one owned argument per edit/take call, and each
acquisition returns one owner only on success. All owners share the nominal
Lease type while their identities remain independent.

The eventual pure Core provider must be generated from `case.provider` only,
never compiler output or expected results. It packs handle IDs1/2/3/4 on the four
successful acquisitions; on read it branches by actual unpacked identity to the
corresponding byte or explicit error; it repacks that same owner on both ordinary
read exits; finish unpacks and consumes its input on both ordinary exits. This
provider proves neither physical file effects nor ordered external events.

The separate native observer must own four independent temporary files. A
successful acquisition opens/seeds/rewinds its designated file and publishes its
fixed identity. An ordinary refused acquisition creates no file. A successful
read obtains the actual byte with fgetc; an ordinary injected refusal reports its
error without reading and retains that handle. Each close physically calls
fclose, clears exactly that file and increments its finalization count **before**
publishing its configured ordinary result. Real file failures abort qualification
rather than becoming injected language results. Invalid/double/closed identity
also aborts. Cleanup of leaks after recording them cannot count as success.

The native record contains status, words, exact ordered events, four finalization
counts and four remaining-live flags. Event strings include open identity and
all returned read/close payloads. Do not reduce this evidence to the public cause
or close counts. For example, A/B read reordering can leave a minimum unchanged
while violating the frozen ordered event history. Record actual native events;
a replay of manual expectations is not an observer.

## Manual histories and traps

`CASES.json` freezes29 new manual histories with complete literal expected words,
events and custody observations; `author_cases.py` merely serializes independently
authored constants. It imports or executes no compiler/provider. The three
successful minima are manually9 from17/9/25,4 from17/9/25/4, and0 from17/9/25/0.
Other payloads are literal selected errors rather than computed target outputs.

The packet covers acquisition refusal at depths3 and4 (zero and nonzero), read
refusal at every identity (including Err0), and each of D/C/B/A supplying the
first close error (zero and nonzero). Several histories inject later close
failures so the exact keep cause is observable. Acquisition refusal closes only
the successfully acquired prefix, in reverse order. Read failure stops further
reads and settles every live owner in reverse order.

Modeled trap histories publish no result. Both exported scalar output words must
retain their literal sentinels987654321/987654322. A guard may trap with four
owners live, after D is explicitly consumed or after D/C are explicitly consumed.
The remaining owner set, not the original stack, determines trap cleanup.
An explicit close consumes on both ordinary exits **before** its payload guard;
malformed close errors and success payloads cannot cause a second close.

Malformed acquisition/read/explicit-close payloads trap rather than return an
out-of-domain Result. Ordinary keep cleanup must also guard a malformed close
payload even if an earlier Err0 would have won the scalar policy. In contrast,
once already trapped, generated trap cleanup keeps attempting all remaining
owners and does not re-guard or publish its own returned payloads. The distinct
histories `ordinary-keep-cleanup-malformed-error` and
`trap-cleanup-malformed-results-not-reguarded` preserve that boundary.

These are modeled Surface guards only. Core/native/provider faults and async
cancellation remain outside the guarantee. Event/result observations are finite
fixture evidence, not a native theorem, generic resource solution or whole-agent
cost result. Both call strategies and real checked Core/reference/native paths
remain integration-owner work after review/freeze.

## Admission neighbors and historical adoption

`NEIGHBORS.json` names eight concrete Source refusals: fifth live owner, outer-first
close, opaque copy, double close, two-owner helper, two-owner Core call, acquiring
helper while the caller has a live owner, and two owners in the actual counted
profile. The fifth actor explicitly settles all five on its successful path so
cap4 is its intended changed cause. No native run of that actor is permitted.
The count actor uses an ordinary unmarked match plus an actual `for`, avoiding a
failure-scope/loop refusal that could hide the unchanged count cap1.
Two Source-only controls retain a one-owner ordinary helper and a one-owner
counted function. They introduce no new numerical runtime expectations.

`ADOPTION.json` copies the exact historical third-owner refusal actor and records
its deliberate future Source acceptance under ordinary cap4. It does not edit
old `nested/rejections.json`. The original42 two-owner histories,12 original
refusals, two-handle model and two-file observer stay unchanged. The new harness
must report that one explicit adoption separately and retain the other11
refusals. Do not execute the historical third-owner actor with the old two-file
observer: it calls open_inner twice and was a Source refusal actor only.

## Work performed

The authoring scripts exited0 and emitted the29-case JSON and concrete neighbors.
The first parser-only attempt exited2 because the base scalar Parser deliberately
does not parse markers; its original report is retained as
`PARSE-FIRST-WRONG-PARSER.json`. The corrected parser-only command uses the existing
failure-scope parser already selected for marked Source and exited0. The saved
`PARSE-REPORT.json` records11 parsed Source files. This is grammar evidence only;
it provides no typing/custody, Core declaration, emitter or runtime acceptance.
No checker was weakened and no Core/Rust/native build or Rust output was made.
