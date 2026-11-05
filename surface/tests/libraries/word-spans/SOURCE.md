# Source freeze for the Words trial

This is an **informed Source contract before compiler changes**, following
the [Core-independent behavior](behavior.json), its
[host-publication correction](observation-corrections.json) and Core-only
qualification at `ef98abfe5`, frozen at `a90fe09f6`. This section records the
preimplementation contract, rather than the current implementation status. It
is not blinded evidence or a production syntax freeze. See the
[current qualification](README.md) for later admission and execution receipts.

The selected trial uses `view input:Words` for one incoming synchronous,
read-only **whole-root Core span**. Its carrier contains all unsigned 64-bit
words; there is no narrower element-domain promise or automatic scan. Current
Surface scalar domains remain bounded by `2^32-1`. A high-bit carrier element
does not become a valid scalar result or public scalar index.

`Words` is builtin only when unshadowed. Declared domain/sum/resource identities
and qualified imported names do not become spans. It is not a reserved keyword,
generic container, ownership grant or alias for `Bytes`. Normal word entries
use the candidate API profile `scalar-0-readonly-words` and the existing explicit
access map. Preserve all prior scalar/Bytes API fingerprints and profiles.
Raw/internal byte flags never grant Words.

## Exact first-profile boundary

Every function has at most one incoming Words root and keeps its explicit type
and `view` mode. Helpers may forward that entire root through an acyclic call
graph; this does not copy it into a Source local. No root slicing, storage,
return, rebinding, scalar conversion, resources, polymorphism, standalone
entry or grouped-export admission is added.

The mixture restriction covers the **entire checked Surface module graph**:
if both builtin Words and builtin Bytes occur in imported, unreachable or
public Source functions/prototypes, the trial rejects. Selecting a disjoint
entry does not bypass it. Nominal types merely named Words/Bytes do not count.
Unrelated declarations in the checked Core provider do not count either. This
is an explicit first-profile limit, not a final compositional design.

An unused Words helper/prototype still affects the whole-unit check profile.
Selecting an unrelated scalar entry must retain its scalar API and callable
signature. The corpus records `expected_profile` for the selected API and,
where different, `expected_check_profile` for the complete Source check.

## What is frozen

[source-cases.json](source-cases.json) contains **63 Source cases**: 32
intended admissions and 31 intended refusals. Ten primary programs reference
every one of the original 43 prospective Source observations. Helper/import
variants reuse thirteen references, for 56 references to 43 unique behaviors;
they are not 56 new independent answers.

| Group | Required behavior |
| --- | --- |
| Direct read/count/retry | Whole-root data, empty views, high-bit inputs, scalar entry/result guards and nonzero host subarray origins |
| Inspection and Fault | Another raw element may be inspected without a narrow-domain promise; provider Fault stays distinct from ordinary error |
| Active ordinary-error fields | Legitimate error zero, nonzero error and out-of-domain active error payloads |
| Ignored outcomes | Both success and error payload guards run even when the result is discarded |
| Helpers/modules | Direct, nested and imported whole-root forwarding with the same independent observations |
| Provider-free/unused roots | Pure helpers need no Core provider; an unused root cannot introduce an element scan |
| Unrelated scalar entry | An unreachable view declaration does not change the selected entry's scalar API/ABI |
| Nominal and Bytes controls | Local/imported domain and sum names retain identity, including cross-module builtin/nominal coexistence; prior Bytes/scalar contracts remain unchanged |

`observation_ids` reference the original row's backing, host begin/end, scalar
inputs and **`source` observation**. Do not copy that row's direct-host `core`
words into a Source oracle. Core host refusal publishes no output words;
`report_error` retains a provider error payload inside the checked caller. The
separate Core error observer makes that distinction explicit. Source Err payloads
remain subject to their declared domain guards.

Nine separately authored `literal_observations` cover pure unused roots,
provider-free helpers and scalar identity. They follow directly from the
frozen Source bodies and are additional informed expectations, not recovered
Core observations or compiler-generated answers. Admission-only controls without
runtime rows do not become runtime-qualified by passing the source receiver.

The negative cases preserve missing/writable/consuming access, multiple roots,
whole-graph mixtures, attempted windows/locals/returns/conversions, private/public
inference, unsupported generics and wrong physical Core kinds. Each candidate
diagnostic has a rationale. Existing early grammar/type failures remain explicit;
not every refusal is a new Words-specific check.

The mixed unused-prototype case intentionally tests mixture-preflight priority
before irrelevant binding. Its provider does not supply that prototype; the
secondary binding is unrun. Clean pure-helper, disjoint-entry and import cases
independently isolate mixture rejection. No Source-bindable byte operation is
invented from Core's unrelated multi-view `mixed` neighbor.

## Receiver contract

Each case has `id`, `files`, `entry`, `provider`, `baseline`, `candidate`, and
optional profile/observation metadata. `source.vive` is the root; additional
files are its authored Source modules. `provider:true` selects the frozen
[provider.vive](provider.vive); false selects none. Two wrong-kind cases supply
`provider_src` as a self-contained Core fixture: one has a byte input, the other
a word input. Admit each fixture with Core before treating it as a valid
Source-binding rejection control. Neither fixture changes the real provider.

The baseline fixes the already known simple `S_RESOURCE` refusals and selected
existing grammar/library controls. Other new negatives require rejection while
the receiver records their actual baseline codes. Those receipts must not
recalibrate candidate outcomes. Candidate codes are authored intended rules;
resolve any disagreement explicitly before changing the frozen record.

`targets` describes four separate operation refusals on a Source-admitted,
provider-free Words program: `emit-core`, `run`, `build`, and
`emit-core-exports`. They must not be counted as Source-check failures. The
first three require `S_VIEW`; grouped exports require `S_EXPORT_GROUP`. All
must preserve existing files and publish no new Core/map/build products.

`preserve_api_from_baseline` and `preserve_emission_from_baseline` require exact
comparison for old nominal/scalar/Bytes controls. `check_again_with_unused_provider`
additionally checks that Core declaration neighbors do not select Source view
kinds, confer host authority or change those contracts.

## Authoring check and next gate

An in-memory parser probe used compiler `ef98abfe5`, with ordinary module and
window parsing enabled. It parsed 68 Source module texts. Four deliberate syntax
controls retained their existing failures: public missing type `S_SIGNATURE`,
`Words[N]` and generic function `S_UNSUPPORTED`, and `[word]` type `S_SYNTAX`.
The probe ran no semantic checker, Core compiler or native program and calibrated
no value oracle. Its exact scope is recorded under `authoring_probe`.

Next run the baseline receiver with fresh checked declarations and coherent
Core tools, retaining exact refusals and absent products. Only after that
checkpoint should implementation and paired-spec adoption proceed. Candidate
qualification still requires actual Source → checked Core → Reference/native
outcomes, effects, host publication, guarded input, admitted counterexamples,
normal tools/editors and freshness. Preserve [#303](https://github.com/vive-code-lang/vive/issues/303),
the [broader proposal](../../../../docs/research/readonly-word-spans.md), all
earlier behavior/correction records and the separate resource/host/traversal
boundaries. No speed, size, token-efficiency or native theorem is claimed here.
