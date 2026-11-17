# Internal private type-hole experiment: tree_words

Status: the bounded internal solver/package/Reference/native experiment now
passes as recorded in [QUALIFIED.json](QUALIFIED.json). This is not a production
parser or language-default change. The pre-execution packet below retains its
original static findings and admission obligations; later results follow at the end.

## Real control and exact missing case

The retained production helper is core/std/btree.vive at `fe3a44bec`
([source association](ORIGINS.json)):

    places: word
    private fn tree_words(cap, edit words)
      words = (cap >> 2) +% 3
      guard words <= 922337203685477580
      words *%= 20

Its types already come from places:word. That is a declared default, not new
inference. Callers initialize words=0 before invoke (btree.vive:21-22 and
140-141). The prefix is published before the guard. Refusal therefore carries
that prefix, not the old0, a vacant result or an atomic rollback.

Use the unchanged arithmetic body in the concrete Core-facing package fixture
under route/, with no places defaults. Its public physical proc wrapper
declares cap:word and words?:word, initializes words0, retains words on both
ordinary exits, and explicitly calls the private helper. The private logical
header keeps the existing explicit edit mode:

    private fn tree_words(cap, edit words)

Only its two omitted private types are experimental holes. This presently
cannot reach body inference: Frame/Logical.parameters line38 requires a type
or places default and otherwise reports missing type for cap. This is a static
source-path observation, not a recorded compiler invocation.

Do not infer a missing edit keyword. Omitted scalar mode still means readonly
(Logical.lower line384); writing that input remains assignment requires an
edit parameter (Frame/Statements line233). A header supplied via implements
is inherited, not newly inferred. Neither is the experiment's claimed novelty.

## Bound the candidate

Internal opt-in only, with no new source glyph or default adopted. Infer only
monomorphic private physical-word parameter types from exact known call frames
inside one typed package. Preserve every authored mode, public header, success/
refusal occupancy and body byte. The first fixture has one private helper and
one explicit positional invoke; no ellipsis, recursive group, implicit generic
argument, new result-type inference, view, owner, loan or resource inference.

Public wrapper shape, stated with the existing explicit physical Core header:

    proc tree_words_probe in val cap:word words?:word ok = words err = words
      set words 0
      call tree_words cap words -> success refused
    success:
      return ok
    refused:
      return err
    end

The inferred explicit private header must be exactly equivalent to:

    private fn tree_words(cap: word, edit words: word)

The wrapper's known cap/words types constrain the two private parameter cells.
This is call-site constraint inference, not copying an implements declaration.
The helper's ordinary refusal must still retain the edited words place.
No input becomes take, no output becomes success-only, and no failure data is
staged away. The existing readonly cap and explicit editable words remain fixed.

## Verified package route and corrected insertion boundary

The earlier draft incorrectly identified Package/Sources.inputFiles line75 as
the insertion point for plain logical fn sources. That call to
Frame.parseNamedModule happens only for Frame.isModule sources, recognized by
the specific frame module NAME; preamble (Frame/Module lines25-39). Its
declaration parser accepts physical proc/braced forms (lines54-88), not this
plain indentation-based private fn. Do not send the helper through that dialect.

The existing core/tests/integration/packages/mixed/vive.toml selects
reader.vive/client.vive under [[module]].core and policy.vive under .surface.
The supplied route/vive.toml uses that Core-facing module.core route for
sizes.vive; it deliberately does not label the file surface or add a frame
module preamble. Its public proc is indexed by Package/Core.coreNames
(lines17-23) and coreSource (lines107-114). The private fn stays file-local;
coreSource passes its original lines through unchanged.

Compiler/Package/Command.loadSources sends prepared.coreText through
Source.loadRoots (lines68-71), then files.moduleAt (line80), and finally
Package.linkCore (line85) preserves private local procedure identities.
Source/Module.parseCoreBody first calls callables (lines62-65). That collector
recognizes private fn (logicalHead lines10-11) and calls Logical.header at
line50; this is where the missing private type first refuses. parseCoreBody
also calls Logical.header again at line120 before Logical.lower at line129.

Minimal internal experiment: an opt-in private-type prepass at this
Core-facing Source.Module collection boundary, before callables parses the
selected private logical header. Collect the explicit public physical call
frame plus explicit positional call actuals; reuse Solver.fresh/unify/known
(lines72/102/116) for the two equality cells. Seed them only from known
caller-place types, using the existing physical-word/type bridge. Never merge
nominal types because their physical representations happen to match.

Supply the solved types as a per-private-header overlay at BOTH Logical.header
call sites (collector and body parse), or materialize a fully explicit header
in an internal captured input. Keep original authored bytes/source locations
as evidence if materializing. Existing Logical.parseHeader, readonly/edit
semantics and Frame.lower remain unchanged. No general text parser, type
default or generic inferencer is proposed. The narrow partial-header/call
adapter is new work to coordinate with Jeff; it is not already implemented.

route/sizes.vive is the explicit control. route/sizes.type-holes.vive is the
candidate input, not selected by the manifest until a separate internal opt-in
experiment exists. The route is source-reviewed only; neither package was
invoked, admitted or executed. No shared implements inheritance is counted as
new inference. The semicolon-based value-oriented Surface parser is not
substituted for the Core-facing logical-file parser.

The value-oriented PrivateInputs pass is not that adapter. It scans .statements
(PrivateInputs lines190-194), and Elaboration.formals currently rejects unknown
types on non-value modes (Elaboration line60). Its Signature.result is already
a concrete Ty. Do not route untyped Frame text through that pass or claim it
infers access modes, effects, loan roots or exit masks. A new generic inferencer
or a rewrite of Jeff's Frame lowering is outside this experiment.

## Six independent literal histories

CASES.json fixes initial words0 and literal cap/status/final-words values.
Let q be floor(cap/4)+3. The contract is OK with q*20 when q is at most
922337203685477580; otherwise ERR with q already published. This independent
closed form explains the literals; no compiler implementation computes them.

The threshold cap3689348814741910311 succeeds with18446744073709551600.
The next cap refuses with922337203685477581. u64MAX refuses with
4611686018427387906, rather than0 or the wrapped product. These are complete
unsigned64 values, never packed scores or floating-point approximations.

Later callers must observe the helper's ordinary status and full words value
separately on both exits. Replaying a pure helper through two accessors is two
observations of one history, not two independent histories. Outer host cap
arguments may be by-value; this is internal Core place writeback, not an
external input-region mutation claim.

Required refused neighbors, all presently unrun:

- A public/header hole remains invalid; public interfaces stay explicit.
- Removing edit from words stays a readonly-assignment refusal.
- Inconsistent known caller types cannot unify and require an annotation.
- An uncalled/unconstrained private header does not acquire an implicit word
  default. Body-only discovery is outside this call-frame-only candidate.
- Nominal, borrowed, owning, generic and recursive/ambiguous-target boundaries
  remain explicit instead of being reduced to their physical word layouts.

Only after the explicit control and candidate headers are independently
admitted may Reference/native comparisons run. Preserve the exact package,
source/build pins and all first failures; require identical exit masks and
the six literal outputs. Existing btree_init/tree_grow resource/allocator
behavior remains outside this extracted arithmetic helper.

This is a feasibility and contract-preservation experiment. places:word may
already be cheaper for homogeneous files, so no source-token or whole-agent
saving is assumed. No numeric, memory, custody, public API or host ABI policy
changes; no production implementation or database/container-parity claim.

## Frozen integration controls

`explicit.vive` retains the helper body and adds three independently authored
physical Core callers. `tree_words_probe` preserves the inner exit; separate
status/value roots catch both continuations and return ordinary OK. Their only
outer argument is cap by value; initial words0 is internal, not host storage.
`type-holes.vive` differs only by deleting the two private `:word` annotations.
The same observer statements and all six literal histories are unchanged.
The internal adapter must restore byte-identical `explicit.vive`, preserve edit
and every body/exit byte, and still pass actual Core admission. That generated
source is a candidate product, never the independent explicit control.

The package manifest selects the explicit Core-facing control, not the unknown
candidate or an inferred public interface. First run it; the source-reviewed
loader route above is not admission evidence. All runtime/adapter/cost gates are
unrun at this packet checkpoint. The old places:word alternative remains a
fair potentially shorter control; no token saving is predicted here.

## Executed internal experiment

The [qualification](QUALIFIED.json) separates the six pre-implementation literal
histories from eight post-model adapter controls. The original explicit Core
and typed package controls admit; the unmodified type-hole source refuses its
missing cap type. The first adapter run fails Lean CLI exit-type elaboration
before publishing a product. The corrected adapter uses the same solver and
oracles and produces byte-identical explicit source, retaining both edit and
all body/exit bytes. Its actual generated product also admits in a fresh package.

The independent Core caller gates pass twelve Reference and twenty-four native
O0/O2 observations per lane over the same six histories. Every outer observer
returns OK and exposes either inner status or the full word, including refusal
prefixes. Both native output guards pass. Four owned libraries were retired
(64KiB allocated). No host input-memory claim follows from by-value cap inputs.

Complete fixture counts are255/256 tokens explicit,251/252 with private holes,
and255/256 with the existing declared places default (cl100k/o200k). The default
alternative separately admits. Four saved tokens are feasibility evidence,
not a production or minimum2x result. Keep this adapter internal: no production
parser hook, implicit access/exit policy, nominal-layout inference or new default
is selected. Continue only with representative contracts that justify broader
inference, retaining explicit public boundaries and compile/repair costs.

[Verified replay and restoration](../../../../docs/research/results/private-word-inference-linux-20261117.json)
retain original/corrected failures, package/source association, the post-model
controls and both runtime lanes. Before inferring edit modes, qualify the common
logical readonly rule across explicit operations and both callee exits; the
ordinary-assignment refusal here does not establish that wider property.
