# Which Surface inference decisions are proved?

Three different questions arise when a brace module passes type checking.

| Question | Where to look |
| --- | --- |
| Did the solver find the type forced by the annotations and uses? | [Decision rule](#decision-rule) and [solver theorems](#solver-theorems) |
| Do the annotations on this resolved body satisfy the source typing rules? | [Proof for one source body](#proof-for-one-source-body) |
| Does the selected graph have the same possible completed outcomes as the expanded source under the same policy and provider replies? | [Execution of a mixed program](#execution-of-a-mixed-program) |

To inspect a concrete case, build the [compiler tools](../../core/README.md#try-it)
and run the coverage query from the repository root.

```sh
./dev coverage surface/spec/examples/sum.vive sum_to
```

In `exports[0].proofs`, `sourceTyping.status` and `sourceProgram.status` both
read `proved` for this entry. Each result lists its own theorem, claims and
assumptions. For a different entry, `firstUnsupported` locates the first site
outside the corresponding proof. [Coverage report fields](../../core/design/checked-declarations.md#check-proof-coverage) · [Supplying a Core library](#clients-with-a-core-library)

## Decision rule

The Lean proof covers the constraint solver that the Surface frontend calls.
A solution assigns a type to each variable. An annotation fixes its type.
An equality requires two variables to have the same type, including the
identity of each named domain. Equal numeric bounds alone never identify two
names.

1. Solve exact annotations and equalities. Each connected group with no
   annotation is free. A group cannot have conflicting annotations.
2. Use a conversion's target as a hint only when the equations leave its
   operand free. All hints on that group must agree.
3. Require a unique type for each operation that needs one. Check the
   numeric, scalar, wrapping, full-word, signed, counted-loop, binding and assignment
   restrictions against those types.

For example, when `N` is the only declared domain, `return 1 < 2` still
doesn't say which numeric type the two operands have. `return N(1) < 2`
does. Similarly, `A(u)` and `B(v)` can be valid conversions from a known
type. If a later equality connects `u` to `v` and nothing fixes their type,
the two hints conflict. The [compiler regression](../../core/tests/unit/SurfaceInference.lean)
exercises both cases.

## Where the constraints come from

[Header registration](../../core/Vive/Surface/Elaboration/Headers.lean)
gives each omitted private position one type variable shared by all callers.
Discovery follows arguments and results through calls. A newly known type
wakes the bodies waiting on it. The [body checker](../../core/Vive/Surface/Elaboration/Bodies.lean)
records [lexical bindings and expression sites](../../core/Vive/Surface/Elaboration/Bindings.lean)
as it adds equations to the [shared type problem](../../core/Vive/Surface/Elaboration/Problem.lean).
Conflicting equations fail at the use that introduced them. The
[solver](../../core/Vive/Surface/Elaboration/Solver.lean) applies conversion
hints and checks deferred operations once their operand types are known.
[Package schemes](../../core/Vive/Surface/Elaboration/Scheme.lean)
use the same checker with a symbolic numeric parameter.

Lean checks that the [discovery worklist](../../core/Vive/Surface/Elaboration/PrivateInputs.lean)
terminates. Each scan either removes an unresolved class or decreases the
number of pending bodies. Merging classes combines their subscribers.
Only the first resolution of a class can enqueue subscribers.
The lexicographic measure uses both counts and is erased during
compilation.

`Watching.learns` identifies the unresolved representative of every
slot after a learned equality. Compression, allocation and joins
keep subscriptions attached to the class they observe, including
a fresh temporary elected as the root by rank. `Tracking.waiting`
and `Tracking.wakes` cover every modeled scan. Subscribers follow
the new representative while their slot is unresolved. When the
slot acquires a concrete type, every subscriber is queued, including
those whose scheduling flag was already set. `Watching.initial_ready`
establishes the queue and root invariants at startup.
[Union events](../../proofs/lean/ViveProofs/Inference/Discovery/Watching/Events.lean) · [Subscription paths](../../proofs/lean/ViveProofs/Inference/Discovery/Watching/Tracking.lean) · [Initial queue](../../proofs/lean/ViveProofs/Inference/Discovery/Watching/Initial.lean)

The type of a field read or a propagated Result is constrained by
its surrounding expression even when its receiver is unresolved.
`Discovery.project_reads` derives the two constraints from the
receiver component and the use. `Discovery.deferred_context`
proves that the projection of an unresolved local has exactly the
type information forced by the surrounding slot. This lets a typed
local binding or arithmetic return resolve a later call and thereby
supply the receiver's missing type. `project_pending` also records
the subscription needed for the following scan. [Projection
transfer](../../proofs/lean/ViveProofs/Inference/Discovery/Projection.lean) · [Regression
cases](../../core/tests/unit/SurfaceInference.lean)

The guarded equation model covers projections returned from
helpers or passed as arguments to nested monomorphic calls.
Receivers can be formal parameters, locally aliased slots or
procedure results. In the following chain the call from `run`
determines that `box` and its alias `saved` have type `Box`.
Projecting `inner` then determines that `first` receives an
`Item`. The worklist also finds these types when it scans the
helpers before the caller.

```vive
pub domain N = 0..15;
pub record Item { field:N; }
pub record Box { inner:Item; }
first(item) -> N { return item.field; }
second(box) -> N { saved := box; return first(saved.inner); }
pub run(input:Box) -> N { return second(input); }
```

A set of type assignments is closed when all its members satisfy
the initial annotations and ordinary equations, and each agreed
receiver type supplies the equation for its field or Result payload.
The union of the closed sets is itself closed. It leaves every
slot as general as these equations permit. `Conditional.inferred_iff`
proves that, given a nonempty such set and allocated headers, the
compiler reports a type exactly when every member of that union
assigns it to the slot. `Conditional.obtains_iff` follows the type
through installation in an eligible signature hole. The source
profile combines the ordinary lexical expression and statement
rules with direct aliases, projections and nested calls whose
heads are unambiguous. `Conditional.inputs_order` varies the
order of bodies in the same prepared signature environment. The
static equation proof is a specialization of the guarded proof.
[Source clauses](../../proofs/lean/ViveProofs/Inference/Discovery/Conditional/Clauses.lean) · [Expression profile](../../proofs/lean/ViveProofs/Inference/Discovery/Conditional/Term.lean) · [Worklist](../../proofs/lean/ViveProofs/Inference/Discovery/Conditional/Agenda.lean) · [Installed signatures](../../proofs/lean/ViveProofs/Inference/Discovery/Conditional/Installed.lean)

A direct return can use a name shared by an ordinary declaration
and an outcome tag. [`returned_tag_waits`](../../proofs/lean/ViveProofs/Inference/Discovery/Script.lean)
covers one scan step outside the unambiguous profile. For an unresolved
result, the scan observes the shared slot without assigning a type.

`Conditional.ground_obtains` gives a criterion in terms of
individual assignments once the source gives each receiver an
anchor. An anchor can arrive across any chain of ordinary
equations and earlier component projections. `Passed.generated`
derives the relevant clause through arbitrary local aliases.
`source_field` and `source_success` apply it to the actual
private-input pass. [Dependency
paths](../../proofs/lean/ViveProofs/Inference/Discovery/Conditional/Paths.lean) · [Aliases](../../proofs/lean/ViveProofs/Inference/Discovery/Conditional/Aliases.lean)

`Headers.Guarded.Has` and `Typed` give ground nominal typing rules
for this grammar. A local use reads its binding. Each actual of a
monomorphic call has the type of the formal at the same position.
A field requires the member on the receiver's type, and propagation
requires a Result with the chosen success type. `WellTyped.equations`
derives compatible guarded equations from a single such typing.
`installed_sound` proves that every ground typing agrees with
every slot the pass installs. Given legal headers and distinct
declarations, `typed_order` also proves that separate preparations
in different orders give the same types by name and position.
[Ground typing](../../proofs/lean/ViveProofs/Inference/Headers/Guarded/Typing.lean) · [Equation generation](../../proofs/lean/ViveProofs/Inference/Headers/Guarded/Derivation.lean)

If the equations determine the receiver of each projection and its
type provides the selected component, `typed_principal` gives a
principal substitution. Assigning a nominal type to each free
class of the discovery forest generates exactly all joint ground
typings of the resolved declarations. An eligible omitted slot
gets type `T` exactly when every typing assigns it `T`. This
criterion includes the constraints shared among recursive helpers.
`Anchored.covered` establishes the receiver condition from paths
starting at annotations or ordinary equations. Those paths can
cross any number of caller arguments and earlier projections.
These judgments express discovery's nominal type requirements.
Subsequent compiler passes check arithmetic, effects and ownership.
[Principal substitution](../../proofs/lean/ViveProofs/Inference/Headers/Guarded/Principal.lean) · [Source paths](../../proofs/lean/ViveProofs/Inference/Headers/Guarded/Paths.lean)

A known field supplies its declared type to the right side of a field
replacement. When a whole variable is replaced before its type is
known, discovery records the two slots. After resolving independent
caller and body contexts, it considers the pending equalities together.
For allocated pairs with a common solution, Lean proves that this step
adds exactly the forced scalar and copyable aggregate types. An owning
aggregate cannot anchor a replacement. [Replacement theorem](../../proofs/lean/ViveProofs/Inference/Discovery/Replacement/Finish.lean)

An outcome's tag has priority when the call has that outcome as its
context. Otherwise the name can denote a record, a conversion, a numeric
scheme or a procedure. Consider this pair of declarations.

```vive
pick[T](flag:Bool,x:T) -> T { if flag { return x; } return 0; }
pass(flag,x) -> A { return pick(flag,x); }
```

If `A` is a declared numeric domain containing zero, the return context
constrains `x` to `A`. The fixed parameter constrains `flag` to `Bool`.
Conversely, a scheme `less[T](x:T,y:T) -> Bool` gets no type for `T`
from its result. A call such as `less(1,2)` needs an operand with a known
numeric type. Repeated occurrences of `T` at one call share one variable.
Separate calls may request different domains, including domains with the
same bounds.

### Numeric declaration and substitution

For the one-binder Surface profile, `Templates.headers_iff` proves that
header collection succeeds exactly for the permitted authored forms. Each
scheme has a statement body, an omitted effect annotation, and explicit
value parameters. A parameter can name the lexical binder or a closed
scalar. A public scheme’s fixed types must be visible or intrinsic Bool.
The result names the binder or intrinsic Bool. A binder named `Bool`
takes precedence. The returned plans contain exactly the positions
read from the source. `Templates.collected` identifies the source unit
and declaration for each entry in the table. [Positions](../../proofs/lean/ViveProofs/Inference/Templates/Slots.lean) · [Header decision](../../proofs/lean/ViveProofs/Inference/Templates/Gather.lean)

`Templates.Lexical.collect_iff` extends the decision to whole bodies.
Each body must have a derivation of the scalar grammar, and each ordinary
helper it calls directly must have explicit parameter types. The lexical
reference list follows source order through argument lists, both branches,
and all match arms. Conversions and lane operations contribute only
references in their arguments. Before any request, each public scheme
must also pass the rules for local scopes, patterns, annotations, call
heads and arities. A counted loop binds a read-only index. Both branches
must terminate for a conditional to be terminal, and each public body
must be terminal at its end. The proof characterizes this lexical check.
Closed workers go through ordinary type checking after substitution. [References](../../proofs/lean/ViveProofs/Inference/Templates/Lexical/Read.lean) · [Scope rules](../../proofs/lean/ViveProofs/Inference/Templates/Lexical/Statements.lean) · [Collection](../../proofs/lean/ViveProofs/Inference/Templates/Lexical/Collect.lean)

`Templates.instantiate_iff` describes the private declaration produced
by substituting one argument. The lexical rewrite changes the binder’s
type and call references. It preserves local names, patterns, child
order and source positions, including in nested match arms. For every
collected plan and declared numeric argument, `Templates.specialize`
proves the substitution succeeds, every binder position names that
argument, and every fixed position keeps its type. These results end
at the closed declaration, before its body is checked. [Lexical relation](../../proofs/lean/ViveProofs/Surface/Rewrite/Tree.lean) · [Substitution](../../proofs/lean/ViveProofs/Inference/Templates/Substitution.lean) · [Instance signature](../../proofs/lean/ViveProofs/Inference/Templates/Instances.lean)

### Purity of numeric schemes

`Templates.Purity.accepts` gives the exact condition for publishing
the rows generated by ordinary elaboration and specialization. Starting
from each concrete worker, every reachable procedure must have a statement
body and empty inferred and declared effects. Its parameters are scalar,
and its result and typed expression sites are scalar or a Result with
scalar payloads. The check follows every ordinary call and rejects an
external provider. For a public scheme, the compiler also follows
lexical calls through other schemes and applies the same rule to every
ordinary helper reached along those paths. This applies even when the
public scheme has no concrete requests. The traversals terminate on
cyclic graphs because each visit either discovers a procedure or removes
a duplicate from the pending list. [Closure](../../proofs/lean/ViveProofs/Inference/Templates/Purity/Traversal.lean) · [Public references](../../proofs/lean/ViveProofs/Inference/Templates/Purity/Public.lean) · [Publication](../../proofs/lean/ViveProofs/Inference/Templates/Purity/Program.lean)

`Templates.Purity.checkPrepared_reachable` follows procedure targets
in the emitted expression tables. Every target reached from those roots
resolves to a checked source function satisfying the policy, with no
lexical task scope. The public scheme table contains each selected
source declaration once, with its original path and exact lexical
references. `Templates.checkPrepared_scheme_name` identifies the
published names by the declarations and public name set of the input.
[Typed call paths](../../proofs/lean/ViveProofs/Inference/Templates/Purity/Sites.lean) · [Public table](../../proofs/lean/ViveProofs/Inference/Templates/Exports.lean)

### From requests to checked workers

A template call puts a numeric requirement on a fresh variable, then
checks its arguments and records a request. The compiler solves the
ordinary bodies together, then solves each new instance separately.
Before starting an instance, it drops the previous batch’s checks
and conversion hints and keeps the solved types. Lean proves that
every new request carries a numeric requirement and that later batches
preserve earlier answers. After each successful solve, every assignment
satisfying the equations gives each queued variable a unique declared
numeric domain. [Numeric arguments](../../proofs/lean/ViveProofs/Inference/Templates/Numeric.lean)

Once the compiler reaches the queue, `checkPrepared_finite` proves it
reaches an actual stop or diagnostic in finitely many steps. A new
instance consumes a previously unseen pair from the finite set of
scheme names and domains. It can add requests. Reuse leaves the queue
intact and advances the cursor. The termination proof uses these two
counts lexicographically, including for recursive schemes. [Finite queue](../../proofs/lean/ViveProofs/Inference/Templates/Termination.lean)

`Templates.checkProgram_instances` relates the actual queue to the
checked module. Two requests share a worker exactly when both the
declaration name and the nominal argument are equal. `Report.workers`
gives one additional function per distinct pair, in first-request
order. Its private declaration is the authored lexical substitution,
and its checked input and result types match the closed header.
`Report.origin_iff` identifies the original declaration, binder,
argument and ordered requesting sites in the module’s instance table.
Every private scheme needs a request. Public schemes can be unused.
These theorems start from successful checking of the resolved units.
The source model below describes the equations before ordinary body
checking for its specified grammar. [Module theorem](../../proofs/lean/ViveProofs/Inference/Templates/Program.lean) · [Worker and origin queries](../../proofs/lean/ViveProofs/Inference/Templates/Origins.lean)

### Required numeric definitions in packages

For a required package row, `Package.header_iff` specifies one public
function with one numeric binder, a statement body, empty imports,
no exits and no effect annotation. The value inputs and result may
name the binder or intrinsic Bool. `Package.Contract.work_iff` describes
lexical validation and substitution in this isolated source. The
reference list must be empty. A rigid nominal type, distinct from
intrinsic Bool, replaces the binder throughout the declaration.
`Package.Accepted.types` proves that the checked parameters and result
retain exactly these dependent and fixed positions, including when
the binder itself is called `Bool`. [Header](../../proofs/lean/ViveProofs/Inference/Package/Header.lean) · [Rigid body](../../proofs/lean/ViveProofs/Inference/Package/Rigid.lean) · [Checked positions](../../proofs/lean/ViveProofs/Inference/Package/Admission.lean)

`Package.Archive.present` identifies every required row of
`Interface.api` by its name, declaring origin and source string.
The compiler sorts the distinct names lexicographically. For the
same origin and name-to-source map, `Archive.stable` proves the
required field is identical regardless of map insertion order.
A scheme-free interface omits the field. `Archive.changed` proves
that changing any retained definition changes the logical input
even with the same signature. `Archive.readback` connects the
string emitted by the producer directly to the parser derivation
on a successful consumer reload. These theorems concern the
logical JSON value before storage or cache lookup. [Ordered
rows](../../proofs/lean/ViveProofs/Inference/Package/Archive/Rows.lean) · [Logical field](../../proofs/lean/ViveProofs/Inference/Package/Archive/Fields.lean) · [Readback](../../proofs/lean/ViveProofs/Inference/Package/Archive/Inputs.lean)

For a parsed implementation file, `Archive.lookup` characterizes
the entire scheme table after collection. Each entry either came
from a previous file or from a checked public declaration in this
one. The added keys are distinct and fresh. `Archive.issue` locates
the exact source window of every selected declaration. Its
`Issued.readback` theorem follows this window into a successful
consumer parse. `Issued.differs` shows that editing the text
between `pub` and the closing brace changes the logical API when
both versions export the same module and procedure name. [Declaration
collection](../../proofs/lean/ViveProofs/Inference/Package/Archive/Collection.lean) · [Source to consumer](../../proofs/lean/ViveProofs/Inference/Package/Archive/Producer.lean)

When the compiler loads a logical interface, `Package.archive_entry`
identifies the declaration, canonical module origin, parser derivation
and checked payload of every supplied scheme row. `Package.archive_scheme`
gives the same certificate for every result of a name lookup. These
hold before the consumer requests any workers. The rigid contract
includes successful ordinary body inference and the numeric requirements
it returned. [Payload decision](../../proofs/lean/ViveProofs/Inference/Package/Payload.lean) · [Required rows](../../proofs/lean/ViveProofs/Inference/Package/Load.lean)

`Package.Workers.load_iff` describes consumption of the scheme
tables throughout a package's module scope. Each definition
contributes its canonical public name. Each external definition
also contributes one linked source unit in table traversal order.
`Workers.transmitted` follows a published declaration from its
original source window into that singleton unit. `Workers.linked_iff`
characterizes the successful link exactly by the scoped body rewrite.
The declaration receives its defining package key. Its binder and
all of its parameter and result tokens are preserved, including
fixed intrinsic Bool positions. [Linked
header](../../proofs/lean/ViveProofs/Inference/Package/Workers/Headers.lean) · [Definition transport](../../proofs/lean/ViveProofs/Inference/Package/Workers/Linked.lean)

`Templates.checkUnits_instances` retains the entire instance
report, including exact nominal types and request locations, after
effects and ownership checking. `Workers.request` identifies the
physical symbol assigned to a public request from that report.
`Workers.arguments_iff` says that within a consumer two symbols
coincide exactly when both requests select the same declaration
and nominal domain. `Workers.consumer_apart` distinguishes a
public instance from workers in every other consumer package.
`Workers.apart_member` separates these symbols from every ordinary
member. The physical name contains a length-prefixed, escaped
consumer identity followed by the encoded worker. [Imported
units](../../proofs/lean/ViveProofs/Inference/Package/Workers/Sources.lean) · [Pipeline](../../proofs/lean/ViveProofs/Inference/Templates/Pipeline.lean) · [Physical names](../../proofs/lean/ViveProofs/Inference/Package/Workers/Names.lean) · [Requested worker](../../proofs/lean/ViveProofs/Inference/Package/Workers/Required.lean)

`Surface.Emission.primary` identifies the primary physical declaration
of every successfully lowered statement body in an input unit. It
retains the selected layout name and frame, the declaration position,
the original parameter slot names and the exact instructions returned
by body compilation. `Emission.sharing` proves helper coalescing
preserves the primary position and suppresses a helper only when a
definition in the same scope already has identical header and
instruction words. `Workers.Requests.lowered` follows each solved
template request into its primary declaration under the selected
physical naming and visibility functions. [Helper sharing](../../proofs/lean/ViveProofs/Surface/Emission/Groups.lean) · [Primary
procedure](../../proofs/lean/ViveProofs/Surface/Emission/Primary.lean) · [Source units](../../proofs/lean/ViveProofs/Surface/Emission/Pipeline.lean) · [Requested instance](../../proofs/lean/ViveProofs/Inference/Package/Workers/Generated.lean)

`Package.Workers.prepare_workers` follows solved requests
from the package compiler through physical layout selection,
body emission and file placement. The compiler constructs its
member ABI and frame-call target tables from encoded keys that
exclude the reserved dollar marker. Each generated worker
survives the removal of imported stubs and provider adapters. Each emitted
procedure is private, has the selected symbol and frame, and
contains the exact compiled instructions, source slots and location.
`Placement.same` identifies shared keys directly from emitted
procedure names. `WorkerFile.different` distinguishes a public
worker from those in other consumer packages. [Selected
frames](../../proofs/lean/ViveProofs/Inference/Package/Workers/Frames.lean) · [Materialized worker](../../proofs/lean/ViveProofs/Inference/Package/Workers/Emitted.lean)

`Manifest.input_workers` starts with the source file selected by
the producer’s actual manifest. For each public numeric scheme
the ordinary or mixed parser identifies the exact text from
`pub` through the final brace, including intervening Unicode
characters and trivia. The compiler reserves the scheme’s
name, checks the isolated declaration, and publishes that
window. When a separately prepared consumer takes the issued
document at its module origin, `Workers.package_transfer`
identifies the checked definition, linked unit, pipeline and
returned file map containing each requested worker.
`Grants.external_fresh` proves every request to expand a
forwarding declaration belongs to a local module. This keeps
the imported numeric definition at its original key in both
the pipeline units and the checked scheme table.
`Workers.differs` distinguishes edits within the original
body in the enclosing logical JSON. [Manifest to worker](../../proofs/lean/ViveProofs/Effects/Package/Manifest/Workers.lean) · [Package
preparation](../../proofs/lean/ViveProofs/Inference/Package/Workers/Prepared.lean) · [Producer to consumer](../../proofs/lean/ViveProofs/Inference/Package/Workers/Publication.lean)

`Workers.routed_iff` selects the authored disk path whenever it
is a parsed local input. Otherwise, it selects the first parsed
file in manifest order. `Files.installed` identifies the exact
ordered declarations in the compiled map at each local path,
including appended provider wrappers and labels. `Workers.retained`
identifies the complete checked function array in the source
index returned for tooling. [Routing](../../proofs/lean/ViveProofs/Inference/Package/Workers/Local.lean) · [File
contents](../../proofs/lean/ViveProofs/Inference/Package/Workers/Files.lean) · [Source index](../../proofs/lean/ViveProofs/Inference/Package/Workers/Placement.lean)

`Package.Intervals.check_iff_domain` proves that after the isolated
header, lexical and rigid body checks, the final admission condition
is the existence of a legal signed or unsigned interval satisfying the
inferred requirements. Generation starts with an empty interval contract.
The operation checker restricts it by exactly the conditions required
at each operation’s unique type in the solved model. Folding imposes the carrier and range conditions of the typed source
tree. `Folding.constants_iff` proves that the compiler’s whole constant
pass accepts a legal candidate interval exactly when the incoming
contract and this tree condition both admit it. An operand literal at
the rigid type must fit the selected carrier. When that literal is
stored, the rule becomes exact membership in the interval. Every
folded arithmetic or conversion result must also fit its domain, and
the rule visits all match arms. [Literal rules](../../proofs/lean/ViveProofs/Inference/Package/Intervals/Folding/Atoms.lean) · [Typed tree](../../proofs/lean/ViveProofs/Inference/Package/Intervals/Folding/Tree.lean) · [Constant decision](../../proofs/lean/ViveProofs/Inference/Package/Intervals/Constants.lean)

`Package.Intervals.archive_domains` recovers the actual checked rigid
function, its generated operation demands, the models of its solved
store and the expression sites marked for storage. The accepted
intervals are precisely those satisfying the operation demands and the
condition on constants in that typed body. This judgment uses the
compiler’s primitive binary constant arithmetic. The published
result is canonical. Consequently `archive_implies_iff` proves
compatibility with a new requirement exactly when every legal interval
admitted by the archived requirement satisfies the new one. [Domain judgment](../../proofs/lean/ViveProofs/Inference/Package/Intervals/Domain.lean) · [Operation conditions](../../proofs/lean/ViveProofs/Inference/Package/Intervals/Operations.lean) · [Admission and compatibility](../../proofs/lean/ViveProofs/Inference/Package/Intervals/Summary.lean)

`Packages.Contracts.Report.offer_iff` applies this criterion to an
individual published scheme. `Report.check_domains` lifts it to the
actual compatibility check against a previous report. All requested
numeric schemes must be present under their qualified names, agree on
the published frame and preserve every legal interval previously
admitted. The same comparison enforces the ordinary member obligations.
[Manifest replacement](../../proofs/lean/ViveProofs/Inference/Package/Intervals/Promises.lean)

`Parser.Declarations.Document.window` proves that the parser records
the visibility keyword and final closing brace of each public statement
function at ordered positions in the original lexer stream. The text
between those tokens includes all whitespace, comments and multibyte
characters in the authored declaration. `Package.parsed_payload` proves
that extracting this slice always succeeds after parsing a supported
declaration. The required payload encloses it in a module declaration.
`Package.Required.window` identifies the corresponding window when
loading a required row. [Ordered lexemes](../../proofs/lean/ViveProofs/Grammar/Lexer/Windows.lean) · [Parser endpoints](../../proofs/lean/ViveProofs/Parser/Declarations/Ranges.lean) · [Package window](../../proofs/lean/ViveProofs/Inference/Package/Spans.lean)

`Text.Document.Indexed.offset_iff` proves that lookup by line and
column inverts advancing the lexer through the preceding characters.
`Indexed.byteOffset` gives the UTF-8 width of that prefix, and
`Indexed.extract` identifies the original characters between two
offsets. `Package.Required.authored` applies the resulting text
criterion to the declaration coordinates returned by parsing. [Lexer
coordinates](../../proofs/lean/ViveProofs/Text/Document/Site.lean) · [UTF-8 indexing](../../proofs/lean/ViveProofs/Text/Document/Slice.lean) · [Scheme text](../../proofs/lean/ViveProofs/Inference/Package/Text.lean)

### Private signatures by source position

For a resolved group of helpers, assign a nominal type to each parameter
and result by declaration name and position. An assignment must respect
the written and imported contracts and satisfy the lexical equations of
every body. Calls to a helper share its contract. Each template call
chooses its own binder. The grammar covers literals, names, operators,
ordinary calls, record construction, conversions, numeric templates,
packed lane operations, typed bindings, aliases, branches, loops and returns. A fallible launch
introduces the worker result type and await reads it. For `lane.add(a,b,8)`,
the discovery equations give every operand the same type as the result.
A public scheme can use this intrinsic even before its first request.
The compiler checks the arity and literal width at preflight and the
full unsigned word domain at specialization. An import under the alias `lane`
selects its members. Importing the same module under `other` allows
both `other.add` and `lane.add` in one body. The intrinsic’s resolved
key differs from every lexical declaration key, and lowering retrieves
its authored operation. The source-position theorem requires each call
head to be unambiguous under every expected type. [Lane recognition](../../proofs/lean/ViveProofs/Inference/Templates/Packed.lean) · [Source model](../../proofs/lean/ViveProofs/Inference/Headers/Equations.lean)

`prepare_iff` states the conditions on parameter names, origins, modes
and return annotations that make the production header pass succeed.
`setup_iff` gives the same criterion through private type installation
for all statement forms.
Given legal headers and one compatible assignment, `infer_positions`
proves that an eligible hole has type `T` after private discovery exactly
when every assignment gives it `T`. The compiler establishes the bounds
and creates a distinct cell for each hole. For the same distinct
declarations in different orders, `infer_order` proves equal answers at
every source position, including positions whose cells get different
numbers. This includes recursive and unused helpers. [Preparation and
discovery](../../proofs/lean/ViveProofs/Inference/Headers/Decide.lean) ·
[Template examples](../../proofs/lean/ViveProofs/Inference/Discovery/Examples.lean)

For a successfully checked module, `Templates.checkProgram_output`
uses the plans derived from the written headers. It follows these
declared and inferred positions through body checking, solving,
numeric specialization and finalization. Each authored monomorphic
declaration outside the reserved instance namespace has a checked
function at its source path with all the specified types. The return
type supplied to the body checker agrees with the emitted result for
every supported statement form. Conversion hints can determine
additional inputs during ordinary solving. [Checked signatures](../../proofs/lean/ViveProofs/Inference/Templates/Sources.lean) ·
[Body return type](../../proofs/lean/ViveProofs/Inference/Persistence/Result.lean)

For a restored module graph admitted by the ordinary frontend,
`Persistence.restored_authored` identifies each monomorphic procedure
at its source path and its entry in the final type environment.
Linking establishes distinct names, and the emitted row keeps the
authored parameter names in order. `Published.guarded` follows any
written or eligible forced type to that environment entry. If the
source equations settle the whole header under the principal
substitution criterion, `Published.exact` identifies the entire
published signature with its name, parameter types and result
in every ground typing. [Emitted contract](../../proofs/lean/ViveProofs/Inference/Persistence/Authored.lean) · [Frontend table](../../proofs/lean/ViveProofs/Inference/Persistence/Frontend.lean)

Installation admits copyable scalars, records and outcomes. A resource
hole requires an eligible private `view` position and a prepared
nominal whose finalizer takes that exact resource and returns a scalar
`Result`. The typed CPU profile applies these checks per position.
The historical S-INFER-008/009 examples used one view and narrower
helper results. [Source position](../../proofs/lean/ViveProofs/Inference/Headers/Origins.lean) ·
[Resource and finalizer](../../proofs/lean/ViveProofs/Inference/Discovery/Views.lean) ·
[S-MODULE-023](../spec/SPEC.md#s-module-023)

Before checking a body, the compiler needs its result type. A result
inferred without an inherited signature and each input passed by
value must have a known copyable type. The header check requires
an explicit type on each `edit` or `take` input. Each omitted private
`view` needs a known resource with the finalizer above. A helper that
omits both an input type and the result type satisfies both checks.
The helper’s name cannot coincide with an alternative of its result.
For legal distinct headers in the source profile, `contracts_iff`
proves these exact conditions in terms of the declared and forced
position types after discovery. Once the contract is ready, processing
other bodies preserves its readiness. The proof uses the same input
and result checks as the compiler. [`contract_reads`](../../proofs/lean/ViveProofs/Effects/Generation/Headers.lean)
shows that successful header validation preserves any reflexive,
transitive relation preserved by reading a known type. For every ordinary name outside
the instance namespace, `checkProgram_policy` proves the emitted
signature satisfies the two policies after successful elaboration,
including for bodies outside this profile. [Admission decision](../../proofs/lean/ViveProofs/Inference/Persistence/Admission.lean) · [Emitted contracts](../../proofs/lean/ViveProofs/Inference/Persistence/Result.lean)

The ordinary body solver then checks operation restrictions. In the
scalar expression grammar, `infer_ground_iff` connects this solver to
source equations and operator demands. `return_iff` includes the
expected type from a return annotation. A numeric result can anchor
both literals in `1 + 2`. A Bool result leaves the operand domain of
`1 < 2` open. The theorem ends before constant evaluation.
[Scalar generation](../../proofs/lean/ViveProofs/Inference/Source.lean) ·
[Return statements](../../proofs/lean/ViveProofs/Inference/Returns.lean)

A call to a monomorphic helper shares one input type at each position
and one result type across all its occurrences. The declarative
`Bodies.Typed` judgment reads these types from a ground procedure
table alongside the lexical locals. It includes nested procedure
calls, scalar reads, literals, unary operators, arithmetic, bitwise
operators and ordered comparisons. Its argument rule requires the
same arity and checks each position against its formal type. Every
operand demand carries its source site and follows lexical order.

`Bodies.consistent` identifies successful generation with existence
of a source typing. `Bodies.principal` proves that resolving the free
classes of the returned store gives exactly all compatible source
typings, including their inputs, result and demands. `parameters`
characterizes each formal and result slot individually. A known type
is the one all source typings require. An undetermined slot permits
every choice before restriction checking. For instance, passing a
Boolean in a nested call fixes that input to Bool, and passing
another helper’s result connects it to that helper’s result slot.
`Bodies.infer_ground_iff` and `infer_ascribed_iff` include production
restriction checking and the final lookup.

This profile starts with a valid store of ordinary named types,
allocated lexical and procedure slots, and call heads that select a
declared procedure. Open formal inputs are supported in resource-free
environments. In environments declaring resources, each consulted
formal must already be determined to have a copyable type. The
closure theorems start with a fresh monomorphic constraint problem.
[Ground judgments](../../proofs/lean/ViveProofs/Inference/Bodies/Syntax.lean) ·
[Generation and closure](../../proofs/lean/ViveProofs/Inference/Bodies/Term.lean) ·
[Principal contracts](../../proofs/lean/ViveProofs/Inference/Bodies/Principal.lean) ·
[Positional consequences](../../proofs/lean/ViveProofs/Inference/Bodies/Consequences.lean)

The block judgment also tracks which names have been introduced in
the current lexical scope. A value binding relates its initializer to
the optional declared type, checks bindability and associates the name
with the resulting type. A new scope may shadow an outer name. A
second binding of the same name in one scope has no derivation.
Statements following a terminal return have no derivation either.

`Blocks.principal` relates the incoming and outgoing lexical contexts
to the same assignment of the production forest. `Blocks.locals`
characterizes a known or undetermined local by its type in all the
source derivations, including bindings introduced inside the block.
`Blocks.returned_alias` follows any chain of copied names and
intervening unrelated bindings back to an incoming variable whose
type is fixed by the function result. `returned_call` does the same
for a helper result first bound to a local. `block_iff` includes
constraint closure. `function_iff` includes the terminal-return
requirement of `Work.checkBody`. These results cover ordinary
bindings and value returns with a determined result contract and
an empty set of pending task observations.
[Block rules](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Syntax.lean) ·
[Block solutions](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Principal.lean) ·
[Alias inference](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Aliases.lean) ·
[Function body](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Body.lean)

`Group.Procedure` starts each procedure with an empty lexical
scope and the same procedure table. It pairs the original parameter
names with their ground input types, then checks the body against
the procedure’s result. `Group.Joint` requires this derivation for
every procedure, concatenating demands in declaration order.
`Group.principal` describes the actual `work.mapM infer` store by
these joint derivations. If the procedures have ready headers at
entry, `Group.order` proves that visiting the same procedures in
another order preserves success of generation and every inferred
parameter and result. The order theorem uses the same entering store.

`Group.solve_iff` characterizes successful generation followed by
the shared `solveConstraints` pass in a fresh problem. The joint
derivation must exist, every derivation must agree on the complete
list of demands, and the types must permit those operations.
`Group.solved` still gives the principal type of each shared
position after closure. `Group.accepted` obtains the corresponding
stage of an actual successful `solveGroup` after private discovery.
The profile assumes ordinary anchors, available contracts, ordered
parameter labels, and the block forms above. Its scope ends at the
first shared constraint closure, before specialization and emission.
[Procedure entry](../../proofs/lean/ViveProofs/Inference/Bodies/Group/Header.lean) ·
[Joint typing](../../proofs/lean/ViveProofs/Inference/Bodies/Group/Joint.lean) ·
[Traversal order](../../proofs/lean/ViveProofs/Inference/Bodies/Group/Order.lean) ·
[Shared closure](../../proofs/lean/ViveProofs/Inference/Bodies/Group/Solve.lean)

### From resolved declarations to principal positions

`Setup.Computes` follows the production pass from header registration
through private discovery, body inference and the first shared
constraint check. `Setup.actual` recovers these stages from a
successful `checkPrepared`. An address consists of a procedure name
and a zero-based parameter position, with its result immediately
after its parameters. `Setup.Environments` assigns a type to every
position of the planned signatures, respecting the declared and
inferred answers at entry. `Setup.alternatives` proves that these
source environments exhaust the assignments admitted by the store
after private discovery.

For a group with distinct names, ordinary types at entry, ready
contracts and the supported lexical forms, `Setup.computes_iff`
equates successful computation with legal headers and an admissible
joint source typing. A call requires a procedure head and copyable
inputs. `Setup.inferred_iff` obtains the initial answers from the
guarded source judgment with grounded projections. For fully
annotated declarations, `Setup.explicit_iff` uses their written
types directly. `Setup.inferred_position` characterizes the type
at every address after closure. The compiler knows that type exactly
when every joint typing gives the address that value.

`Setup.per_body` factors the decision by procedure. Some assignment
must type the entire group. Among all such assignments, each body
must have a fixed list of permitted requirements. Under the guarded
profile, `Setup.inferred_order` proves that permuting the resolved
declarations preserves successful computation and every positional
answer. This includes the fresh allocation and private discovery
on both sides of the permutation.
[Source profile](../../proofs/lean/ViveProofs/Inference/Bodies/Setup/Profile.lean) ·
[Source environments](../../proofs/lean/ViveProofs/Inference/Bodies/Setup/World.lean) ·
[Principal positions](../../proofs/lean/ViveProofs/Inference/Bodies/Setup/Principal.lean) ·
[Written signatures](../../proofs/lean/ViveProofs/Inference/Bodies/Setup/Explicit.lean) ·
[Permutation theorem](../../proofs/lean/ViveProofs/Inference/Bodies/Setup/Order.lean)

### The table returned by elaboration

A successful `checkPrepared` publishes a unique assignment of types
to the signature table in the ordinary profile. `Output.unique`
characterizes all worlds that meet the initial source contracts and
type every procedure. Such a world is exactly `Output.ofEnv out.types`,
which reads the ordered input types and the result from each actual
output signature. This equality includes inherited declarations.
The returned functions correspond in order to the original source
declarations and paths, with the same parameter labels. Each output
position has a type exactly when the joint source judgment forces
that type. `Output.Exact.body` gives a derivation of each returned
body with its own parameters, its emitted result and the returned
procedure table. The derivation's operand requirements are all
permitted by the input type declarations.

The proof establishes that the supported syntax generates zero
specialization requests. The instance queue therefore stops at
the input rows. Its subsequent emission and solver lookups preserve
all models of the closed store, including across path compression.
`Output.frontend` carries the signature and body result through
effect admission and ownership annotations for a successful
`Frontend.admit` on the ordinary path. Its profile is on the
linked units and the environment entering `checkPrepared`. The
success equivalence in `Setup.inferred_iff` ends at constraint
closure. Finalization also reads the local site types, evaluates
constants and applies the remaining program policies.
[Read-only solver operations](../../proofs/lean/ViveProofs/Inference/Bodies/Output/ReadOnly.lean) ·
[Specialization queue](../../proofs/lean/ViveProofs/Inference/Bodies/Output/Requests.lean) ·
[Emitted positions](../../proofs/lean/ViveProofs/Inference/Bodies/Output/Emitted.lean) ·
[Table uniqueness](../../proofs/lean/ViveProofs/Inference/Bodies/Output/Table.lean) ·
[Checked bodies](../../proofs/lean/ViveProofs/Inference/Bodies/Output/Body.lean) ·
[Frontend admission](../../proofs/lean/ViveProofs/Inference/Bodies/Output/Frontend.lean)

### Deriving private discovery from the ordinary body judgment

`Declarations.Joint` chooses types for the source signature positions,
requires the written annotations to hold, and types each body with
those signatures. In the shared grammar, calls have unambiguous
procedure heads. `Declarations.value` equates the lexical expression
typing, with its operand requests erased, to the type equations used
in private discovery. The block proof transports the lexical
freshness, annotation validity and terminal return of a derivation
to another family satisfying those equations. Given one joint
typing, `Declarations.models` identifies the entire solution set
of the private worklist's equations with the families from
`Declarations.Joint`.

`Declarations.discovery` characterizes each early answer as a written
annotation or an eligible omitted input or result shared by every
joint typing. `Declarations.conservative` proves that installing these
answers preserves all joint typings and their demands. Consequently
`Declarations.complete` obtains a successful shared solve and every
principal position from legal headers and an admissible source typing.
It derives the worklist's compatibility and recognition premises from
that typing. The source profile requires distinct names, shared syntax,
ordinary proposed types, copyable arguments and ready header policies.
Given a compatible typing in this profile, `Declarations.frontend`
identifies the table returned by a successful ordinary frontend using
only the written signatures and the lexical body judgment.
[Expression equivalence](../../proofs/lean/ViveProofs/Inference/Bodies/Declarations/Value.lean) ·
[Block transport](../../proofs/lean/ViveProofs/Inference/Bodies/Declarations/Block.lean) ·
[Joint families](../../proofs/lean/ViveProofs/Inference/Bodies/Declarations/Source.lean) ·
[Worklist model](../../proofs/lean/ViveProofs/Inference/Bodies/Declarations/Derivation.lean) ·
[Conservativity](../../proofs/lean/ViveProofs/Inference/Bodies/Declarations/Conservative.lean) ·
[Elaboration theorem](../../proofs/lean/ViveProofs/Inference/Bodies/Declarations/Inference.lean)

### A syntactic profile for ordinary procedure inference

`Checking.Profile` requires distinct procedure names, ordinary
written types (including Bool), and supported bodies whose calls
are unambiguous. Each called argument position must either name a
written nonresource type or belong to an environment free of
resource declarations. The statement forms are local bindings, value
returns, conditionals, while and count loops, and loop transfers. Expression forms are literals, booleans, locals,
negation, arithmetic, bitwise operators, ordered comparisons, scalar
equality, logical conjunction and disjunction, and nested procedures. Local annotations must resolve to ordinary types.
These conditions concern the declarations and the input environment.

`Checking.produced` derives a simultaneous typing from a successful
shared solve in this profile. It bounds every type introduced by
private discovery using the original annotations and Bool. The
bound also holds when a worklist equation conflicts. A successful
body check witnesses its contract at the point where the compiler
visits that body. This gives a joint typing and proves that the
solved positions satisfy the header policies. The group itself
therefore supplies the compatibility and readiness facts used in
the preceding results.

`Checking.decision` characterizes success through the first shared
constraint closure by three source conditions. The headers must
be legal. Positions fixed by all joint typings must satisfy the
header policies. A joint typing must exist with a fixed, permitted
list of operand requirements. This judgment includes all families
respecting the written annotations. `Checking.order` proves permutation invariance under the
same assumptions.

`Checking.restored` reaches a successful ordinary `Frontend.admit`
on a restored graph. Restoration and linking establish distinct
names. With ordinary written types and the supported syntax, the
parameter and result table returned by the frontend is the unique
table that types every declaration under its written annotations.
`Output.Exact.body` gives a typing of each actual returned body.
These results apply to every input environment meeting the syntax
and annotation profile. The header policy establishes eligibility
for each inferred position.
[Syntax profile](../../proofs/lean/ViveProofs/Inference/Bodies/Checking/Profile.lean) ·
[Worklist anchor provenance](../../proofs/lean/ViveProofs/Inference/Bodies/Checking/Initial.lean) ·
[Header availability](../../proofs/lean/ViveProofs/Inference/Bodies/Checking/Infer.lean) ·
[Joint derivation](../../proofs/lean/ViveProofs/Inference/Bodies/Checking/Models.lean) ·
[Decision and permutation](../../proofs/lean/ViveProofs/Inference/Bodies/Checking/Decision.lean) ·
[Frontend result](../../proofs/lean/ViveProofs/Inference/Bodies/Checking/Frontend.lean)

Logical conjunction and disjunction check both operands against one
fresh Boolean cell. `Predicates.logic_generates` proves the resulting
equations and ordered operand requirements, including the compiler's
check that the right operand preserves the pending observations.
Equality and inequality require both operands to have the same scalar
type and return Bool. `Predicates.nonhost` justifies selection of the
ordinary comparison path from the type profile. These operators can
occur within the expressions, calls and conditions in all the shared
solver and emitted signature theorems.
[Logical operands](../../proofs/lean/ViveProofs/Inference/Predicates/Logic.lean) ·
[Scalar comparison](../../proofs/lean/ViveProofs/Inference/Predicates/Equality.lean)

### Lexical control flow

Each conditional contributes the requirements of its Boolean test
and both arms. The arms begin with the enclosing bindings and a fresh
set of locally introduced names. They share their inferred equations
and restore the enclosing bindings for the continuation. A conditional
transfers control exactly when both arms do. `Blocks.Arms.branches_spec`
relates the compiler's general branch traversal to this conjunction
of terminal flags when all arms have empty task obligations.

Each while loop checks its condition against Bool. A count checks the
endpoint against a zero-based numeric domain and binds its index at
the endpoint type in the loop body. Both loops increase the transfer
depth while checking their body, restore it on exit, and allow the
enclosing block to continue. A transfer requires positive loop depth
and ends its block. These rules are part of `Blocks.Step`. Nested
blocks contribute their constraints to the same inference problem.
The worklist model, shared decision, permutation and unique table
theorems above include these forms at arbitrary nesting depths.
[Lexical and loop scopes](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Nested.lean) ·
[Branch joins](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Branches.lean) ·
[While](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/While.lean) ·
[Count](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Count.lean) ·
[Transfers](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Transfer.lean)

### Assignment in ordinary bodies

The lexical assignment rule requires an existing mutable binding.
It types the replacement expression at the destination's type,
adds the assignability requirement and keeps the current lexical
environment. A count index is immutable. `Blocks.Assign.statement`
proves that this rule describes the compiler's checks for lookup,
incoming values, inferred type and storage when the environment
has ordinary anchors and no declared records. The shared solver
and output theorems using `Setup.Profile` cover this form.
`Checking.replacing` also bounds the type of each worklist probe,
whether the destination is known or its equation is deferred.
The syntax-only decision in `Checking.decision` uses the grammar
without assignments.
[Replacement checks](../../proofs/lean/ViveProofs/Inference/Bodies/Blocks/Assign.lean) ·
[Worklist action](../../proofs/lean/ViveProofs/Inference/Discovery/Replacement/Actions.lean)

The deferred worklist keeps one set of replacement pairs per
procedure. `Replacements.script` shows that a lexical typing of a
body extends to a model of its probes and new pairs. Every model
of the resulting forest that satisfies the current procedure's
pairs gives a typing of that procedure. Rescanning clears exactly
that procedure's pairs. `Replacements.step` maintains the invariant
that each body is either scheduled or justified by its current
pairs. At exhaustion the trial propagates every scalar forced by
the union of the pairs and the forest.

`Replacements.report` proves every reported signature position
agrees with all joint typings under the written headers. Given
one joint typing, `Replacements.scalar_iff` also proves that the
worklist reports each common scalar position. This applies to
arbitrarily many writes and rescans, including nested scopes and
cycles between procedures. The worklist preserves the entire set
of solutions for the subsequent shared solve.

With assignments enabled in `Checking.SyntaxOnly`,
`Checking.restored` gives the exact emitted table and contract
policies for every successful ordinary frontend run in this
profile. `Replacements.decision` also proves the converse through
the first shared solve when resource view parameters in eligible
headers are annotated. `Replacements.order` then permits any permutation of
the worklist and gives the same types by name and position.
[Lexical scan](../../proofs/lean/ViveProofs/Inference/Bodies/Replacements/Control.lean) ·
[Rescan invariant](../../proofs/lean/ViveProofs/Inference/Bodies/Replacements/Round.lean) ·
[Worklist reports](../../proofs/lean/ViveProofs/Inference/Bodies/Replacements/Reports.lean) ·
[Decision](../../proofs/lean/ViveProofs/Inference/Bodies/Replacements/Decision.lean) ·
[Order](../../proofs/lean/ViveProofs/Inference/Bodies/Replacements/Order.lean)

### Deciding finalization in the models of the solved store

Elaboration queries the type of each recorded expression, binding
and signature slot before publishing a function. `Finalization.Chart`
reads those types and call targets from a ground assignment.
`Finalization.finish_model` proves the exact result of the compiler's
`finish` on any chosen model. Every queried slot must have the same
type in all solutions. The constant evaluator then consumes the
expression types in that model. This equivalence covers every
inferred row, including a rigid numeric scheme and its specialized
workers. Compression during a query preserves the set of models.

In a monomorphic procedure, `Finalization.agrees_with` characterizes
the possible emitted charts using two conditions. Every model must
yield the same chart, including types for unused parameters, and
the independent constant rules must admit it. These rules account
for the carrier of each literal, each stored value's domain and
each folded arithmetic operation. `Finalization.recorded` matches
the charts with the checked functions by position. The constant
model uses an ambient domain for rigid numeric schemes. With no
binder, its acceptance criterion is the same on every legal domain.

For units with no numeric schemes and the ordinary syntax profile,
`Finalization.program_iff` proves that `checkPrepared` succeeds
exactly when the shared solve succeeds and every inferred row
satisfies these conditions. The syntax establishes that the
instance queue is empty and all template policies hold. This
criterion reads the site cells produced during constraint generation.
[Ground row](../../proofs/lean/ViveProofs/Inference/Bodies/Finalization/Result.lean) ·
[Types and targets](../../proofs/lean/ViveProofs/Inference/Bodies/Finalization/Chart.lean) ·
[Constant conditions](../../proofs/lean/ViveProofs/Inference/Bodies/Finalization/Conditions.lean) ·
[Full elaboration](../../proofs/lean/ViveProofs/Inference/Bodies/Finalization/Program.lean)

### Lexical occurrence types

`Occurrences.Value` and `Arguments` describe the type and selected
callee at each expression site, the binding type at each local
reference and the stored-value markers on call arguments. The
marks compose in source order, including when two occurrences
share a key. `Occurrences.typed` produces the marks of every
lexical typing. `Value.agreement` proves they are uniquely
determined by the procedure contracts, the result type and the
ordered operand types. Control statements extend the same
occurrence relation through `Command` and `Script`.

`Occurrences.expression_marks` recovers the lexical typing and
its marks from the actual expression reader in every model.
`Occurrences.realization` extends each source typing to a model
of a successful read that records those exact marks and demands.
Both hold with an optional allocated context for the expected
type. They cover local names, literals, unary operators,
arithmetic, comparisons, Boolean logic and calls with recursively
typed arguments. The application proof accounts for the extra
local lookup that precedes an argument with an open formal type.
[Occurrence rules](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Syntax.lean) ·
[Determination](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Unique.lean) ·
[Expression correspondence](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Correspondence.lean)

### Full source decision for ordinary monomorphic procedures

`Occurrences.Rows.principal_iff` characterizes the signature table
actually returned by `checkPrepared` using the resolved source alone.
The source judgment first requires legal headers. Among all ground
tables extending the written annotations, exactly one table and one
ordered list of operand demands must type every procedure. The
private-input and result policies apply to that table, the operand
types must meet their restrictions, and each procedure's lexical
annotation must satisfy the constant rules. These conditions suffice
to construct a successful elaboration with the specified table.

The premise `Finalization.Profile` requires monomorphic units, distinct
procedure names, ordinary written types and the supported body grammar.
Call heads must select ordinary procedures with copyable formal slots.
A write requires a record-free input environment. For the converse
in the grammar with writes, private resource view parameters need
annotations.
`Rows.program_iff` and `Rows.check_iff` reach the multi-unit and
single-unit entry points after their type environment is constructed.

`Rows.reports` identifies every possible lexical annotation with a
model of the actual closure. Its derivation starts with the original
parameter tokens, including their locations. `Rows.checked` proves
that each emitted function corresponds in order to its declaration
and has precisely the types and call targets of the unique possible
source report. It includes the expression and local binding maps,
even when multiple lexical operations write the same site. The
forward theorem also covers unused public numeric schemes alongside
ordinary bodies. `Rows.restored` derives distinctness from restoration
and linking and carries the reports through effect and loan checks
to the returned ordinary frontend. `Rows.permutes` proves that
permuting the worklist preserves successful full elaboration,
the signature table and every source report by declaration.
[Statement correspondence](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Statements/Program.lean) ·
[Source report](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Rows/Source.lean) ·
[Model equivalence](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Rows/Reports.lean) ·
[Principal source criterion](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Rows/Principal.lean) ·
[Entry points](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Rows/Decision.lean) ·
[Restored frontend](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Rows/Frontend.lean) ·
[Permutation](../../proofs/lean/ViveProofs/Inference/Bodies/Occurrences/Rows/Order.lean)

### Numeric conversion operands

`Bodies.Conversions.infer_iff` characterizes the result of the complete
value reader and constraint solver for the ordinary expression grammar with
numeric conversions. A call head selects either a copyable monomorphic
procedure or a declared numeric target. Both kinds of call can occur at
arbitrary depth, including inside logical operands and procedure arguments.
`infer_ascribed_iff` includes a written result type. The initial context
has a valid ordinary solver state, allocated procedure slots and a fresh
body. Each procedure call shares its declaration's input and result types.

The independent lexical judgment `Value` records a pair of types for each
conversion, in evaluation order. In `N(e)` the expression has type `N`,
and the operand contributes its own type and a numeric requirement. An
operand with one type across **all** raw ground typings keeps that type.
At each remaining position `Selects` requires the operand type to equal
its conversion target. The reader succeeds precisely when this selected
family has a single result and demand list, and every demand is permitted.
`unique` shows that any selected typings agree on every converted operand.
`rejects` covers two differently targeted conversions whose shared input
varies across the raw typings.

`Records.interprets` connects the actual partial list of defaults to the
full source list. `Issued.alternatives` identifies the raw lexical hint
vectors with the images of the equality solver's models.
`Issued.extends_` realizes each selected source derivation in a model after
defaulting, retaining the assignment to the initial cells.

### Resolving conversion operands across callable bodies

`Bodies.Conversions.Groups.checkPrepared_table` identifies the actual
returned signature table with the unique selected lexical typing of
the entire monomorphic group. `frontend` carries the result through
ordinary graph admission and the effect and ownership passes.
The language includes local annotations, scalar replacements in a
record-free environment, both branch arms, loops, count indices,
transfers, returns, shared calls and conversions. `Scripts.block_iff`
and `Scripts.body_iff` give the isolated block and complete body rules.

`Groups.Joint` types all bodies in the same procedure table. Each
body starts with its own parameter names, and the group concatenates
its restrictions and its conversion suggestions. The first family
includes every joint typing consistent with the entry contracts.
`Groups.before` collects the positions determined across that family.
They satisfy the contract policies enforced before defaulting, including
copyability of omitted results. `Groups.after` collects
the positions determined across the selected family, where each
previously open conversion operand has its target type.
`raw_positions` and `final_positions` prove the respective lookup
equivalences at the actual compiler states. The first role can be
visible when an explicitly typed function returns `Tiny(x)`. A wider
caller fixes `x` before defaulting. When `x` is open at the end of
the shared constraints, the conversion selects `Tiny`.

`Groups.Supported` uses an explicit written signature table or a
recognized lexical private-discovery judgment, distinct work keys,
ordinary types for the inherited answers and the stated source grammar.
`decision` additionally assumes the header policies hold at group
entry. It gives an equivalence for the actual preparation, private
discovery and first shared solve. `disagreement` proves rejection for
competing targets on a shared unresolved operand, including across
procedures. A successful `checkPrepared` supplies the policies through
its actual header checks. The table theorem describes the returned
signatures, their parameter names and positions, and all inherited
signatures. It applies to a successful emission.

### Private discovery and conversion defaults from the same lexical typings

`Bodies.Conversions.DiscoveryRules.restored` gives a source criterion
for the emitted signatures of monomorphic declarations. Its premise
after graph restoration and ordinary frontend admission is a lexical
grammar with ordinary written types. Each head denotes an unambiguous
copyable procedure or a numeric domain, and assignment uses the
record-free profile. `checkPrepared_table` and `checkProgram_table`
take distinct declaration keys as a premise. The theorem identifies
the unique **selected** signature table and proves that the **raw**
table of required positions satisfies each early header policy.

The raw family types the complete bodies under just their written
and imported contracts. `scalar_iff` proves that, for a nonempty raw
family, the prepass reports a scalar exactly when that type is shared
by every raw typing. The worklist includes revisited assignment pairs,
their local aliases and cyclic calls. `conservative` proves that its
installed facts leave the raw family, possible conversion operands,
selected family and requirement checks intact. The source rule for
an inferred result requires it and every input passed by value to
have known copyable types before conversion defaults. An explicit result permits
otherwise open scalar inputs to learn their conversion targets at
the later stage.

`DiscoveryRules.decision` proves the equivalence for the actual
preparation, private discovery and first shared solve from this single
source family. The reverse direction additionally requires
annotations on read-only resource view parameters. `shared_position` characterizes both
known and open positions after solving. `disagreement` proves rejection
of incompatible conversion contexts on a common open operand across
the lexical bodies. The private worklist proof is shared with the
ordinary procedure language through its specialization at empty
conversion targets. The statement-body grammar and contract policy
are identical in the two formulations.

### Declaration order with competing conversion contexts

`Bodies.Conversions.Permutation.reorders` proves that permuting the
monomorphic worklist preserves successful preparation and shared
solving, with the same optional type at **every** parameter and
result position. `decision` gives the two-way success criterion.
The premises are those of `DiscoveryRules.decision`. `tables`
identifies the signature tables from successful publications over
the same declaration set and input schema.

The number of suggestions and requirements in each procedure is
fixed by its lexical syntax. `individual` splits a joint vector at
the boundary of a body. The possible operand types at each local
position come from precisely the worlds that can type every body.
`selected` rewrites the global default rule as a conjunction of these
per-body rules. `per_body` then factors the final permission check
into one uniquely permitted demand list per procedure. The raw
worlds, local selection rule and selected worlds all depend only
on membership of the declarations, so moving a conversion to a
different worklist position keeps its operand's choice.

### Complete lexical decision with numeric conversions

`Bodies.Conversions.Annotations.principal_iff` characterizes the
signature table returned by full monomorphic `checkPrepared`. The
compiler returns a given table precisely when the written headers
are legal, the positions determined in the **raw** family satisfy
the early contract policy, and selecting the conversion defaults
leaves that table and one permitted demand list. Each procedure's
lexical report must also satisfy its constant checks. These are
conditions on the resolved declarations and their typings. The
theorem uses the ordinary syntax profile of `DiscoveryRules`
and annotated read-only resource view parameters.
`program_iff` and `check_iff` additionally start with a successful
construction of the ordinary type environment.

`Annotations.restored` identifies the unique selected table after
ordinary graph admission, together with every site's actual type
and call target and every binding's type. This includes the nominal
target of each conversion, the operand's own type, the stored-value
markers used for constant checks and the parameter labels. The
solver's partial default list has been accounted for by the global
selection rule. `reports` proves a two-way correspondence between
possible source reports for each declaration and the reports read
from all models of the solved store. The report for a returned
function is the unique member of that family. `permutes` proves
that every permutation of the monomorphic declarations preserves
full success and the complete chart at each corresponding source
declaration, including its expression, binding, and signature types.

For both ordinary calls and numeric conversions, one occurrence
judgment records the lookup of the appropriate nominal target.
`Occurrences.Rows.Rules` relates families of source reports to
publication. The ordinary and conversion-aware body checkers share
the proof of occurrence collection and the decision for each
constant-admissible chart.

### Intervals admitted by a numeric package definition

`Bodies.Rigid.checkScheme_iff` characterizes `Elaboration.checkScheme`
for a single public definition with a valid numeric package header and a
body in `Rigid.Profile`. Preparation assigns the written type to every
parameter and the result. The numeric positions share one rigid nominal
type, and the fixed positions retain their declared types. The lexical
body judgment uses that single signature and begins with empty locals.
It gathers every operand demand and conversion suggestion. Applying the
suggestions that are active across the possible typings must leave exactly
one demand list and one report of site types, call targets, local types,
stored values and signature. Some legal interval must permit all those
demands and the constant evaluations at the reported sites.

`Rigid.checked` proves that for one principal report and every legal
interval, the returned requirement admits the interval exactly when this
source judgment does. `Rigid.Judgment.unique` identifies the reports
across different admissible intervals. `Rigid.archive_domains` applies
the same criterion to the definition recovered by `Interface.fromApi`.
`Rigid.archive_replacement` identifies numeric requirement implication
with inclusion between the two sets of legal numeric domains accepted by
the source. A domain is either a declared interval or a built-in integer.
For example, `u8` permits wrapping. A nominal `domain Byte = u8` checks
its interval on a word carrier.

The body profile uses `Blocks.Forms` on the rigid substitution. Calls
select the binder conversion, and local annotations satisfy
`Blocks.OrdinaryNote`. Expressions cover names, literals, Boolean
terms, the `NumericOperator` arithmetic, order and bitwise operations,
logical and equality predicates, and conversions. Statements cover
bindings, replacement, returns, branches, loops, counts and transfers.
The separate `Package.Intervals` correspondence over solved annotations
and operation constraints covers the broader package expression syntax.

### Record constructors and projections in ordinary expressions

`Bodies.Records.Typed` specifies record constructors and field reads
together with ordinary procedure calls and scalar expressions. A
constructor checks one actual for each member in declaration order.
A field lookup follows the receiver's nominal type, including paths
rooted at a parameter, a local alias, a constructor or a procedure
result. `Records.infer_ground_iff` and `infer_ascribed_iff` give
the exact principal-typing criterion for the production expression
reader and solver. The criterion requires a unique result type and
list of permitted operand demands.

The entering scope and procedure table agree across models, the
available call heads select ordinary procedures or records, and
the field types are ordinary nominal types. The layout excludes
host declarations and resident projections. The grammar requires
a grounded receiver for each field. `Grounded.unique` proves that
the lexical receiver types agree, and `known_result` shows that
the solver already knows that exact type when it looks up the
field. Thus an absent member or an incompatible nominal context
makes the production read fail.

### Private record parameters and local aliases

`Records.computes_guarded` composes private-input discovery with
the lexical decision for a group of procedures. Discovery uses
`Headers.Guarded.Covered`, which supplies the guarded equations,
their compatibility and the determination of each projection
receiver. The position answer consists of the written types and
the eligible types common to all ground discovery typings.
`Records.Total.fixed` derives agreement of the whole entering
procedure table when these answers cover every signature position.

For the record profile, legal headers and one permitted principal
demand list for the joint lexical judgment characterize success
through preparation, private-input installation and ordinary body
solving. `Records.computes_iff` accepts any proof of the position
answers, so it also applies to explicitly typed constructors when
using the corresponding header proof. The body profile uses
straight-line bindings and returns. Each local has either an
annotation or a grounded initializer. Aliases can carry complete
records through a chain of bindings. Calls use ordered positional
contracts, and field reads follow the current lexical scope.
`Records.Source` also requires distinct procedure names, ordinary
slot answers, and satisfaction of the header policies. This
decision ends before constant folding, publication and lowering.

### Written public signatures

`Persistence.Written.checkPrepared_row` covers each emitted
function under a distinct source name outside the instance
namespace. Its parameter labels and every explicitly written
parameter type agree with the resolved declaration. The result
agrees whenever the declaration supplies its own result or the
environment supplies one. This applies independently at each
position, including in declarations with other omitted types.
It covers all bodies accepted by the compiler.

For fully annotated signatures, `Written.Matches.exact` gives
the entire ordered parameter and result contract. It uses the
resolved mode for each input, including mutable byte views.
`Written.restored` establishes the position facts for every
linked declaration and every emitted row of that name in an
ordinary restored graph. `Written.Registry.header` equates the
resulting table entry with the resolved written header.
For an inferred private result, `Written.Registry.inferredAccess`
proves that the published result is copyable and each access input
keeps its label. A written type determines the published nominal type.
An omitted type requires a retained view with the exact finalizer.
[Positional types](../../proofs/lean/ViveProofs/Inference/Persistence/Written/Contract.lean) ·
[Restored declarations](../../proofs/lean/ViveProofs/Inference/Persistence/Written.lean)

## Solver theorems

The [equality engine](../../core/Vive/Surface/Elaboration/Unification.lean)
maintains finite paths to roots. Lean checks termination of its recursive
lookups using this invariant. The proof is erased during compilation.
The solver uses union by rank, path compression and shared cells for
known types. When private discovery only reads a type, it leaves the
shared forest intact. `Forest.readType_of_path` proves this lookup
returns the type at the same root as a compressing lookup.

| Result | What it establishes |
| --- | --- |
| [`Unification.Represents.principal`, `equations_complete`](../../core/Vive/Surface/Elaboration/UnificationProof.lean) | The final classes represent every satisfying assignment. A finite sequence of equations over allocated variables succeeds exactly when a solution exists. |
| [`known_iff`, `History.represents`](../../core/Vive/Surface/Elaboration/Inference.lean) | A reported type is forced by all solutions. These facts compose from an empty store across allocations, equations, lookups and successive checks. |
| [`Unification.learn_correct`](../../core/Vive/Surface/Elaboration/UnificationProof.lean) | One private-input transfer adds exactly a compatible equality. If no assignment can satisfy it, discovery keeps the previous assignments and issues no wakeup. |
| [`Calls.selected_iff`](../../core/Vive/Surface/Elaboration/Calls.lean) | The selector in both discovery and checking chooses exactly the first applicable call head for the context supplied. |
| [`Calls.slot_exact`, `Calls.instanceArgument_iff`](../../core/Vive/Surface/Elaboration/Inference.lean) | Fixed positions keep their types. Specialization reads a numeric argument only when every solution agrees on the binder. |
| [`Defaults.solve_correct`](../../core/Vive/Surface/Elaboration/DefaultsProof.lean) | Only hints for previously undetermined operands become equations. |
| [`inference_iff`, `solveConstraints_possible`](../../core/Vive/Surface/Elaboration/Inference.lean) | Joint success for a legal numeric domain is equivalent to the decision rule above. For a rigid numeric binder the accumulated requirements describe exactly the permitted domains. |
| [`NumericRequirements`](../../core/Vive/Surface/Elaboration/NumericProof.lean) | Negation, counted loops, packed lanes, operand literals and stored constants constrain the bounds. Wrapping requires a built-in integer or a full unsigned word. The possibility test detects whether any legal domain remains. |

These results require allocated indices, a well-formed starting store and
normalized numeric requirements. The empty store and initial requirements
satisfy those conditions. The proved operations preserve them.

## Which functions need spawn authority?

Follow the calls from a function until you reach a task scope, a declaration
annotated `!{spawn}` or an imported signature with that effect. A function
needs spawn authority exactly when such a path exists in the checked graph.
Two mutually recursive helpers therefore have the same requirement. A cycle
with no path to a spawn requirement needs none. Only private functions with
an omitted annotation can acquire the effect by inference. A public function
that needs spawn authority must declare `!{spawn}`. [S-EFFECT-001](../spec/SPEC.md#s-effect-001)

[`inferred`](../../proofs/lean/ViveProofs/Effects/Spawn.lean) proves that the
worklist terminates with exactly these names. [`check_eq`](../../proofs/lean/ViveProofs/Effects/Bounds.lean)
identifies the first declaration violating its bound, in declaration order.
On success, [`functions` and `signature`](../../proofs/lean/ViveProofs/Effects/Results.lean)
give the exact requirement in the returned bodies and signature table.
[`Visibility.public_iff`](../../proofs/lean/ViveProofs/Effects/Visibility.lean)
identifies the linker's public names from the declarations of every module.
[`public_bound`](../../proofs/lean/ViveProofs/Effects/Frontend.lean) follows
each originally public function through projection expansion and admission.
It can become a private worker in the linked graph. Its resolved declaration
still has to carry the authority that its checked body needs.

For a uniquely named, non-template procedure in the input graph,
ordinary admission yields a checked function at its original path
and declaration site. `Link.publish` identifies its exact linked
name and preserves lexical scopes. For a public or annotated body,
`Published.tokens` shows that its reported effects equal the names
of the original annotation tokens for every accepted annotation form.
`Published.forwarded` follows a public alias to its terminal bound.
A terminal getter generated from a projection has an empty mask.
[Declaration provenance](../../proofs/lean/ViveProofs/Effects/Link.lean) ·
[Reported effects](../../proofs/lean/ViveProofs/Effects/Publication.lean)

Restoration supplies distinct module names, and the module reader
checks each procedure name and grouped getter claim. The linker can
recover a lexical procedure and its declaring module from their
canonical name. `restored_graph_names` combines these facts for every
captured module, including units with frame companions. In the ordinary
frontend, `GraphNames.effects` gives
the exact token mask of each bound procedure. `GraphNames.scope` requires
the singleton `spawn` mask on a public task parent. `graph_parent`
establishes its emitted return type using the same graph certificate.
[Captured module names](../../proofs/lean/ViveProofs/Effects/Link/Graph.lean)

`restored_distinct` proves that all returned function names are unique
after capture restoration and frontend admission. Projection expansion
emits each claimed name in order. Qualification distinguishes same-named
declarations in different modules, and specialization assigns distinct
keys to the generated instances. `restored_index` identifies the exact
worker-table entry of a published procedure. For each reachable helper
with a non-template statement body, `restored_helper` establishes the
access policy and absence of nested scopes on the authored body.
`SourcePolicy.same_store` identifies the original edit parameter used by
any two stores in that body.
[Name uniqueness](../../proofs/lean/ViveProofs/Effects/Link/Identity.lean) ·
[Worker identity](../../proofs/lean/ViveProofs/Scheduling/Workers/Identity.lean)

`frontend_annotation` traces the bound of every emitted function to a
located annotation in the original graph or a generated getter’s omitted
bound. This includes linked forwarders and specialized numeric workers.
For a restored graph, `restored_signature` identifies the entry in the
returned type environment with the exact parameters, modes, result and
effects of its checked function. `restored_authority` proves that the
entry reports `spawn` exactly when its procedure needs the grant.
[Annotation origin](../../proofs/lean/ViveProofs/Effects/Link/Provenance.lean) ·
[Published signatures](../../proofs/lean/ViveProofs/Effects/Link/Signatures.lean)

The public API distinguishes an omitted declaration bound from an
explicitly empty one. `Api.definition_iff` identifies the functions
in the returned JSON by the actual entry or bulk selection rule.
`Api.effect_field` follows a selected row into the semantic contract
supplied to `apiFingerprint` and into the returned JSON document.
The two contain the same function object. Its `effects` lookup returns
the ordered token names for an explicit bound and is absent for an
omitted bound. The returned fingerprint equals `apiFingerprint`
applied to that contract. This uses a proof of key lookup after the
actual JSON object's red-black tree rotations and field insertions.
[Public API](../../proofs/lean/ViveProofs/Effects/Api/Report.lean) ·
[Object lookup](../../proofs/lean/ViveProofs/Json/Object.lean)

For a restored graph admitted by the ordinary frontend,
`Api.public_selected` derives selection of every public concrete root
procedure for a bulk query or a query for its authored name.
`Link.restored_root` identifies that name’s checked key, and
`Link.restored_separate` proves a numeric scheme cannot hide the
procedure. On a successful driver query, `Api.authored_field` gives
the original bound at the nested field `functions[name].effects`.
`Api.public_field` also handles a forwarding declaration, tracing the
field to a terminal bound in the original graph.
[Source-to-API proof](../../proofs/lean/ViveProofs/Effects/Api/Frontend.lean)

The query reads a specific part of the checked program.
`Api.Edits.named` proves that two requests for the same entry
produce identical semantic contracts and returned APIs, including
the fingerprint, when their selected headers agree. The header
contains typed parameters and result, access modes, resident
parent indices and the optional ordered effect names. The queries
share a module name, provider, byte-view profile, type declarations,
layouts and ownership classification. Checked bodies, call lists,
source positions, unrelated loans and the other procedures may
all vary. `Edits.preserve` applies to any selection with matching
ordered headers and scheme declarations, including bulk queries
with the same public type set. For a named query whose surrounding
signature matches, `Edits.identical_iff` proves that the contract
and returned JSON are each identical exactly when the two bounds
agree. It recovers the optional grant by decoding the nested field.
[Query identity](../../proofs/lean/ViveProofs/Effects/Api/Edits/Preserve.lean) ·
[Grant identity](../../proofs/lean/ViveProofs/Effects/Api/Edits/Bound.lean) ·
[Header fields](../../proofs/lean/ViveProofs/Effects/Api/Edits/Header.lean)

`Edits.Outline.graph_request` covers the native authoring query using
the caller’s entry text and the actual graph loader. `parse_request`
covers a single parse. Each statement function has a unique outline
row under its authored name. The row’s body tokens delimit the source
from the statement block’s opening brace through its closing brace,
including all intervening Unicode text and comments. `Cut.selected`
and `Cut.replaced` identify the exact source interval under the
editor’s line and column formula. `Cut.retained` places the full
effect annotation before that interval, including the closing brace
of `!{}` or `!{spawn}`. The interval proof models Python’s half-open
slicing of the decoded text.
[Request and response](../../proofs/lean/ViveProofs/Effects/Api/Edits/Outline/Query.lean) ·
[Source interval](../../proofs/lean/ViveProofs/Effects/Api/Edits/Outline/Cut.lean) ·
[Parser positions](../../proofs/lean/ViveProofs/Parser/Declarations/BodyRange.lean)

`Edits.fragment_read` identifies the editor’s validation and every syntax
diagnostic with ordinary lexing followed by the one-block parser.
`Edits.fragment_shape` characterizes acceptance by the braced statement
grammar, an immediately following end token and the exact classification
of the final lexical span. `Boundary.dangling` identifies
a trailing `//` comment without a final newline, and `Scan.separate`
proves a newline resumes scanning at the suffix after that comment.
The Python and language-server tests exercise the actual splice with
another public function on the same line.
[Fragment validation](../../proofs/lean/ViveProofs/Effects/Api/Edits/Fragment.lean) ·
[Lexical boundary](../../proofs/lean/ViveProofs/Grammar/Lexer/Boundary.lean)

`Edits.Changes.named_query` applies directly to body edits in
the parsed source. Its `Edit` relation compares module names,
imports and declarations by position. It reads each name,
visibility, nominal schema and written callable header, including
the binding labels and target of a forwarder. Statement lists
and token locations can differ arbitrarily. `Headings.body`
establishes the declaration relation for any two statement bodies
under a common header. After successful provider-free ordinary
admission on both sides, every original concrete public entry
returns exactly the same named API with its fingerprint.
[Statement edits](../../proofs/lean/ViveProofs/Effects/Api/Edits/Changes/Headers.lean) ·
[Query preservation](../../proofs/lean/ViveProofs/Effects/Api/Edits/Changes/Query.lean)

For provider-free ordinary graphs of any size,
`Edits.graph_query` derives named API identity from the original
declarations. The builds share a root name and the ordered value
schemas interpreted in each unit’s lexical namespace, including
framed results. The selected public concrete procedure has the
same explicit, resolved signature and optional annotation. This
covers direct procedures in graphs with imports, public record
types and other forwarding declarations. The projection reads
member names and import bindings to qualify each nominal type
and resource finalizer. It also handles a built-in spelling
shadowed by a declared name. `Directory.linked` proves that the
resulting inventory is exactly what enters type inference, even
after the linker materializes a chain of aliases. Successful
provider-free admission excludes projection groups because each
parsed group has a member that requires a provider.
[Graph query](../../proofs/lean/ViveProofs/Effects/Api/Edits/Graph.lean) ·
[Lexical bindings](../../proofs/lean/ViveProofs/Effects/Link/Directory/Owner.lean) ·
[Linked type inventory](../../proofs/lean/ViveProofs/Effects/Link/Directory/Inventory.lean) ·
[Projection groups](../../proofs/lean/ViveProofs/Effects/Api/Edits/Projections.lean)

`Routes.preserved` derives the same identity for the query of
a forwarded name. Each step on the source route has an immediate
target and the labels bound in the forwarding declaration. The
caller sees the target’s result and optional effect names, and
its parameters are the ordered residual list after removing
those labels. `Routes.required` derives a finite route with
a complete signature from successful provider-free admission of
a public concrete root. `Walk.unique` proves the signature is unique. Every public parameter has an explicit
type. For a missing result, the registration pass would leave
that key vacant and the public header check would fail. Two
accepted graphs with the same root and nominal catalogue can
therefore vary outside the selected route while preserving the
full API and fingerprint. `Routes.paired` also allows different
routes when their resulting signatures agree.
[Forwarded query](../../proofs/lean/ViveProofs/Effects/Api/Edits/Routes/Compare.lean) ·
[Source routes](../../proofs/lean/ViveProofs/Effects/Api/Edits/Routes/Walk.lean) ·
[Bound parameters](../../proofs/lean/ViveProofs/Effects/Api/Edits/Routes/Arguments.lean) ·
[Public annotations](../../proofs/lean/ViveProofs/Effects/Api/Edits/Explicit.lean)

On the direct linking path, `Edits.source_query` compares the
original unqualified declarations. `Edits.input_query` compares
linked input declarations before inference, including the
materialized signatures of aliases. `Declarations.environment`
derives all the value tables and layouts from this projection.
`Written.claimed` supplies the selected parameter types and result
through the actual inference and effect passes.
[Direct source query](../../proofs/lean/ViveProofs/Effects/Api/Edits/Query.lean) ·
[Linked input query](../../proofs/lean/ViveProofs/Effects/Api/Edits/Inputs.lean) ·
[Value declarations](../../proofs/lean/ViveProofs/Effects/Environment/Declarations/Tables.lean) ·
[Selected signature](../../proofs/lean/ViveProofs/Effects/Api/Edits/Inspected.lean)

`Package.Allocation.member` proves that every successful shared
procedure ABI has distinct formal labels in input-group order
followed by its fresh output slots. `takes_first` proves that
each nonempty parameter group keeps its authored first label
when parameter names are distinct and the modes have matching
arity. Secondary words and return slots select the first free
numbered spelling on a collision. Split exits reuse a logical
output at its nominal type. `reuse_iff` describes when a lane
owned by a different output is available on an alternate exit.
Such reuse can leave a logical group at noncontiguous positions.
`placed_all` proves that rebinding both word constraints and
their enclosing tags to the actual formal indices is equivalent
to checking the gathered logical group, given in-bounds indices.
[Physical names](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Outputs.lean) ·
[Parameter labels](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Primary.lean) ·
[Shared positions](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Positions.lean)

For ordinary programs, `Representation.source_program` derives
positive word widths from the actual filesystem load, parsed
nonempty declarations, and well-founded field dependencies.
`Contracts.carrier_bounds` then proves that each check has the
requested edge, representable interval endpoints, and a position
inside the carrier. Its enclosing tags occur in strictly
increasing order before that position. `Allocation.placed_checked`
uses those facts to prove structural acceptance on the gathered
words whenever the output has the declared carrier width.
[Source widths](../../proofs/lean/ViveProofs/Surface/Layout/Representation/Positive.lean) ·
[Contract bounds](../../proofs/lean/ViveProofs/Surface/Layout/Contracts/Bounds.lean) ·
[Physical checks](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Checked.lean)

For a member whose exits have the parser’s name coverage,
`Allocation.member_packet` describes the exact assembled header.
Entry checks start at successive carrier widths. A resident loan
uses the provider contract, an ordinary result starts after the
inputs, and a split result supplies both constructor projections,
their live names, and separate checks. Each projected lane points
to a formal with its assigned name and declared carrier.
`Packet.position` bounds every check and guard by the final
frame size given a complete source layout. `Packet.registered`
equates Core’s validation predicate on the corresponding
registered contract with the structural check for the selected
entry or exit, including noncontiguous result groups.
[Frame and registry](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Packet.lean) ·
[Split projections](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Branch.lean) ·
[Payload checks](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Payload.lean) ·
[Parameter offsets](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Entry.lean)

`Allocation.Exits.input_packets` derives the packet certificate
for every public member in the checked scope from successful
`inputFiles` and `prepare`, when dependency interfaces come from
a chain of source builds. The parser accepts either an absent
exit annotation or two distinct roles, each with a distinct live
list covering its constructor payload. Forwarded headers use the
ordinary return convention. `Exits.roundtrip` identifies each
role’s ordered live list, constructor, and ordered payload in
the split archive branch. The null branch emits no exits. The
coverage proof holds across both branches, including reloading
and republication by another package.
[Parser](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Exits/Syntax.lean) ·
[Exit codec](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Exits/Codec.lean) ·
[Physical member origin](../../proofs/lean/ViveProofs/Effects/Package/Allocation/Exits/Origin.lean)

`Layout.Contracts.checks_iff` connects the package ABI’s actual
range-list producer to the consumer’s `WordContract.accepts` on
the supplied words. On an environment with a certified layout,
all the generated tests accept exactly the structural check for
the requested type. `under` includes arbitrary enclosing tag
guards. `selected_iff` proves a present tag selects one arm of
a nonempty table with representable ordinals, with recursive
checks for its payload and zero in every padding slot.
`number_iff` identifies a present word with a mathematical
integer in the written interval modulo 2⁶⁴, for ordered endpoints
between −2⁶⁴ (inclusive) and 2⁶⁴ (exclusive). A full unsigned
domain emits no comparison. Nominal provider carriers go through
their separate contracts. `generated` and `unique` identify the
precise metadata list in field and arm order, and
`Certified.nesting` proves the producer’s recursive descent
through fields and built-in results is well-founded.
[Consumer checks](../../proofs/lean/ViveProofs/Surface/Layout/Contracts/Typed.lean) ·
[Tag selection](../../proofs/lean/ViveProofs/Surface/Layout/Contracts/Selection.lean) ·
[Numeric intervals](../../proofs/lean/ViveProofs/Surface/Layout/Contracts/Numbers.lean) ·
[Range producer](../../proofs/lean/ViveProofs/Surface/Layout/Contracts/Production.lean)

`Layout.Positions.record_at` and `arm_at` locate every field and
variant at its declaration index. A record starts at offset zero.
Each variant’s tag occupies word zero, and its fields start at
offset one. Field offsets add the widths of preceding fields,
their intervals are disjoint, and every arm fits its carrier.
`record_value` and `alternative_value` follow the constructor’s
actual evaluations and build state in source order. Given the
declared widths for those argument vectors, `record_encoded`
and `alternative_encoded` prove the returned operands contain
the entire payload and the variant’s declaration ordinal,
followed by zero in each unused word. `projection` proves the
registered record field selects its original operand vector.
The constructor and projection results describe lowering before
the emitted Core program executes.
[Field positions](../../proofs/lean/ViveProofs/Surface/Layout/Positions/Fields.lean) ·
[Arm ordinals](../../proofs/lean/ViveProofs/Surface/Layout/Positions/Arms.lean) ·
[Constructors](../../proofs/lean/ViveProofs/Surface/Layout/Positions/Constructors.lean) ·
[Projection](../../proofs/lean/ViveProofs/Surface/Layout/Positions/Projection.lean)

`Layout.Representation.program` certifies the type table returned by
the filesystem program loader for the ordinary procedure frontend.
`loaded` allows supplied file overlays, and `restored` covers replay
of a captured graph. In each case, `Certified.equations` and
`Certified.unique` identify the table as the unique solution of
the layout equations on the declarations. `Certified.product`
adds the field owner counts. If that sum is zero, the product’s
word count is the sum of its field widths. An owning product uses
one physical carrier. `Certified.variant` gives one word for the
tag plus the largest arm width, the maximum number of owners in
any arm, and whether a payload contains a record. `Certified.result`
gives the corresponding equations for the built-in `Result` type.
The name derivation ensures aggregate keys are distinct from
resource keys.
[Program loader](../../proofs/lean/ViveProofs/Surface/Layout/Representation/Frontend.lean) ·
[Layout equations](../../proofs/lean/ViveProofs/Surface/Layout/Representation/Metrics.lean) ·
[Uniqueness](../../proofs/lean/ViveProofs/Surface/Layout/Representation/Installed.lean)

`Layout.Order.acyclic_iff` specifies the layout pass for distinct
record and sum names. It accepts exactly when every field or payload
leaf has a legal type and there is no by-value path from any name
back to itself. `finite_walk` proves termination, `Closure.visited`
identifies exactly the well-founded nodes reached even when other
types form a cycle, and `refused_iff` identifies the first invalid
leaf or the first unresolved name leading to a cycle. On success,
`ordered` gives an actual queue trace that visits every declared
aggregate exactly once after its dependencies. `restored_ordered`
derives distinct names from the source parser and linker for a
restored ordinary frontend, including provider-backed programs.
[Acceptance and cycles](../../proofs/lean/ViveProofs/Surface/Layout/Order/Cycles.lean) ·
[Diagnostics](../../proofs/lean/ViveProofs/Surface/Layout/Order/Refusal.lean) ·
[Source name derivation](../../proofs/lean/ViveProofs/Surface/Layout/Order/Declarations.lean)

`Layout.Order.frontend_cache` proves that the procedure frontend’s
checked type environment contains exactly the layout table obtained
by rerunning the production dependency traversal on its retained
declarations. `pipeline_cache` includes arbitrary provider and
import tables. `index_model` counts every occurrence of a child in
the forward and reverse dependency lists, and `layout_iff`
characterizes success by a finite sequence of queue visits. The
cache domain is exactly the set of record and sum names, even
those unused by any procedure. `Constructed.width` consequently
gives the word count of every type in the checked environment
from its stored layouts.
[Frontend cache](../../proofs/lean/ViveProofs/Surface/Layout/Order/Frontend.lean) ·
[Dependency index](../../proofs/lean/ViveProofs/Surface/Layout/Order/Index.lean) ·
[Queue traversal](../../proofs/lean/ViveProofs/Surface/Layout/Order/Walk.lean)

The type layout in that contract uses the production word count.
`Layout.measure_iff` characterizes this recursive read by a finite
derivation. A cached layout supplies its stored width. Expanding
a product adds its field widths, and expanding an alternative
reserves its tag and the largest payload. `Layout.finite_iff`
equates a successful read with well-founded field expansion at the
queried type. With all aggregate names cached, `Complete.width`
reduces every width to the stored sizes and the tags of nested
results. `Edits.Shapes.positions` derives equal native field
offsets and widths from the declared type tables and layouts.
[Word counts](../../proofs/lean/ViveProofs/Surface/Layout/Reader.lean) ·
[Finite expansion](../../proofs/lean/ViveProofs/Surface/Layout/Finite.lean) ·
[Cached sizes](../../proofs/lean/ViveProofs/Surface/Layout/Cached.lean)

The located group token also survives linking. At its original
enclosing statement index, `source_location` gives the same enclosing
site and group, with the scope body transformed by the exact module
resolver. `Location.scopes` identifies every emitted scope with an
original one. `source_workers` applies the checked worker policy
at that location. [Body renaming](../../proofs/lean/ViveProofs/Effects/Link/Bodies.lean) ·
[Scope locations](../../proofs/lean/ViveProofs/Scheduling/Workers/Location.lean)

For each scope in a captured procedure, `restored_workers` derives the
launch plan directly from its authored statements. The linked plan has
the same child order, optional foreground binder, exact argument arrays
and mutable partition. Each call at its authored site selects a checked
target whose transitive helpers satisfy the worker policy. In a readonly
scope, the original arguments meet the shared-root rule. The continuation
obeys its scope’s read and write policy, and `authored_control` applies
the parent’s setup and subsequent access modes to the original statements.
These results cover non-template statement bodies in ordinary frontend admission.
[Source workers](../../proofs/lean/ViveProofs/Scheduling/Workers/Source.lean) ·
[Plan correspondence](../../proofs/lean/ViveProofs/Scheduling/Workers/Source/Plan.lean)

A forwarding declaration such as `pub run = lib.work();` inherits the
target's result and effect annotation. [`Forward.collect_iff`](../../proofs/lean/ViveProofs/Effects/Memo.lean)
proves the linker resolves all requests exactly when each has a finite
chain of valid forwards. [`Forward.cycle`](../../proofs/lean/ViveProofs/Effects/Forward.lean)
rules out cyclic aliases. [`Forward.linked`](../../proofs/lean/ViveProofs/Effects/Origins.lean)
identifies the original declaration at the end of the chain whose effect
tokens reach the alias. This includes the distinction between omission
and `!{}`. The function still calls its immediate target.

A package can publish `pub leaf(x:N)->N !{spawn};` and supply the
body in another file. Both `implements leaf(x) { return x; }` and
`leaf(x:N)->N { return x; }` carry that grant to every caller. The
ordinary body can spell `!{}` to promise that it contains no task
scope and calls no function requiring spawn. Its callers still need
the published grant. A separate implementation that declares spawn
requires a shared signature authorizing it. `Implementation.shared_iff`
characterizes this pairing. `Honors.callers` covers every finite call
path, including paths through a recursive component.
`Claims.input_pairs` takes successful manifest loading and compilation
with syntax retention. For each concrete public signature and matching
implementation in the acquired files, it locates the actual
checked row in the returned index. That row has the source file’s path,
the body’s lexical task scopes, the header’s grant and the narrower
implementation limit if present. A forwarding implementation such as
`leaf = q.id();` uses the shared grant even if `q.id` is pure. A pure
shared header requires a pure target. `Claims.rendered` identifies the
linked declaration or its own generated forwarding call by the unique
claim for the physical procedure. `Realized.direct` recovers the linked
declaration for a direct implementation. The proof includes frame
companions and archived numeric schemes.
[Checked implementations](../../proofs/lean/ViveProofs/Effects/Package/Implementation.lean) ·
[Physical identity](../../proofs/lean/ViveProofs/Effects/Package/Claims/Retention.lean) ·
[Acquired implementations](../../proofs/lean/ViveProofs/Effects/Package/Claims.lean)

A body file can repeat a shared signature as a prototype. Its labels
interpret its own contract. For a header `leaf(first:N,last:N)->N;`
and body `implements leaf(last,first) { return last; }`, the first
argument supplies the value returned by the body in either file order.
`Prototypes.partition` identifies the exact declaration and prototype
sequences in a file. `input_prototypes` proves that every acquired
prototype matches the final positional types, modes, result and stated
parent origins. The checked function table at each concrete source
implementation’s physical key is free of bodyless prototypes after
forwarding, inference, specialization and effect publication.
[Prototype reconciliation](../../proofs/lean/ViveProofs/Effects/Package/Prototypes.lean)

A paired implementation must supply its header's ordered nominal
parameter types, access modes and result. Two distinct domains
with the same bounds have different nominal types. An explicit
`@parent` requires the physical resident loan to select that
source parameter position. When the annotation is omitted,
the implementation can supply the inferred parent. Each shared
parameter label identifies one position. The physical member
pass compares the original registered header with the checked
contract before constructing its ABI.
`Implementation.implementation_iff` characterizes that comparison.
`input_contracts` starts from successful `inputFiles` and
`Package.prepare` and proves exact agreement for every member
in the acquired scope. `prepared_row` identifies its ordered
types and result on every matching checked worker.
[Contract rules](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Checked.lean) · [Acquired signatures](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Table.lean) · [Worker and ABI](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Paired.lean)

From a public monomorphic declaration in a manifest's acquired
header or body, `Transfer.input_declarations` connects the
source, the checked physical signature and the published JSON.
`Copied.position` identifies every reloaded parameter by its
source label, access mode and nominal type reference. Publication
keeps an explicit parent token and fills an omitted parent from
the checked loan's position. `Copied.resolves` shows that
interpreting the reloaded contract in its declaring scope gives
the same nominal signature. `Delivered.query` identifies the
whole compact row in a successful `package signature` report,
including the parameter labels, origins, modes and result.
`Offered.single` proves that an allowed, unambiguous request
for the member returns exactly that row. The transport here
uses the logical JSON object supplied to the decoder.
[Public source](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Transfer/Source.lean) · [Reloaded header](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Transfer/Header.lean) · [Compact query](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Transfer/Query.lean)

A named argument of a forwarding declaration selects the parameter
at that position in the shared header. For `pub leaf(first:N,last:N)`
with `implements leaf(last,first)`, the call `leaf(first:3)` fixes
the first position to 3. `Implementation.shared_labels` proves the
physical alias uses the shared labels in order and preserves the
implementation's types and modes. `rename_parent` proves a resident
loan keeps its parent position under a simultaneous rename of
distinct parameters. `Forwards.bound` gives the exact supplied
expression in the generated call. `prepared_alias` identifies its
row in a successful package build for a public alias with a unique
declaration and a known shared target. [Parameter renaming](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Labels.lean) · [Argument positions](../../proofs/lean/ViveProofs/Inference/Package/Implementation/Forwarding.lean)

For each successfully collected package unit, `Collection.collected`
identifies every new procedure header and forwarding request in source
order, their fresh keys, and the exact resulting lookups. Body units
contribute public concrete declarations. Interface units contribute
typed signatures, including private signatures. Numeric definitions
occupy their own scheme table. `Collection.query_authored` follows an
authored public procedure through successful logical export closure
and a matching compact query over its published header.
`query_forward` identifies the public terminal that supplies a
forwarding declaration’s effects. [Source collection](../../proofs/lean/ViveProofs/Effects/Package/Collection.lean) ·
[Authored query](../../proofs/lean/ViveProofs/Effects/Package/Authored.lean)

The manifest loader emits one catalog per declared module and one
input per Core or Surface body file, in manifest order.
`Manifest.input_files` derives a receipt for its returned inputs.
`Captured.file_order`, `module_order`, `file_owner` and `paths_eq`
identify the file sequence, owning module and lexical/canonical path
pairs. `Admitted.read` recovers the payload and its successful ordinary
or mixed parser. `Captured.direct` and `Captured.forwarded` follow an
acquired public declaration through compilation to a matching
compact query. A forwarding terminal comes from a local source or a
decoded dependency. `Manifest.input_query` derives registry ownership
from the loader itself. The proof models successful reads by their
returned values and the monad’s sequencing laws. It instantiates
those laws for arbitrary state and for Lean IO. `Opened.located`
identifies the package prefix check and the selected overlay or disk
response. The filesystem supplies the path and text, and the physical
declaration reader supplies the Core headers.
[File acquisition](../../proofs/lean/ViveProofs/Effects/Package/Manifest/Opening.lean) ·
[Manifest receipt](../../proofs/lean/ViveProofs/Effects/Package/Manifest/Capture.lean) ·
[Loader to query](../../proofs/lean/ViveProofs/Effects/Package/Manifest.lean)

An explicit import alias takes precedence over the enclosing module’s
name at a qualified call. With `module relay; import lib as relay;`,
`relay.id()` selects `lib.id` and an unqualified `id()` selects the
local declaration. `Qualifiers.resolves_iff` proves the module choice.
`Qualifiers.input_targets` follows every public forwarding request
from the acquired files to the retained checked index. Its immediate
call names the same physical procedure as the logical export resolver.
Logical closure keeps the registered owner of each import. Private
source and frame procedure names are simple identifiers, and the
initial type table already contains the public callee. Consequently
frame import generation leaves the qualified spelling free for that
callee. This includes mixed value/frame files and decoded dependencies.
[Qualified calls](../../proofs/lean/ViveProofs/Effects/Package/Qualifiers.lean)

`Grants.input_origins` identifies the function selected at a public
physical symbol by the table used for forwarding. A local row comes
from the owning module’s original declaration at that name, with its
file, parsed module and successful name rewrite. A stub for an
external implementation has the exact grant of the published member.
Generated frame adapters use file-local keys, numeric definitions
reserve their scheme names and the type supplement contains only
domains, resources, records and sums. These facts eliminate possible
collisions with the ordinary shared member.
[Physical origin](../../proofs/lean/ViveProofs/Effects/Package/Grants/Origin.lean)

`Grants.input_grants` proves that every checked body at a public
shared symbol carries the logical header’s spawn permission.
The symbol requires spawn transitively exactly when the header
permits it. This covers arbitrary chains of public forwarding
declarations, private implementations paired with a header, and
the source stubs of external callees. The proof derives the table
entry at each hop from the actual file and registry. All checked
rows sharing a physical name have the same reported permission.
`Grants.input_registry` establishes the same permission at the
final signature for every public key, including external providers.
`pipeline_external` proves that environment construction, provider
binding, ownership metadata and effect checking preserve the entire
incoming signature at keys outside the compiled function array.
`Grants.index_grants` and `Grants.index_registry` expose both
results in the compiler’s retained source index.
[Physical table](../../proofs/lean/ViveProofs/Effects/Package/Grants/Agreement.lean) ·
[Checked permission](../../proofs/lean/ViveProofs/Effects/Package/Grants/Pipeline.lean) ·
[External signatures](../../proofs/lean/ViveProofs/Effects/Environment/Entry.lean) ·
[Registry and index](../../proofs/lean/ViveProofs/Effects/Package/Grants/Registry.lean)

For documents built from source, `Grants.input_masks` and
`Grants.index_masks` identify the complete effect array in each
installed public signature. It equals the header’s array of names,
either `[]` or `["spawn"]`. The premise `FromSource` describes a
finite graph of successful package builds. Each dependency document
comes from a producer whose own inputs satisfy the same condition.
The proof follows each public header to its parsed terminal,
through physical implementation selection, logical publication
and archive decoding. `Consumer.package_masks` then compares two
actual builds. When the consumer loads the emitted module document
at its external origin, both final registries install the same
array at the same physical key. This requires only the member’s
own document to match in the consumer.
[Source documents](../../proofs/lean/ViveProofs/Effects/Package/Grants/Emitted.lean) ·
[Installed arrays](../../proofs/lean/ViveProofs/Effects/Package/Grants/Masks.lean) ·
[Consumer arrays](../../proofs/lean/ViveProofs/Effects/Package/Consumer/Masks.lean)

An exact local module name has priority over a generated package
qualifier. In a package named `owner`, the declared modules `owner.a`
and `a` keep their own names in either manifest order.
`Package.local_module` proves this for any list of distinct local
module names under one package identity. `local_closure` carries
their registry entries and name ownership through public forwarding.
[Local resolution](../../proofs/lean/ViveProofs/Effects/Package/Locals.lean)

A forwarded nominal must keep the identity of its defining module.
The generated qualifier `owner.a` normally denotes package `owner`’s
module `a`. If `owner.a` itself names another module here, the
signature uses the defining origin, such as `owner@1/a.N`.
`binding_iff` identifies the selected owner under an explicit
origin, a saved archive binding or a lexical qualifier.
`retained_owner` proves the chosen qualifier resolves to the defining
module. For a visible nominal under its simple declared name,
`reexport_nominal` proves that reading the rewritten type in the
receiving module recovers the exact original declaration.
A built-in `view Bytes` or `view Words` uses the defining module’s
origin when a receiving module has a nominal with the same spelling.
A later forward into a module where the name is free can use its
short spelling again. `reexport_builtin` proves that the selected
built-in and its type at the given access mode survive this rewrite.
[Built-in contracts](../../proofs/lean/ViveProofs/Effects/Package/Types/Builtin.lean) ·
[Bound qualifiers](../../proofs/lean/ViveProofs/Effects/Package/Types/Binding.lean) ·
[Nominal reexport](../../proofs/lean/ViveProofs/Effects/Package/Types.lean)

`Types.input_normalized` traces each local member to its terminal
declaration and the literal argument labels bound along the path.
For a public terminal, it recovers a declaration in the acquired
files or a decoded dependency. The compiler installs the terminal
and forwarding signatures. The latter keeps the surviving parameter
names, modes and nominal types in order, with the same result and
declared effects. Both finished implementations satisfy their
respective contracts, including explicit parent origins. The proof
uses each intermediate header checked by the compiler, including
private nominal types usable along the path. The dependency premise
`FromSources` requires simple type labels distinct from reserved
`Bool`. The parser yields those labels in ordinary and mixed files,
and `from_sources` proves the premise for any list of headers issued
by successful package compilations. `Types.Meaning` also gives a
compositional interpretation for visible types before compilation.
[Source names](../../proofs/lean/ViveProofs/Effects/Package/Types/Vocabulary.lean) ·
[Type interpretation](../../proofs/lean/ViveProofs/Effects/Package/Types/Meaning.lean) ·
[Normalized signatures](../../proofs/lean/ViveProofs/Effects/Package/Types/Verified.lean)

A consumer can have its own module named `source` or `owner.source`.
The provider records the defining origin of each qualified name
in its published type graph, including references nested in records,
sums and Result payloads. The consumer looks up the recorded module
identity. `Nominal.visit_iff` characterizes the graph traversal by
inductive reachability from public types, public function signatures
and private finalizers. `Nominal.pinned` proves the metadata contains
a qualifier and origin exactly when a reachable type has that
qualifier and its lookup selects that origin in the producer.
[Type closure](../../proofs/lean/ViveProofs/Inference/Package/Nominal/Graph.lean) ·
[Owner selection](../../proofs/lean/ViveProofs/Inference/Package/Nominal/Bindings.lean)

The consumer’s decoded type table has an exact source interpretation.
`Nominal.source_reload` ties each entry to a reachable declaration
in the parsed shared header or implementation files acquired for
that module. Its visibility, domain endpoints, ordered record fields,
sum variants with their payloads and resource finalizer are
preserved, with tokens placed at the archive position.
`Nominal.input_snapshot` supplies the logical document from successful
file acquisition and preparation, and characterizes every successful
reload. For each used lexical qualifier or explicit defining origin,
`Snapshot.rebind` proves that a coherent consumer looks up the
provider’s saved origin, including when the consumer has a local
module with a colliding name. The lookup succeeds precisely when
that origin is available in the consumer registry.
[Declaration shapes](../../proofs/lean/ViveProofs/Inference/Package/Nominal/Shape.lean) ·
[Source entries](../../proofs/lean/ViveProofs/Inference/Package/Nominal/Names.lean) ·
[Archive transfer](../../proofs/lean/ViveProofs/Inference/Package/Nominal/Transfer.lean)

`Consumer.package_transfer` compares a producer and a separately
prepared consumer. Its premise `Reads` concerns the manifest entries
and dependency documents. The consumer takes the issued document at
the callable’s module origin. For each saved lexical qualifier or
exact origin, it takes the corresponding provider document. These
origins belong to external modules. The loader uses the last document
supplied at each origin. Short names can resolve differently in the
two packages. From those inputs Lean derives the installed provider
relation `Supplies` and the concrete decoded header. Both compilers
install the same signature at the same physical symbol for every
public callable. This includes parameter names, nominal types,
modes, result and the ordered effect names. Each side checks its
implementation against the installed contract. For source-issued
headers, `Consumer.package_forward` ties this contract to the
producer’s terminal declaration and the surviving inputs of a
possibly nested alias.
[Forwarding into a consumer](../../proofs/lean/ViveProofs/Effects/Package/Consumer/Forward.lean) ·
[Dependency documents](../../proofs/lean/ViveProofs/Effects/Package/Consumer/Documents.lean) ·
[Provider relation](../../proofs/lean/ViveProofs/Effects/Package/Consumer/Registry.lean) ·
[Type resolution](../../proofs/lean/ViveProofs/Effects/Package/Consumer/Resolution.lean) ·
[Consumer installation](../../proofs/lean/ViveProofs/Effects/Package/Consumer/Transfer.lean)

The logical package resolver carries a token array in each member
signature. `Package.physical_name_iff` proves that a physical key
identifies its full ordered sequence of UTF-8 components, including
empty and Unicode strings. Shared members use package, module and
procedure names. File-local procedures include their source path
as a fourth component. `unit_symbol_apart` proves disjointness even
when a dependency package identity spells a local module’s origin.
`Workers.apart_physical` separates all such keys from generated
numeric instances. `Package.resolve_iff` characterizes lookup through
a finite chain of visible imports, removing supplied parameters in
order and requalifying the exposed types. Its memoization preserves
the selected member, and `Package.cycle` excludes a cyclic chain.
`Package.close_exports_iff` requires a derivation for each requested
alias. `Package.exported_effects` follows the exported member to the
public terminal whose effect tokens it inherits. These theorems take
a coherent name table containing the input modules under their origins.
`Package.prepared_scope` constructs those facts when registering
modules with distinct origins in an existing coherent scope.
[Package resolver](../../proofs/lean/ViveProofs/Effects/Package/Completeness.lean) ·
[Package registry](../../proofs/lean/ViveProofs/Effects/Package/Registry.lean)

Physical package forwarding resolves names after source linking.
`Physical.possible_iff` characterizes the whole pass by target lookup
and finite valid chains. The source table selects the last declaration
under a local key. It admits an imported signature only at a fresh
key. `Physical.expansion` identifies the immediate call and terminal
result type of each unshadowed forwarding request. `Forward.Authority`
identifies the first declared bound on the path, or the terminal
declaration if every alias derives its grant. `Authority.unique` proves
the source of the grant is unique. `Physical.public_alias` follows
it through the checked pipeline.
`Physical.implementation` preserves both promises of an unshadowed
direct implementation, including the task-scope judgment on its original
syntax. `Physical.unit_at` retains the exact input file and array
position when every name in the unit is outside the request set.
[Authority through forwarding](../../proofs/lean/ViveProofs/Effects/Forward/Authority.lean) ·
[Physical linker](../../proofs/lean/ViveProofs/Effects/Package/Physical.lean)

The type checker starts with a signature for each registered callable,
including private members and decoded dependencies. `Headers.acquired`
proves that the ordered names of each acquired module are exactly its
member keys after logical closure. `Headers.captured_iff` characterizes
the lookup at its physical symbol by the original parameter labels,
resolved nominal types, modes, result and ordered effect names.
`Headers.input_headers` derives this table from successful manifest
loading and package preparation. `Header.parameter` identifies the
label, type and mode at each source position.
[Initial type environment](../../proofs/lean/ViveProofs/Effects/Package/Headers.lean)

A successful `Package.prepare` has the intermediate witnesses in
`Preparation.stages`. Its source array starts with the loaded numeric
definitions and adds one linked unit per parsed input file in order.
`Run.active` recovers the exact physical forwarding pass and
`Pipeline.checkUnits` call. `Run.implementation` and `Run.alias` give
the checked effects for unshadowed linked members. `Run.targets`
establishes that physical redirections use encoded file symbols.
`Emission.prepared_field` identifies the resulting logical header at
each module origin. Resident adjustments update parameter origins
while preserving names, visibility and grants. If the input registry
contains its listed modules under their origins, `prepared_query`
traces a public grant through preparation to a successful matching
compact signature query.
[Preparation](../../proofs/lean/ViveProofs/Effects/Package/Preparation.lean) ·
[Published header](../../proofs/lean/ViveProofs/Effects/Package/Emission.lean)

The logical package header stores an ordered effect array for each
public member. `Transport.public_roundtrip` proves that a successful
import of this header recovers the member’s visibility, physical symbol,
and exact effect names under its original key. `Transport.original`
identifies the source of each unhidden imported member.
`Transport.query` follows the package’s own header in the logical
module map through a successful signature query. Its compact report
contains the array for a nonempty bound and omits the field for an
empty one. `Transport.query_alias` traces the compact field to the
public terminal of a listed forwarding declaration.
[Header transfer](../../proofs/lean/ViveProofs/Effects/Package/Transport.lean) ·
[Compact query](../../proofs/lean/ViveProofs/Effects/Package/Query.lean)

The [annotation reader](../../proofs/lean/ViveProofs/Parser/Declarations/Effects.lean)
accepts omission, `!{}` and `!{spawn}`, retaining the source location of
the grant. `EffectDiagnostics.outcome` covers every input cursor, and
`diagnostic_iff` gives the precise offending token, code, detail and
final cursor of a rejected annotation. Unknown, duplicate and repeated
effects raise `S_EFFECT`. Missing delimiters and punctuation in a
name position raise `S_SYNTAX`. `body_required` locates an annotation
on a provider binding or bodyless source signature at its opening
exclamation mark.
[Located effect diagnostics](../../proofs/lean/ViveProofs/Parser/Declarations/EffectDiagnostics.lean)

[`statements_records`](../../proofs/lean/ViveProofs/Effects/Generation/Statements.lean)
accounts for task scopes in both arms of a branch, all outcome arms, loop
bodies and pattern failures. [`infer_finish`](../../proofs/lean/ViveProofs/Effects/Generation/Rows.lean)
connects one generated body to its initial effect and call list. The effect
is `spawn` exactly when the body contains a task scope. [`finish_sites`](../../proofs/lean/ViveProofs/Effects/Generation/Rows.lean)
preserves every site’s selected target through type resolution and
[constant folding](../../proofs/lean/ViveProofs/Effects/Generation/Folding.lean),
so each solved procedure target belongs to the call list.

[`expanded`](../../proofs/lean/ViveProofs/Effects/Generation/Expansion.lean)
traces the instance queue. Every resolved template call queues a request
at the calling function’s site. Successful expansion gives that site a
replacement even when the request came from another new instance.
[`check_prepared`](../../proofs/lean/ViveProofs/Effects/Generation/Prepared.lean)
proves that all authored monomorphic declarations survive in order.
Each row given to the effect checker, including a specialized instance,
has the initial task flag of its own body and a call edge for each
typed procedure target. [`check_lexical`](../../proofs/lean/ViveProofs/Effects/Source.lean)
gives the acceptance condition over these rows. A path to a scope, a
declared grant or an unshadowed external grant requires each bounded
caller to declare `spawn`.

[`frontend_effects`](../../proofs/lean/ViveProofs/Effects/Authority.lean)
states the result directly on the frontend’s returned value functions.
A function reports `spawn` exactly when a path in that module’s graph
reaches one of these sources. `CheckedEffects.typed_call` propagates
the requirement through any typed procedure target. `public_pure`
excludes such a path for an originally public function whose resolved
bound omits `spawn`. `CheckedEffects.inferred` retrieves the successful
solver run for any selected row, including its work item, declaration
and source path. Worker capture, dispatch and scheduler progress have
separate rules.
See the [recursive helper example](../tests/component/test_spawn_authority.py).

The [worker check](../../proofs/lean/ViveProofs/Scheduling/Workers/Policy.lean)
requires a closed statement body, a copyable result and permissible
formals at every reached helper. `validate_closed` characterizes
acceptance in terms of the root queue and its transitive calls.
[`walk_eq`](../../proofs/lean/ViveProofs/Scheduling/Workers/Traversal.lean)
identifies the first diagnostic in breadth-first order. The queue keys
a helper by its name and the calling scope’s access mode, so a shared
helper reached in both modes is checked under both policies.
[`frontend_workers`](../../proofs/lean/ViveProofs/Scheduling/Workers/Frontend.lean)
covers every child and foreground worker at every nested scope in the
returned module. Rechecking tasks after the frontend annotates resident
loans yields the same result. [Validation replay](../../proofs/lean/ViveProofs/Scheduling/Workers/Agreement.lean)
`frontend_worker_pure` rules out a path from its reported target to
spawn authority in the returned graph. [S-TASK-001](../spec/SPEC.md#s-task-001)

A positive payload check has a finite derivation. Each node is absent
from the owner table. Its shape is a Boolean, declared domain, nonempty
record, named outcome or Result. Each field in every alternative has
its own derivation. [Payload rules](../../proofs/lean/ViveProofs/Scheduling/Workers/Payload.lean)

An authored function with a lexical scope returns a Result with a
copyable success and an error domain of exactly `0..0`. The proof
follows its result slot from the statement check to the emitted row.
It requires a name outside the reserved `$instance` namespace.
Canonicalizing lexical module and member names satisfies that premise.
`source_parent` starts at the unambiguous declaration in the input graph.
[Published parent result](../../proofs/lean/ViveProofs/Scheduling/Workers/Parent.lean) ·
[Canonical names](../../proofs/lean/ViveProofs/Inference/Persistence/Names.lean)

At each scope with readonly captures, every view operand names the
same parent formal by binding site. Bytes can be repeated. With Words,
each worker, including the foreground, takes exactly one view operand.
The theorem uses the returned frontend’s type and binding tables.
[Capture theorem](../../proofs/lean/ViveProofs/Scheduling/Workers/Readers.lean) ·
[Root identity and operand counts](../../proofs/lean/ViveProofs/Scheduling/Workers/Sharing.lean)

Every reachable helper satisfies the read and write rules through all
branches, loops and match arms. A worker has no nested scope. Its
indexed stores, if any, all resolve to one original edit formal.
In the parent, setup through the first mutable partition can read
that root’s length. Later statements may use its bytes. A continuation
uses editable mode if its own scope partitions a mutable view.
[Expressions](../../proofs/lean/ViveProofs/Scheduling/Workers/Expressions.lean) ·
[Statements](../../proofs/lean/ViveProofs/Scheduling/Workers/Statements.lean) ·
[Parent controls and worker stores](../../proofs/lean/ViveProofs/Scheduling/Workers/Control.lean)

## Proof for one source body

Run `./dev coverage FILE --entries` from the repository root. For a
retained brace body, `sourceTyping` checks its resolved source tree,
closed signature and site annotations. The compiler can construct this
proof on demand without rerunning inference for each node. A failed check
reports the first unsupported site.

[The reader](../../core/Vive/Surface/Annotation.lean) returns a
`Certificate` whose `body` derives the independent [expression](../../core/Vive/Surface/Annotation/Expressions.lean)
and [statement](../../core/Vive/Surface/Annotation/Statements.lean)
typing rules. These rules visit every branch. They check lexical reads and
shadowing, outcome payloads, matching error types on propagation, task
launch and await types, byte and word views, host projections, and record
fields. A bare return refuses without a result.

- `Typed.recorded` entails a real site annotation for every derived
  expression. A launch binds the worker's result. Its wrapper and the
  observation name are syntax with no independent value type.
- `Typed.procedure` relates ordered argument types to the selected
  signature. An editable byte view can satisfy a read-only byte parameter.
  Other arguments must have the declared type.
- `Typed.numericInstance` and [`Instantiates.unique`](../../core/Vive/Surface/Annotation/Calls.lean)
  check the caller and site, the authored template header, and the unique
  nominal argument at all its binder positions.
- [`certify_iff`](../../core/Vive/Surface/Annotation/Decision.lean)
  proves that the reader succeeds exactly when these rules admit the
  supplied annotations. The converse follows by induction on the
  derivation. Lean checks termination on the finite source tree.

## Limits

The finite constraint problem is decidable. An absent anchor is a
failure of uniqueness. For example, adding the missing domain annotation
can resolve `1 < 2`. A missing context on an outcome constructor can
likewise prevent selection even when a later use would suggest a type.

The source theorem checks one concrete elaboration. It starts with
resolved names, declarations, schemas and closed signatures. It doesn't
prove that the parser, resolver, private-input worklist or specialization
loop will find every derivable annotation, or that the whole compiler
terminates. Framed bodies, providers and unused open schemes have no
brace-body certificate. Checking a call against a signature doesn't
certify the callee's body. Constant evaluation, successful control
transfer, ownership, task settlement, lowering and execution have
separate obligations.

No undecidability theorem about Vive inference follows from these limits.
A different rule that required deciding whether an unrestricted,
Turing-complete program terminates would include the halting problem.
The rules here never ask that question.

## Execution of a mixed program

The separate `sourceProgram` result concerns an entire selected entry
graph. [`Whole.certify`](../../core/Vive/Compiler/Correspondence/Whole.lean)
reads each retained definition, including numeric instances and generated
adapters. For a brace body it checks the annotations and
[reconstructs the typed commands](../../core/Vive/Compiler/Correspondence/Values.lean).
It checks the expansion of both brace and framed bodies against the
selected Core instructions. A retained body that fails this check cannot
fall back to the checked instructions.

Specialization may omit a worker called only from unreachable code.
For example, moving an owned record directly to the result can leave
an unused finalizer. The reader checks that the call is unreachable
from entry in both the original and assembled commands, following
each jump and both outcomes. A missing worker on any reachable
edge fails the proof.

At each reachable branch the proof relates the chosen paths. It checks
the saved values of earlier operands and the guards of recorded word
operations. Copies may occupy different registers at the two sites only
when the dataflow proof gives them equal values. For `owner.from`, both
the allocation and its refusal retain the destination and ordered word
values. A call retains its callee, arguments, preflight and window bounds.

`Whole.Certificate.run` replaces all retained workers together. Under
the same policy and provider oracle, the two reference executions have
the same possible completed outcomes, including refusal and faults, with
the same final memory and provider state. Other workers use the selected
archive or Core definition. This proof starts from the shared lexical
expansion, including layout, constant folding, signed representations
and omitted guards. It doesn't independently derive every instruction
from source text, show termination or validate native execution.

## Clients with a Core library

Use the same provider file as `surface/vive check`. For example, from
the repository root run

```sh
./dev coverage surface/tests/operations/retire/candidate.vive retire --core-library core/bench/resource/owned-read/protocol.vive
./dev coverage surface/tests/stdlib/vector-views/candidate/application.vive --entries --core-library core/std/vector_transfer.vive
```

The query checks the library and its imports, exposes its public
declarations to the ordinary Surface frontend, and checks the combined
Core graph. `--entries` selects concrete client bodies, including
private helpers. The detail view accepts an authored or physical
procedure name. `--typing` checks the Core annotations across the
combined graph. No provider path or host layout grant is inferred.

Brace functions keep their provider call plans and can receive
`sourceTyping`. Private operations use their elaborated roles and
continuations for the framed proof. They have no brace annotations.
For either form, `sourceProgram.workers` distinguishes retained
sources, Core bodies, generated workers and external leaves. The proof
assumes the chosen provider contract and the same oracle for external
calls. It does not establish the behavior of an external library.

Framed modules use their ordinary import declarations. For a project,
`./dev coverage path/to/vive.toml --entries` selects dependencies from
the manifest.

## Reproduce

From `core/`, run

```sh
lake build +unit.SurfaceInference Vive.Surface.Frontend
lake exe surfaceProofs
lake exe surfaceProofs program
```

The second command tries Git-tracked `.vive` files with brace-module
headers through normal module loading and frontend admission. Local
imports take precedence over `surface/std`. It uses no external
provider or package manifest. It reports load failures, admission
failures and admitted roots separately, then checks the statement bodies
in each admitted closure, including private helpers and closed instances.
In the third command, Core loads the same candidates with its ordinary
standalone imports. This includes mixed framed and brace modules and
gives a different set of admitted roots. For each retained brace entry
and its generated adapters, the reader checks the entire selected graph.
The report counts external and abstract method declarations separately.
If a worker with a body cannot be classified, the scan reports the
definition and fails. Any external reply is still a premise of a program
that uses it.

Both scans count imports once per root. Append `details` for the
individual load and admission errors. Unsupported
proofs always report their cause and fail the scan.
