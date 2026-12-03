# Vive Surface specification

Value functions and typed procedures in Vive source modules.

<!-- edition:start -->
> **Paired edition 0.1-draft.344 / contract 357.** The [CPU profiles](../../docs/spec/CPU.md) identify the implemented interfaces. The review covers interface source at `ca3802140b85997a67a21c916b7bdbb732252fa8`.
<!-- edition:end -->

Surface lets a caller describe which values a procedure reads, changes, takes and returns. The frontend resolves the declarations and lowers the body to Core. Core checks the resulting procedure graph before Reference or native execution.

![Surface, admission and Core execution, with separate native trust boundaries](../../assets/spec/layers.svg)

Read [typed CPU programs](#typed-cpu-programs) for the implemented module and native interfaces. The [scalar development profile](#implemented-scalar-development-profile) also has a standalone value-function driver. Shared `VC-` rules connect Surface to Core. Layer-specific rules have `S-` identifiers. The [worked example](#a-complete-source-example) and [qualification notes](#qualification-notes) distinguish proposed features from tested profiles.

## Reading this specification

**MUST**, **MUST NOT**, **SHOULD** and **MAY** describe requirements for an implementation claiming this edition. A rule marked **candidate** has no implemented Surface conformance claim. An **implemented Core target** supplies part of a future lowering; it is not an implemented connector. Examples explain rules unless the conformance manifest separately identifies an executable test.

Stable `VC-` identifiers are shared with Core. Layer-specific `S-` identifiers name source rules. A reference links to the rule, rather than relying on its section number. Grammar defines well-formed source; typing and admission impose additional conditions. A syntactically valid program can therefore be rejected.

The language reference describes observable behavior and accepted contracts. Optimization techniques, implementation plans, research rationale and performance results live in their own documents. The [maintenance guide](../../docs/spec/README.md) defines how this pair is changed and checked.

## Typed CPU programs

Use a value function to compute a value. Use a logical `fn` to name places that a caller supplies, edits, consumes or receives. Both forms can share a module. A source package can also include physical Core procedures. Each procedure has its own checked entry and two ordinary exits. The [target matrix and release policy](../../docs/spec/CPU.md) identify the supported host interfaces.

<a id="s-frame-002"></a>
**S-FRAME-002 - Typed modules.** Both `module` and `frame module` admit braced logical procedures. Their signatures use the same types, modes, named results, `!` refusal results and returned origins as [indented procedures](#physical-frame-procedures). End a statement in a braced body with a semicolon. A single expression can follow `=`. In an ordinary module, `pub` exports a declaration. An unexported declaration is local to the defining module. A value expression can call a monomorphic logical procedure with live word, `bytes`, `mutbytes` or `span` inputs and one fresh word result. A physical word maps to a full unsigned Word domain. Narrower domains require explicit conversion. The same contract applies through direct file imports and archived package imports. A place procedure calling a restricted value function must establish its entry bounds.

The following procedure returns a reference to the original field. The caller must retain the row while the result is in use.

```vive
module rows;

pub record Row<T> { revision:word; payload:T; }

pub fn payload<T>(row:ref<Row<T>>) -> item:ref<T>@row {
    item = &row.payload;
}
```

| When the program needs | Read |
| --- | --- |
| Fixed integers, ranges, arrays or native layouts | [Representation](#vc-001) and [aggregate types](#vc-007) |
| A borrowed result or an in-place write | [Access to backing storage](#vc-005) |
| A generic algorithm or callable state | [Interfaces and lexical functions](#vc-012) |
| Joined tasks, shared owners or cancellation | [Worker results](#vc-008) and [synchronization](#vc-009) |
| Calls into C or callbacks into Vive | [Foreign boundaries](#vc-013) |
| A program with arguments, files and sockets | [Projects and deployment](#vc-017) |

<a id="s-module-023"></a>
**S-MODULE-023 - Composition by procedure.** A function can call itself or participate in mutually recursive calls, including across source forms and package implementations. Inference must establish one consistent contract throughout the component. A public function exposes a closed signature. Forwarding derives its types, modes, outcomes and effects from the imported target. Lexical imports must form an acyclic graph. The loader checks the declarations of every unit, including unused ones. Calls can recurse without a termination guarantee.

An unrelated declaration cannot supply or restrict another procedure's inputs, grants, effects, cleanup or eligibility for export. The checker admits the actual values, modes and capabilities at each use. A signed value keeps its interpretation beside a byte or word view, provider, host input or opaque resource. Each projected provider formal must match its selected Core declaration. The selected entry's contract determines the available ABI. Native grants and target requirements include reachable callees.

**How to read earlier profiles.** Scalar-0 denotes the value-function connector, with its word-based external ABI. The typed CPU rules also apply to ordinary logical procedures. In this edition S-MODULE-023 supersedes earlier graph-wide exclusions, caller counts, operation-placement restrictions and source-size limits in S-MODULE, S-ITER, S-OWNER, S-RECORD, S-OUTCOME, S-LIBRARY and S-INFER. A historical fixture can still require an earlier refusal. That describes the tested revision. Local type, custody, loan, validity and provider checks remain in force. The [earlier reference](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md) retains the original profile descriptions, measurements and examples.

## Physical frame procedures

In a file-based program, a procedure can call its own declarations and the
public procedures in its transitive file imports. Importing two files from a
third file gives each its own scope. To supply a procedure at composition
time, put `import proc NAME` in the file that uses it. The selected provider's
actual signature determines argument modes and both continuations. The call
requires a public definition when the program is linked. For example, the
[shared AAC coupling pass](../../ports/ffmpeg/aac/coupling/apply.vive) declares
`import proc aac_cce_span`. Its fixed and floating roots each supply a
definition. Package implementations use their package binding environment.

A live input of type `ref<T>` can receive a place holding `T`. Elaboration
creates a shared reference for the call. Passing an existing reference reuses
that reference. The checker tracks the resulting loan and its lifetime on
both exits. This lets a collection and an existing read borrow both use the
same length procedure.

**S-FRAME-001.** A physical frame describes named places and the live values a caller supplies or receives. A `frame module` declares these places directly. A `surface frame` body inside a Core procedure uses the surrounding declaration. Both forms lower to located Core declarations for the ordinary checker, interpreter and native backend. The [Core file procedure reference](../../core/spec/SPEC.md#file-authored-procedures) defines the shared frame and exit rules.

```vive
frame module digits;

proc split(val x:word, low?:word, high?:word) ok(=, low, high) err(=, low) {
  if x == 0 {
    return err(low = 7);
  }
  return ok(low = x & 15, high = x >> 4);
}
```

Here `val x:word` passes a word by value. The question marks declare `low` and `high` vacant on entry. Each exit lists the live places its caller will observe. The `=` includes the live entry places. For input zero, this procedure takes the failure continuation with `low` initialized to 7 and `high` still vacant. Word assignments on an exit evaluate their right-hand sides before writing any destinations. A procedure that has already initialized its outputs can finish with `return ok;` or `return err;`. Core checks the resulting places against that exit even when a branch or call has changed their state. [VC-003](#vc-003)

A procedure can declare a type parameter, use it in the physical layout, and call another procedure with an explicit type argument. An invocation such as `invoke take_payload<word>(box, item) else clean;` binds the caller's places to the target's frame. Core checks the instantiated types, transfer of the owning `box`, and which places are live at `clean`. It also checks operation calls such as `ref.local(key, item);` and `drop(key);` against the ordinary loan and release rules. Use explicit place operations for moves, borrows and resource construction. Scalar expression assignment computes a value. [VC-004](#vc-004) · [VC-005](#vc-005) · [Worked generic owner and split-exit example](../../core/tests/integration/source_forms/frame_places.vive)

A physical module can define an indented logical procedure using `fn`. A parameter group gives several places one type and mode. An ordinary input retains its place on both exits. `edit` allows an in-place update, `val` requests value transport and `take` consumes the place on success. The ordered list after `->` names the values returned on success. An output declared there is vacant on entry. A previously declared `take` parameter may also be returned. A `?place:Type` parameter reserves a vacant position anywhere in the caller’s frame. Its inclusion in each exit determines whether that exit publishes a value. A reserved place omitted from both exits provides scratch storage. The list after `!` names outputs or consumed inputs that must be live on refusal. A typed place after `!` introduces a fresh failure-only output. For example, B-tree entry returns an occupied handle and its value on success, and a vacant handle on refusal. A lexical `signature name(...)` shares an interface among `fn name: signature` declarations in the same physical module. Ordinary Core callers and package exports use the resulting physical signature directly.

`namespace lane` qualifies each subsequent logical procedure in the file. For example, `fn advance(x)` declares `lane_advance`. A short procedure call in this scope first resolves to a visible procedure in `lane`, then to its enclosing module. Existing fully qualified names address the same procedures, including from Core and importing modules. A bare `namespace` resumes unqualified declarations. Places, types, labels, record fields, and an external provider's C symbol retain their declared names. An imported module does not inherit the caller's namespace.

A top-level `fragment Name(parameters)` defines a reusable sequence of source lines. An indented `expand Name(arguments)` inserts them at the call site before locals and control flow are elaborated. Parameters and arguments follow the declaration-family substitution rules. A fragment can use the caller's places, labels, arithmetic mode and refusal continuation. Each direct importer can expand it, and a fragment can expand another visible fragment. Recursive expansion is rejected at the recursive use. Within an assembly leaf, pipe-prefixed lines retain their assembler text exactly. Execution and native-library exports use the owning procedure's existing frame.

A logical procedure or named signature can list parameters after its name without outer parentheses. In `fn grow edit cap val shift`, `cap` names the caller's edited place and `shift` names a detached value. In `fn open take tree:Tree index -> entry ! tree`, the type annotation ends the `tree` group. A mode starts a new group after at least one parameter. A comma explicitly ends a group, including when the next parameter resumes ordinary retention. Grouped names before a type annotation share that type. Procedures with empty frames can use `()`. Generic parameters, named signatures, ownership on both exits and the caller ABI use the same elaborator for both spellings.

Ordinary concrete scalar inputs of a logical `fn` MUST satisfy the checked
readonly effect contract. Explicit physical operations and calls obey the same
`edit` requirement as expression assignment, including effects before ordinary
refusal. Self-writes and mutation followed by restoration require `edit` under
the existing conservative certificate. Unknown or unproved effects do not gain
readonly permission. A `val` input retains its independent local-copy rule.
Explicit Core `proc` and physical named-frame contracts retain their semantics.

The frontend carries requested readonly positions to Core admission; those
requests MUST NOT count as evidence. Concrete generic instances, including programs without a method table, and
imported worker permissions use the existing checked scalar-effect boundary. Older
compiled images without the mandatory metadata require rebuilding. Genuine
logical writers must declare `edit`; this changes no physical argument layout.
[Independent effect controls](../tests/readonly-effects/CONTRACT.md)

In a plain Core-facing file, a local monomorphic private helper MAY omit word
input types when exact constraints determine them. A direct positional physical
call supplies the explicit type of each caller place. A direct private logical
call equates its actual formal's cell with the corresponding callee input cell.
Only explicit header annotations, declared defaults and explicitly typed physical
caller/local places supply ground contracts. Literals, name spellings and body
arithmetic MUST NOT select a word default. Every missing input MUST resolve to
exactly `word`; exact conflicting contracts or unresolved cells MUST refuse.

The private-call extension accepts a separate body containing bare direct
parenthesized call statements, optionally followed by `?`. Each actual MUST be a
direct authored formal place; the existing `edit`, `move` and `&` spellings may
mark it, but ordinary call binding still checks the authored mode. It does not
admit arbitrary expression calls, assignments of call results, `invoke`, nested
or compound calls. Both sides of each participating new private edge MUST have
only absent or exactly `word` formal annotations, including explicit outputs.
A non-word or owning frame requires the ordinary fully annotated path; this
permission infers no ownership or resource contract.

A selected private component uses eligible typed headers as ground constraints. A typed intermediate header must preserve conflicts from other callers. Formal identities are local to a declaration and parameter. Selected names must be unambiguous. For recursive components, every missing contract must resolve consistently before lowering.

The same solved per-line overlay MUST feed both cached header passes, retaining
original source bytes and sites. Modes, readonly obligations, result types and
both ordinary exit masks remain explicit and receive normal Core checking.
Selected inference requires local metadata without imports/includes or foreign
declarations. Public, generic, inline, borrowed, owning and foreign interfaces
receive no new inference permission. Unrelated valid typed generic/inline/
signature-backed declarations retain their ordinary path. Files with no selected
holes, including fully typed and declared-default controls, bypass the inference
prepass. The original call-free cohort and its evidence remain preserved.

```vive
private fn width_step(byte, maximum, edit marker, edit width)
  ebml_width(byte, maximum, edit marker, edit width)?

private fn width_route(byte, maximum, edit marker, edit width)
  width_step(byte, maximum, edit marker, edit width)?
```

The [complete private-call example](../../core/spec/examples/private-call-graph.vive) retains the
EBML leaf and physical observers. [Original call-free controls](../tests/inference/private-package/ebml/CONTRACT.md)
and [private-call contract](../tests/inference/private-call-graph/CONTRACT.md)
keep their distinct qualification cohorts. The packet frozen at `ecefa8fe3` meets eight expected baseline statuses using tools `68d06c8a2`. At implementation/tools `99d3ae6a1`, all five tools build with exit 0 in 75.679958 seconds, and 91 focused methods exit 0 in 11.970 unittest seconds. Each explicit, defaulted and inferred lane passes six commands, 24 Reference and 48 native observations over the same eight input recipes, with O0/O2 and retired executables. At each optimization level, the complete ELFs are byte-identical across the three lanes. Eleven cache steps match seven admissions and four intended refusals; logical-call, frame/generic/loan and package integrations also exit 0. Lazy collection at `35157a9c4` separately passes its build, 91 focused methods and the same runtime/cache/integration matrix. The merged Core update at `9289fd876` separately passes its build, 91 focused methods, that matrix and the native-link parser/consumer checks. Repeated phases and accessors are not additional independent input histories. Native accessors expose helper refusal through a status word with full partial-write values; this is not a direct native helper-refusal ABI qualification. The qualification guide retains original setup, incomplete-budget and preparation failures separately. A completed full at source `f456bc5b3` / tools `99d3ae6a1` passes 2,964 methods with zero failures, errors or skips: actual test and supervisor exits 0, 659.158 unittest / 664.603387 supervised seconds, and 8,892 durable start/success/stop events. This run precedes lazy collection `35157a9c4` and Core merge `9289fd876`; no fresh full at either followup is claimed. Original failed and incomplete attempts remain unchanged.
The three scalar accessors separately expose helper status, marker and width;
accessor success is not helper success. Repeated observations are not new input
histories. This frontend change adds no Core IR, ABI, default, effect, resource,
generic, imported or foreign inference, native theorem, or demonstrated token,
whole-agent, compile/runtime speed or binary-size improvement.

`places: word` sets the type of subsequent unannotated logical parameters, results and locals in that module. An explicit annotation takes precedence, followed by a named place declaration, then the module default. A named frame such as `fn seq_init(%Deque.empty) -> %Deque` uses the existing ordered fields and private names of the Core frame. Each omitted exit preserves the incoming frame state. A trailing `cold` before the opening parenthesis retains the worker placement hint.

`pack(tree, ..)` and `unpack(tree, ..)` use the record's field names as the local places in declaration order. Explicit operands before and after the range supply their corresponding places. When unpacking a local record or an open record from a direct import, a fresh destination acquires its field’s type. A provider can export an alias of an open record declared earlier in that provider. An existing destination retains its place, including a declared borrow origin. A static loop can bind tuple rows, as in `static for (width, layout) in [(2,u16le), (4,u32le)]`. Each row substitutes its literal or symbol into the body at compile time. Each instance keeps its own lexical scope. For a multiline declaration family, end the first line with the opening bracket and start the final line with the closing bracket. Quoted row values use ordinary UTF-8 and byte escapes.

Assignment to a fresh name introduces a procedure-local place. A word expression gives it type `word`. A call result gives it the type from the resolved signature. An explicit `let` introduces a lexical binding. A tuple assignment evaluates its right-hand sides before publishing its destinations. Chained word assignment, such as `left = right = step(x)?`, evaluates its expression once. On success it assigns the same word to each place from right to left. On refusal it performs no chained writes. Edits the callee made to explicit arguments remain visible. A bound fallible call such as `first, second = pair(x)?` publishes a declared error output into the corresponding caller destination before propagating refusal. `return` and `fail` select the physical continuation. On a value return the named outputs receive the supplied values. A fallible assignment may use `or return value` to recover locally. In a logical word expression, `if test then a else b` evaluates the test once and evaluates only the selected arm. It may appear inside arithmetic, another condition or a call argument. A computed operand takes its usual propagation edge on refusal. Pairing parentheses with the conditional makes the extent of the else arm explicit in larger expressions. Short-circuit guards, indented matches, word ranges and borrowed byte iteration use the same Core control flow. A default match case is written `_ =>`. A membership test evaluates the subject once and accepts a literal word list, a half-open interval or a quoted byte set. For example, `tag in "WH"` accepts byte 87 or 72. Quoted sets contain the individual decoded bytes, including UTF-8 bytes and escapes. Repeated bytes have the same effect as a single occurrence. The empty set rejects every word, and a subject above 255 cannot match any byte set. A post-test loop uses `repeat` and `until predicate`. `repeat n` runs a counted loop. An owning result may construct a named variant, as in `return Occupied(move entry, move value)`. A tuple of scalar expressions introduces its new word destinations at procedure scope. Both sides of a branch can therefore initialize the same pair. The checker requires each later read to be initialized on every incoming path. A call returning several values supplies their types from its signature.

An indented condition can end with a single control transfer on the same line.
For example, `if size == 0 continue` advances the enclosing loop and
`if pos == limit break` exits it. The condition is evaluated once. The same
form accepts `goto label`, `return` and `fail` with their ordinary operands
and targets. A condition with a multiline body requires that body to start
at the indentation of a child statement.

A logical frame can use `+`, `-`, `*`, `/` and unary `-` on places declared `f32` or `f64`. Both binary operands have the same precision. Each operation evaluates at that precision, including intermediate results. Write `fp.fma` for a fused multiply-add. Assignment between floating places copies the bit pattern, including the sign of zero. The `.bits` property on a floating place returns its representation as a word. Conversions from a word use their explicit Core operations and retain any refusal edge. A floating value may be returned directly, including from a single-expression body. A tuple assigned to declared floating places snapshots its right-hand operands before publishing. In a private `<T:float>` family the same expression is admitted at both binary32 and binary64 precision.

`with edit record` opens typed record fields as places. A direct import supplies the fields of public records and variants. Private records and resources can be opened in their defining module. A previously declared local type alias supplies the underlying fields with its type arguments substituted. Normal completion and refusal reassemble the record from its current fields. An optional `as` pattern binds the fields in declaration order. In `with edit tree as ..`, the block uses the declared field names. A name before or after `..` binds that position explicitly. For example, `as resident ..` gives the first field the local name `resident` and uses the declared names for the rest. The same pattern applies to `with move`. A block can direct propagated failures to a shared local handler with `on fail goto label`. The handler observes the current values and previously published writes. An inner scope unwinds records opened after the handler was installed. An explicit refusal edge still chooses its own label. `with move` opens the same fields for a consuming operation and reconstructs the original record on refusal. Core verifies each field’s liveness, type and borrow authority. `retry` defines a block whose operations can resume at its entry on refusal with `or retry`. `static for shift in [4,2,1]` instantiates a scoped body for each listed literal or named place. A statement such as `drop key, pair, needle` releases its places in the written order. A static family can use a qualified operation name, such as `buffer.put`, wherever a row supplies a symbol. The substituted operation resolves normally in its defining scope. A named declaration family, such as `family AnnexB(codec)`, has an indented body of declarations. `instantiate AnnexB(hevc)` emits those declarations in the instantiating module using the same symbol and `{parameter}` substitutions as a static row. A direct import makes its named families available. The instantiating module owns the generated procedures, records and host leaves. A change to an imported family invalidates its consumers through the ordinary module dependency. Inside a procedure, `static if flag` or `static if !flag` selects a block at elaboration. The flag must resolve to `true` or `false` after substitution. The selected statements retain their scope and their original order. At module scope a static family accepts symbol, word or quoted byte-string rows, substitutes whole parameters and explicit `{parameter}` fragments, and exposes the resulting ordinary declarations. A visible immutable table admits `table[index]` as a word expression. The index is evaluated once. An out-of-range read takes the refusal continuation before publishing the destination. `for value in table.rows[index]` reads consecutive elements between the two declared row offsets in order. An empty row runs no iterations. An invalid row refuses before entering the body. Ordinary loop transfers and effects in the body apply as usual. A packed byte access can select its byte order at runtime with `src.u32(order)[offset]`. Zero selects little endian. Indexing an owner addresses words. A call can borrow a projected field with `&record.field`. A borrowed return follows the caller’s declared origin through the projected argument. [Logical output and native caller fixture](../../core/tests/integration/source_forms/logical_calls.py)

<a id="framed-refusal-cleanup"></a>
In a logical procedure, `on fail` installs a handler for subsequent
propagated refusals in the current lexical scope. Its body can be a
statement or an indented block. Install each handler after acquiring the
owner it releases.

```vive
fn sum(mode:word) -> result:word
  on fail return 99
  let first second:owner
  owner.from first 7 ?
  on fail drop(first)
  owner.from second 5 ?
  on fail
    drop second
  guard mode == 4
  result = first[0] +% second[0]
  drop first, second
```

If the second allocation refuses, the first owner is dropped and the
outer handler returns 99. If the guard refuses, cleanup releases the
second owner, then the first. Each handler runs with the preceding
handler active. Falling through its body or propagating a refusal from
it continues to that preceding handler, or to the procedure's refusal
exit when the chain ends. An explicit transfer chooses its own
continuation. The success path above releases both owners and returns
12. Core checks the live places along each of these edges.
[Allocation and cleanup fixture](../../core/tests/integration/source_forms/propagate.vive)

A storage place exposes its element count as `.len`. Growable buffers and sparse slots also expose `.capacity` in elements. The receiver's checked type chooses the operation. A type alias such as `type Backing<T> = slots<T>` therefore has both properties. A record with fields named `len` or `capacity` reads its declared fields. A mutable slice child reports its own window length. The same property expression applies to a borrowed buffer or sparse store and to a store opened from a record. A nested selection such as `drain.entries.cells.len` measures the resident store. An expression such as `&entry.state.key` borrows the original key. Inside `with edit`, a nested path starts at the opened field. Core checks visibility and loan origin for the entire path.

A module can declare common parameter and result types with `places src:bytes, at count:word`. A later signature can use `src`, `at`, or `count` with its declared type. An explicit annotation in the signature takes precedence. A place declaration introduces no value and allocates no storage. Modes and refusal outputs belong to each procedure. Generic type names are resolved in the scope of the procedure that uses them. Imported procedures expose their fully resolved signatures.

A logical module binds a C provider with an ordinary logical signature. The binding is private by default. Prefix it with `pub extern c` to let direct importers call the bound procedure. For example, `extern c parse(job) -> width size ! failure = ff_parse` takes one live word and publishes width and size on success or failure on refusal when the module declares `places: word`. An explicitly positioned vacant argument keeps its ABI position among live inputs. A failure-only result can use a named place type or the module default. The C provider must return normally. The optional `noescape`, `threadsafe`, `threadsafe noescape` and `transfer` contracts select the corresponding Core foreign calling convention. A host grants the declaring module authority to use these symbols. Direct calls and provider aliases use the same argument order and success and refusal places as the Core declaration.

<a id="resolved-frame-calls"></a>
A logical call uses the signature visible at its call site. The frontend
resolves local declarations, imported procedures and foreign bindings
before elaborating the body. A namespace abbreviation such as
`advance` for `lane_advance` uses the declaring file and its direct
imports. A fully spelled public name can resolve through the linked
compilation unit. A package uses its declared import aliases.
The frontend substitutes concrete type arguments and binds
inputs in declaration order. Supply an edited place with `edit place`, a
consumed place with `move place`, and a projected borrow with
`&record.field`. A returned view keeps its origin in the corresponding
caller argument. A tuple binding receives results in the order named by
`->`, including a consumed input that the callee returns. A direct
`return pair(x)?` forwards the results to the caller's declared
destinations in that order. A generic call infers temporary storage
types by matching the formals to known argument and destination
types. A concrete type argument supplies missing type information.

```vive
places: word
pub extern c select_vps job id -> present base layers = ff_hsei_select_vps
```

In an importing module, `present, first, last = select_vps(job, id)?`
supplies the two live inputs and binds three results. Each fresh
destination gets the corresponding result type. A definition of
`select_vps` with the same logical signature accepts the same call.
Authorizing the foreign provider requires a grant for its declaring
module. [HEVC bindings](../../ports/ffmpeg/h26x/hevc_cbs_sei/state.vive)

Refusal selects the places listed after `!`. A taken input named there
remains at the supplied place. When a fresh output is live on both
exits, the bound destination receives its refusal value before
propagation. For example, `first, second = pair(x)?` publishes both
destinations on refusal if `pair` declares `-> low high ! low high`.
To name a refusal-only output or select both continuations explicitly,
use a physical call with every frame operand.
[Output ordering, returned borrows and refusal](../../core/tests/integration/source_forms/logical_calls.vive)

A literal table can derive row boundaries for a logical caller. For example, `private table octets u8 offsets ends u16` defines ordinary private lookup procedures for the payload and its endpoints. Consecutive endpoint lookups delimit one encoded fragment. [Core literal tables](../../core/spec/SPEC.md#vc-016)

An explicit frame call can forward a contiguous run of same-named places. In `invoke send(header, .., written) ?`, the first and last operands are explicit. The caller supplies each intervening place under the corresponding formal name. Locals and scoped field bindings obey ordinary lexical lookup. `invoke send(..) ?` forwards the entire named frame.

In a logical procedure, the offset and count in a frame call such as `invoke put(packet[16,keys],packet[at,values -% prefix],revision)?` are word expressions. The caller evaluates the coordinates once in source order under its own arithmetic mode. If a later coordinate edits an earlier input, the earlier value is preserved. A checked expression failure uses the caller's current failure continuation. Core checks the resulting windows before entering the callee. A bounds failure takes the call's refusal edge without transferring its arguments. The same rules apply when a visible callee lets the statement omit `invoke`. [Arithmetic and evaluation order](../../core/tests/integration/source_forms/logical_calls.py)

A logical call in an expression can forward any one contiguous run of matching input names. In `next = read(.., width)?`, lookup binds the prefix to the caller's places in the callee's input order. The receiving logical signature supplies each forwarded place's edit or move mode. Explicit operands retain their own modes and evaluation order. The call still publishes its result and refusal payload through the enclosing expression. A standalone call with an explicit edit, move or borrow operand can use this input convention. Standalone `invoke`, `try` and explicit branch continuations forward the whole physical frame, including result places.

In an indented logical procedure, a standalone operation can separate its places by whitespace. For example, `select.eq tag mode 0 cold hot` has the same operands as `select.eq(tag, mode, 0, cold, hot)`. The same rule applies to `invoke send header .. written ?`. A selector or byte window stays attached to its place. An explicit successor stays after the last operand. Parentheses group expression arguments and empty argument lists. Static rows apply this syntax to the authored operands before substituting their values.

When an ordinary procedure signature is visible in the current module or a direct import, a statement can omit `invoke` if its operands contain a forwarded range or it names the success or refusal continuation. For example, `insert(..) else retained` uses the physical frame, and `if try insert(..)` branches on the actual call outcome. A range inside a borrowed view argument remains part of that expression. An ordinary value call uses its declared input modes and results. The explicit `invoke` form also reaches Core providers whose signatures are unavailable to the logical frontend. A bare name in a vacant formal position can introduce a local at that call. Its type comes from the visible frame, including explicitly substituted type arguments. When a generic result type is still undetermined, supply a place type or the type arguments. An anchored result names its caller’s actual root. An anonymous `_` still discards one eligible scalar result. Repeated discards each have their own storage. Core checks which results are live on success and refusal. For example, after `invoke split(input, first, second) else short`, the `short` handler can read `first` only if the callee’s refusal frame includes it. A statement such as `split(x, high, low)?` also selects its physical frame when every formal is present and at least one is a vacant destination. Its physical operands bind in declaration order, including places published on refusal. A call supplying only live inputs keeps the expression convention. Grouped or hidden physical frames can use `invoke` explicitly.

A borrow can be bound or returned as a value. In `needle = &key`, the frontend infers the reference type from the local place. In `return &visit.key`, the declared result supplies the reference type and the Core checker verifies its loan origin. A field read such as `tag = bucket.hash` reads the scalar value. Field visibility and the right to duplicate the value come from the record declaration. An explicit local reference type can supply the field type when the declaration lives in an imported module. A private record anchored to an immutable view can own several positions on that exact view alongside ordinary stored state. The checker validates each field’s origin on both construction and destructuring.

For a mutable byte view, `dst.write(at, src)?` copies bytes in ascending source order and returns the first unwritten offset. An offset past the end refuses before writing. A short destination retains the prefix that fit and takes the ordinary refusal edge. An empty source succeeds at any offset through the end of the view. Byte literals use their exact decoded bytes, including embedded zeroes.

A field sequence reads or writes consecutive packed words beginning at a byte offset. For example, `read src[at] u16le(channels) u32le(rate, average)` reads two, four and four bytes into those places. `write dst[at] u16le(channels) u32le(rate, average)` writes the same layout. The frontend evaluates the starting offset once, even when a read later replaces that place. Each field is checked before publication. A short buffer takes the current refusal continuation and retains all earlier complete fields. A read destination must be a writable word place. An unannotated local destination acquires the word type from the layout. An editable word offset, as in `read src[edit pos] u8(tag) u16be(size)`, advances by the width of each field immediately after that access succeeds. If the second field is short, the caller sees the first field and its updated cursor. A write value observes the cursor at its own field. A read destination must be distinct from the edited cursor.

An operation can supply the condition of an `if`, `while` or `until` with `try`. For example, `while try invoke map_drain_next(..)` enters the body with the returned key and value. On refusal it exits the loop with the drain in its declared state. `if try slots.has(cells, pos)` takes the occupied branch on success and the vacant branch on refusal. Each condition executes its operation once. The Core checker validates both continuations and their live places. An explicit fault keeps its ordinary unwind behavior.

A logical match over a named byte view accepts exact quoted byte strings and a final default arm. Matching includes the length and every byte, including embedded zeroes. The first equal arm executes. Empty views match `""`. The view may be mutable. A guard can test several predicates in order, as in `guard start <= end, end <= src.len else short`. The first false predicate takes the named refusal edge. Effects from earlier predicates remain observable. A failure while evaluating a predicate follows its own continuation. Word and byte matches can give several literals the same arm. For example, `2 | 5 | 6 => 1` selects one result for three color-space identifiers, and `"Blob" | "Boolean" => 1` classifies either type name. The subject is evaluated once, the first matching arm runs once, and the default occupies its own arm.

Logical procedures use checked word arithmetic by default. A file can select `arithmetic wrapping` or `arithmetic checked` for subsequent logical procedure bodies. The setting applies to unary minus, addition, subtraction, multiplication and shifts, including compound assignments. Wrapping operations use unsigned 64-bit results modulo 2⁶⁴ and take the shift count modulo 64. The explicit wrapping operator forms retain their meaning in either setting. Division by zero, byte bounds, call outcomes and ownership keep their existing checking rules. An imported procedure follows the setting in its own source file.

A header can pin the body to `[checked]` or `[wrapping]` immediately after its name, type parameters and optional `cold`. For example, `fn next [wrapping] (n:word) -> r:word = n + 1` returns zero for the largest word. The override applies to that procedure, including its lexical closures, and leaves subsequent procedures alone. It has no ABI effect. The [batch editor](../EDITING.md) preserves the resolved mode when moving a procedure between files.

In a logical body `drop(x, y)` and `drop x, y` perform the same ordered disposals. The same rule applies to `clear`. A parenthesized call to a declared procedure of that name retains its usual call meaning.

A frame guard tests a word predicate. `guard i < limit;` takes the procedure’s error exit when the test fails. `guard i < limit else exhausted;` sends failure to a local label. `guard i < limit -> inside, exhausted;` names both successors. In all three forms the operands are evaluated once. Checked assignment publishes its destination after the right-hand side succeeds, including when the destination occurs in the expression.

Ordinary value modules may include a physical `proc` with live word or view inputs and one fresh word on success. It uses the ordinary expression call convention. Use a logical `fn` or a frame module for other physical signatures. A frame module may import another physical file, including a file containing ordinary Surface source. A package can bind a frame module's definitions to its shared logical interface and checks the physical entry and exit sets against that interface.

Physical declarations use Core's existing carrier types, ownership and requirement inference. Word expressions and structured control in a physical body lower to ordinary Core operations. The declared frame can carry several borrowed inputs, multiple results, or no value result. The caller still has to satisfy Core's aliasing, liveness and capability rules at each operation. Target-specific instructions and foreign calls retain their existing provider, target and trust boundaries. [VC-001](#vc-001) · [VC-006](#vc-006) · [VC-013](#vc-013)

## Implemented scalar development profile

**Scalar-0** is the value-function profile of `./surface/vive`. It has nominal word domains, Bool, records, alternatives, control flow and provider-backed resources. Standalone execution and native export select different interfaces. Standalone scalar execution resolves Core provider imports relative to its generated temporary unit and grants no foreign authority.

A standalone generated Core `main` binds the supplied inputs, checks domain contracts and uses Core's public executable admission. A private terminal `err` path transports a scalar trap; Surface has no recovery handler for it. The native development executable reports Core observation JSON, including `status: err` for a trap, and exits zero after a completed observation. The Surface `run` command maps this to `status: trap` and exit 1. Host transport errors, tool failures and timeouts are distinct from language traps.

Package callable discovery uses the admitted source/artifact route in
[S-TOOL-002](#s-tool-002); it projects logical contracts without native symbols
or required definition bodies.

`check` performs Surface semantic checks; with `--core-library` it also queries and checks that Core dependency, without admitting the generated client; `emit-core` emits inspectable source and optional source maps. `run` and `build` require actual Core checking/admission. Native `build` uses the existing C renderer/runtime with observation support at `-O0` or `-O2`. These artifacts include diagnostic/runtime costs and are not production footprint measurements. The development frontend is compiled with the Lean toolchain in `core/lean-toolchain`. Native programs execute the generated Core workers.

For scalar-only signatures, `emit-core-export` emits a typed-storage procedure named `surface_export` by default with runtime word parameters and one result. Copyable outcome boundaries use S-OUTCOME-006 and the result transport below. Core's `nativeC export` checks and emits the callable C entry. Its arguments follow Surface parameter order, followed by a valid, aligned, writable `uint64_t *result`. Success returns true and writes the scalar value; a trap returns false without changing the caller's result. A successful Bool false is true with result zero. The entry retains domain guards and uses no copied input buffer or result sentinel. It needs the Core runtime headers but no `runtime.c` linkage. This command emits source; native build automation and a generated Rust wrapper are not part of the command.

Callable emission accepts synchronous incoming `Bytes` and `Words` views, optional checked Core bindings and call-local half-open windows. The [selected capability](#s-library-003) determines which reads and edits are allowed. The standalone scalar command binds numeric inputs. For multiple host inputs, use an export or a program with an explicit host interface. [First borrowed-byte qualification](../tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md)

S-EXPORT-001 permits an explicit emitted entry name. S-OWNER-007 through S-OWNER-011 describe private units that forward views and duties through complete contracts, continuations and nested calls. They do not grant native owning transport.

`emit-core-export --calls shared` emits a reachable function once. The inline and automatic strategies can select sharing without changing its contract. [Call planning](#s-build-006)

For a scalar `Result[A,B]` each payload is a scalar contract. See [compound outcomes](#s-outcome-008) for aggregate payloads. `check`, `api` and `emit-core-export` support it; standalone `emit-core`, `run` and `build` reject Result entries, but scalar entries may match a Result helper. Both call strategies support scalar helpers inside payloads, direct forwarding with `return helper(args);` for identical Result contracts, exhaustive matching under S-RESULT-003, copyable Result locals under S-RESULT-004, and exact-error postfix propagation under S-RESULT-005. The callable signature has two distinct, valid, aligned, writable result pointers, in **tag, payload** order: true publishes `0,value` for `Ok(value)` or `1,error` for `Err(error)`. Both are ordinary returns. False transports a trap and leaves both caller outputs untouched. Single-scalar exports keep their existing ABI. The [independent corpora](../tests/results/README.md) exercise the actual Surface-to-Core-to-native route; this representation remains a development choice.

Value functions admit closed nominal `sum` declarations whose alternatives carry ordered payloads. They support contextual construction, exact-contract forwarding, independent local copies, whole-value assignment and exhaustive matching under S-OUTCOME-001 through S-OUTCOME-004. Both callable strategies publish a declaration-order tag followed by enough words for the largest alternative; inactive words are zero. Scalar standalone clients may consume an outcome helper, while standalone entries with outcome inputs or results remain unsupported. Explicit public copyable inputs follow S-OUTCOME-006. Private copyable outcome parameters follow S-OUTCOME-005, with exact inference under S-INFER-002. A helper MUST NOT share an alternative name of its own outcome return type, including `Ok` or `Err` for a Result; rename such a helper. Existing scalar helper names and domain conversions keep their contextual meaning.

Value functions use a word-based numeric transport. Typed logical procedures also support explicitly laid-out numbers, aggregates and returned loans. No global file count, import depth, syntax size or generated-frame limit is part of this language profile. Execution fuel, host memory and native toolchain limits still apply.

`api FILE` reports public contracts and declared named sums. `api FILE --entry NAME` selects one public function, the numeric domains needed by its parameter/result payloads and, when applicable, each named input/result's ordered `sums` definition. Both retain the profile, module and canonical contract fingerprint. A private or unknown selection rejects. Selected fingerprints ignore unrelated declarations and function bodies; changing a named result's alternative order changes its tag assignment and fingerprint. Scalar/Result metadata is unchanged when the response contains no named sum. Checking still validates the complete source. This is bounded contract retrieval, not body-level incremental compilation.

S-LIBRARY-005 adds a bounded development host-input profile through explicit
`view order:host Order` parameters and one checked Core provider. Source
checking, closed API/context retrieval and callable Core emission are implemented.
A bounded guarded Reference/native replay, provider/editor freshness,
target product preservation and separate ABI/behavior mutation controls pass.
The [Source-owned ordering policy](../tests/host-ordering/algorithm/CONTRACT.md)
also passes its first 36 histories through 72 Reference and 144 native
observations using six transparent accessors. Both emission requests produce
identical Rust; this is one implementation. A separate six-wrapper cohort passes
16 literals plus a Count entry boundary through 34 Reference/68 native
observations. Fourteen controlled-provider histories add 28 Reference/56 native
observations for domains, short circuits and ordinary errors. Six asymmetric
argument-role cases and ten Core-admitted routing mutants are scored separately.
Three binding variants now pass 24 exact refusals with preserved products,
eight Core admissions/eight snapshots and one separate direct-Core full-word
Reference ordinary error; no Source runtime or native observation is added.
Broader wrong-policy, backend-extension and complete cost gates remain open; four earlier admitted cases have admission-only evidence. Parsing or checking
does not grant construction or native target authority; bounded direct fields
require S-LIBRARY-006. The
[frozen trial and baseline](../tests/host-ordering/README.md) remain distinct from
this implementation and from the earlier Core-only runtime controls.

The [test plan](../TESTING.md) requires independent source/oracle expectations and actual Surface → Core admission/reference → C → native output. [Standalone scalar evidence](../../docs/spec/results/surface-scalar.json), [direct export evidence](../../docs/spec/results/surface-exports.json) and [named-outcome evidence](../../docs/spec/results/surface-structured.json) retain their actual source, Core, toolchain, inputs and results. They are finite differential/mutation evidence, not a Surface/Core correspondence theorem. The existing five S0 examples remain grammar fixtures; supported scalar, Result and named-outcome corpora have separate semantic and execution evidence.

## A complete source example

This S0 module computes the triangular number of a bounded count. It contains no machine-width choice and no low-level branch labels. `:=` introduces a binding; `=` updates an existing place. These spellings form this candidate, subject to the authoring comparison.

```vive
module spec.triangle;

domain Count = 0..20;
domain Total = 0..210;

pub sum_to(n: Count) -> Total {
    i := 0;
    total := 0;
    while i < n {
        i = i + 1;
        total = total + Total(i);
    }
    return total;
}
```

The input contract bounds `n`; the comparison supplies `i`'s domain, and the return supplies `total`'s domain. `Total(i)` is an explicit domain conversion. Every intermediate value must satisfy its resolved contract. A [hand-authored Core counterpart](../../core/spec/examples/sum.vive) supplies a concrete integration fixture. It is not the output of a Surface compiler.

## Source text and grammar

<a id="s-lex-001"></a>
**S-LEX-001 - Tokens.** Source MUST be valid UTF-8. S0 identifiers use ASCII letters or underscore followed by ASCII letters, digits or underscore. Case is significant. Whitespace separates tokens; it does not create blocks. `//` comments end at newline. `/*` comments end at the next `*/` and do not nest. Comments and string contents do not contribute keywords. The lexer chooses the longest token.

`INT` is a decimal integer or `0x` hexadecimal integer; underscores may occur only between digits. A leading minus is a separate operator. `FLOAT` contains a decimal point with digits on both sides, or an exponent `e`/`E` with optional sign and digits. A dot followed by another dot starts a range rather than a float. `STRING` uses double quotes, valid Unicode scalars and escapes `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, `\u{hex}`. Invalid escapes, surrogates and values above `0x10FFFF` are errors. There is no implicit Unicode normalization.

Words quoted in the grammar are reserved except the contextual operation words `core`, `drop`, `exchange`, `both`, `ok`, `err`, `keep` and `replace`. They retain their identifier meaning outside the qualifier/action positions of S-OWNER-009 through S-OWNER-012; the literal Boolean words remain reserved. Library names and built-in type names are resolved names, not additional lexical keywords. Semicolons terminate simple statements and the indicated declarations. There is no automatic insertion, implicit line continuation rule or silent spelling correction. Braces delimit blocks.

The EBNF uses quoted terminals, comma for concatenation, `|` for alternatives, `[ ]` for optional terms and `{ }` for repetition. Parentheses group grammar expressions. Uppercase lexical classes are defined above. This grammar is also maintained as [grammar.ebnf](grammar.ebnf).

<!-- grammar:start -->
```ebnf
(* Surface S0. See the profile rules for admission and operation semantics. *)
program = value-program | frame-module | logical-program ;
logical-program = logical-declaration, { logical-declaration } ;
logical-declaration = logical-type-decl | "import", ( "proc", CORE-NAME | frame-word ), NEWLINE
                    | "namespace", [ CORE-NAME ], NEWLINE
                    | "fragment", CORE-NAME, "(", [ CORE-NAME, { ",", CORE-NAME } ], ")", NEWLINE,
                      INDENT, logical-line, { logical-line }, DEDENT
                    | family-member
                    | "family", CORE-NAME, "(", CORE-NAME, { ",", CORE-NAME }, ")", NEWLINE,
                      INDENT, family-member, { family-member }, DEDENT
                    | "instantiate", CORE-NAME, "(", family-constant, { ",", family-constant }, ")", NEWLINE
                    | "static", "for", family-parameters, "in", family-rows,
                      NEWLINE, INDENT, logical-program, DEDENT ;
family-member = logical-procedure | logical-provider | "arithmetic", ( "checked" | "wrapping" ), NEWLINE
                    | "places", ( ":", frame-word | typed-names, { ",", typed-names } ), NEWLINE
                    | "signature", CORE-NAME, logical-signature, NEWLINE ;
typed-names = CORE-NAME, { CORE-NAME }, ":", frame-word ;
family-parameters = CORE-NAME | "(", CORE-NAME, { ",", CORE-NAME }, ")" ;
family-rows = "[", [ family-row, { ",", family-row } ], "]"
            | "[", NEWLINE, { family-row, ",", NEWLINE }, [ family-row, NEWLINE ], "]" ;
family-row = family-constant | "(", family-constant, { ",", family-constant }, ")" ;
family-constant = CORE-NAME | INT | STRING ;
value-program = "module", path, ";", { import-decl }, { declaration } ;
(* Package interfaces and implementation files accept these additional declarations. *)
package-definition = "implements", IDENT, "(", [ IDENT, { ",", IDENT } ], ")", block ;
package-signature = [ "pub" ], IDENT, "(", [ arguments ], ")", "->", result-type, [ effects ], [ "exits", package-exit, ",", package-exit ], ";" ;
package-exit = ( "ok" | "err" ), [ "(", [ IDENT, { ",", IDENT } ], ")" ], "=", IDENT, [ "(", [ IDENT, { ",", IDENT } ], ")" ] ;
import-decl = "import", ( path | STRING ), [ "as", IDENT ], ";" ;
declaration = braced-declaration | projection-group | [ "pub" ], ( domain-decl | alias-decl | record-decl | sum-decl | resource-decl | function | forwarding-decl | operation-body-decl | lexical-operation-decl | constant | interface-decl | implementation ) ;
projection-group = "core", "{", IDENT, { ",", IDENT }, "}", "->", type, ";" ;
domain-decl = "domain", IDENT, "=", signed-integer, "..", signed-integer, ";" ;
alias-decl = "type", IDENT, [ parameters ], "=", type, ";" ;
signed-integer = [ "-" ], INT ;
record-decl = "record", IDENT, [ parameters ], "{", { field }, "}" ;
resource-decl = "resource", IDENT, [ parameters ], [ "using", IDENT ], ";" ;
field = [ "pub" ], IDENT, ":", type, ";" ;
sum-decl = "sum", IDENT, [ parameters ], "{", variant, { ",", variant }, [ "," ], "}" ;
variant = IDENT, [ "(", type, { ",", type }, ")" ] ;
parameters = "[", parameter-type, { ",", parameter-type }, "]" ;
parameter-type = IDENT, [ ":", type, { "+", type } ] ;
type = "host", path | path, [ "[", type, { ",", type }, "]" ] | "(", [ type, { ",", type } ], ")" ;
result-type = type | variant, "|", variant, { "|", variant } ;
function = IDENT, [ parameters ], "(", [ arguments ], ")", [ "->", result-type ], [ effects ], ( block | ";" | core-binding ) ;
core-binding = "=", IDENT, [ "[", IDENT, { ",", IDENT }, "]" ], ";" ;
forwarding-decl = IDENT, "=", IDENT, ".", IDENT, "(", [ literal-binding, { ",", literal-binding } ], ")", ";" ;
literal-binding = IDENT, ":", forwarding-literal ;
forwarding-literal = INT | "true" | "false" | "(", forwarding-literal, ")" ;
operation-body-decl = IDENT, "=", "core", ".", IDENT, "(", [ word-binding, { ",", word-binding } ], ")", ( operation-body, [ "else", operation-body ] | "else", operation-body ) ;
word-binding = IDENT, ":", INT ;
operation-body = "{", { operation-action }, ( operation-return | operation-call ), "}" ;
operation-return = "return", "(", [ operation-result, { ",", operation-result } ], ")", ";" ;
operation-result = IDENT, [ ":", ( INT | IDENT ) ] ;
operation-call = [ "core", "." ], IDENT, "(", [ role-binding, { ",", role-binding } ], ")",
                 ( "both", operation-body | operation-body, "else", operation-body ) ;
role-binding = IDENT, ":", IDENT ;
lexical-operation-decl = IDENT, "(", [ incoming-role, { ",", incoming-role } ], ")", "=", "core", ".", IDENT,
                         "(", [ word-binding, { ",", word-binding } ], ")", lexical-body, "else", lexical-body ;
incoming-role = IDENT, ":", IDENT, ".", IDENT, "(", IDENT, ")" ;
lexical-body = "{", ( lexical-call, lexical-body, "else", lexical-body | "return", lexical-call, ";"
                     | "return", ( "ok" | "err" ), "(", [ IDENT, { ",", IDENT } ], ")", ";" ), "}" ;
lexical-call = [ "core", "." ], IDENT, "(", [ role-binding, { ",", role-binding } ], ")" ;
operation-action = IDENT, ":=", INT, ";" | "drop", "(", IDENT, ")", ";"
                 | "exchange", "(", IDENT, ",", INT, ",", IDENT, ")", "else", "{", "}" ;
arguments = argument, { ",", argument } ;
argument = [ mode ], IDENT, [ ":", type, [ "@", IDENT ] ] ;
mode = "view" | "edit" | "take" ;
effects = "!", "{", [ effect, { ",", effect } ], "}" ;
effect = path | "spawn" | "unsafe" ;
constant = "const", IDENT, ":", type, "=", expression, ";" ;
interface-decl = "interface", IDENT, [ parameters ], "{", { function }, "}" ;
implementation = "impl", type, "for", type, "{", { function }, "}" ;
block = "{", { statement }, "}" ;
statement = host-capture | failure-binding | outcome-binding | record-binding | binding | assignment | return | conditional | loop | count-iteration | iteration | match | scope
          | "break", ";" | "continue", ";" | "unsafe", block | expression, ";" ;
outcome-binding = IDENT, [ "(", pattern-binding, { ",", pattern-binding }, ")" ], ":=", expression, "else", block ;
record-binding = "(", pattern-binding, ",", [ pattern-binding, { ",", pattern-binding }, [ "," ] ], ")", ":=", expression, ";" ;
failure-binding = "using", ( "keep" | "replace" ), IDENT, ":=", expression, ";" ;
binding = [ "using" ], IDENT, [ ":", type ], ":=", expression, ";" ;
host-capture = "view", IDENT, ":=", expression, ";" ;
assignment = place, "=", expression, ";" ;
place = IDENT, { ".", IDENT | "[", expression, "]" } ;
return = "return", [ expression ], ";" | returned-match ;
returned-match = "return", "match", expression, "{", returned-arm, { returned-arm }, "}", ";" ;
returned-arm = pattern, "=>", expression, ";" ;
match-value = "match", expression, "{", match-value-arm, { match-value-arm }, "}" ;
match-value-arm = IDENT, [ "(", pattern-binding, { ",", pattern-binding }, ")" ], "=>", expression, ";" ;
conditional = "if", expression, block, [ "else", ( block | conditional ) ] ;
loop = "while", expression, block ;
count-iteration = "for", IDENT, "in", "0", "..", expression, block ;
iteration = [ "parallel" ], "for", [ mode ], IDENT, [ ",", IDENT ], "in", expression, block ;
match = "match", expression, "{", arm, { arm }, "}" ;
arm = pattern, "=>", ( block | return ) ;
pattern = "_" | INT | "true" | "false" | path, [ "(", pattern-binding, { ",", pattern-binding }, ")" ] ;
pattern-binding = IDENT | "_" ;
scope = "scope", IDENT, block ;
expression = prefix, { binary-op, prefix | "in", ( STRING | "[", [ INT, { ",", INT } ], "]" | prefix, "..", prefix ) } ;
prefix = { "!" | "-" | "await" | "move" | "edit" | "&" }, postfix ;
postfix = primary, { "(", [ call-arguments ], ")" | ".", IDENT | "[", expression, "]" | "?" } ;
call-arguments = call-argument, { ",", call-argument } ;
call-argument = [ IDENT, ":" ], expression | ".." (* logical calls only *) ;
primary = INT | FLOAT | STRING | "true" | "false" | path | "if", expression, "then", expression, "else", expression
        | "(", [ expression, { ",", expression } ], ")"
        | "[", [ expression, { ",", expression } ], "]"
        | "spawn", IDENT, block | match-value ;
binary-op = "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">="
          | "+" | "-" | "*" | "+%" | "-%" | "*%" | "/" | "%" | "<<" | ">>" | "<<%" | ">>%" | "&" | "^" | "|" | ".." ;
path = IDENT, { ".", IDENT } ;
(* IDENT, INT, FLOAT and STRING are lexical classes defined by S-LEX-001. *)


(* S-FRAME-001. CORE-NAME is a physical symbol. Backticks quote one symbol.
   Core interprets the assembled operands, including type arguments, windows,
   frame groups and grants, according to the receiving declaration or opcode. *)
frame-module = "frame", "module", path, ";", { frame-declaration } ;
frame-declaration = braced-declaration | [ "private" | "policy" ], ( frame-procedure | frame-import | frame-directive ) ;
frame-import = "import", ( STRING | frame-word ), [ "as", CORE-NAME ], ";" ;
frame-procedure = "proc", frame-word, [ "cold" ], "(", [ frame-formal, { ",", frame-formal } ], ")",
                  "ok", frame-arguments, "err", frame-arguments, frame-block ;
frame-formal = [ "val" ], frame-word ;
frame-directive = frame-word, frame-arguments, ( ";" | "{", { frame-word, frame-arguments, ";" }, "}" ) ;
frame-arguments = "(", [ frame-argument, { ",", frame-argument } ], ")" ;
frame-argument = [ "edit" | "move" | "take" | "&" ], frame-word | expression | ".." | "group", frame-arguments
               | frame-word, "[", expression, ",", expression, "]" ;
frame-word = frame-part, { frame-part } ;
frame-part = CORE-NAME | INT | STRING | FLOAT | ":" | "." | "?" | "=" | "@" | "%" | "|" | "-"
           | "->" | "+" | "*" | "/" | ".." | "&"
           | "<", frame-word, { ",", frame-word }, ">"
           | "[", frame-word, { ",", frame-word }, "]" ;
frame-block = "{", { frame-statement }, "}" ;
frame-statement = logical-statement | frame-local | frame-exit | frame-conditional | frame-guard | "while", expression, frame-block
                | "goto", CORE-NAME, ";" | CORE-NAME, ":" | frame-block | assignment
                | CORE-NAME, ":=", expression, ";" | frame-operation ;
frame-guard = "guard", expression-list, [ "else", CORE-NAME | "->", CORE-NAME, ",", CORE-NAME ], ";" ;
logical-procedure = [ "private" | "policy" ], "fn", frame-word, [ "cold" ], [ progress ],
                    [ "[", ( "checked" | "wrapping" ), "]" ],
                    ( logical-signature | logical-frame-states | ":", CORE-NAME ),
                    ( "=", logical-value, NEWLINE | NEWLINE, INDENT, logical-statements, DEDENT ) ;
logical-provider = [ "pub" ], "extern", "c", [ provider-mode ], frame-word,
                   ( logical-signature | ":", CORE-NAME ), "=", CORE-NAME, [ "via", frame-word ], [ provider-effect ], NEWLINE ;
logical-signature = ( "(", [ logical-group, { ",", logical-group } ], ")"
                    | logical-group, { [ "," ], logical-group } ),
                    [ "->", logical-group, { ",", logical-group } ],
                    [ "!", logical-error, { [ "," ], logical-error } ] ;
logical-error = CORE-NAME, [ ":", frame-word ] ;
logical-frame-states = "(", frame-states, ")", [ "->", frame-states ], [ "!", frame-states ] ;
frame-states = frame-state, { ",", frame-state } ;
frame-state = "%", CORE-NAME, [ ".", CORE-NAME ] ;
logical-group = [ "edit" | "take" | "val" | "?" ], CORE-NAME, { CORE-NAME }, [ ":", frame-word ] ;
logical-statements = { logical-line | logical-control } ;
expression-list = expression, { ",", expression } ;
logical-value = expression ;
logical-field-offset = "edit", CORE-NAME | expression ;
logical-field-group = CORE-NAME, "(", expression-list, ")" ;
logical-condition = expression | "try", ( [ call-policy ], frame-word, frame-arguments | parallel-call ) ;
logical-line = ( "let", logical-group, { ",", logical-group } | parallel-call, [ frame-successors | "either" ] | [ call-policy ], frame-word, frame-word, { frame-word }, [ frame-successors ]
                 | "expand", CORE-NAME, "(", [ family-constant, { ",", family-constant } ], ")"
                 | ( "read" | "write" ), CORE-NAME, "[", logical-field-offset, "]", logical-field-group, { logical-field-group }
                 | place, { ",", place }, "=", ( expression-list | logical-value ), [ "or", "return", [ expression-list ] ]
                 | CORE-NAME, "=", CORE-NAME, "=", { CORE-NAME, "=" }, expression
                 | place, binary-op, "=", expression
                 | [ call-policy ], frame-word, frame-arguments, [ frame-successors | "either" | "or", "retry" ]
                 | "guard", expression-list, [ frame-successors ]
                 | "if", logical-condition, ( "return" | "fail" ), [ expression-list ]
                 | "return", [ expression-list ] | "fail", [ expression-list ]
                 | "on", "fail", ( "return", [ expression-list ] | "goto", CORE-NAME | frame-word, frame-arguments, [ "either" ] )
                 | ( "drop" | "clear" ), CORE-NAME, { ",", CORE-NAME }
                 | "until", logical-condition | "goto", CORE-NAME | CORE-NAME, ":" | logical-value ), NEWLINE ;
logical-control = ( "on", "fail" | "with", ( "edit" | "move" ), CORE-NAME, [ "as", logical-field-bindings ]
                    | "retry" | "repeat", [ expression ] | "if", logical-condition | "else" | "while", logical-condition
                    | "for", CORE-NAME, "in", expression
                    | "static", "for", family-parameters, "in", family-rows
                    | "static", "if", [ "!" ], ( "true" | "false" | CORE-NAME ) ),
                  NEWLINE, INDENT, logical-statements, DEDENT
                | "match", expression, NEWLINE, INDENT, logical-arm, { logical-arm }, DEDENT ;
logical-field-bindings = CORE-NAME, { CORE-NAME } | { CORE-NAME }, "..", { CORE-NAME } ;
logical-arm = ( INT, { "|", INT } | STRING, { "|", STRING } | "_" ), "=>", ( logical-line | NEWLINE, INDENT, logical-statements, DEDENT ) ;
frame-local = "let", frame-local-place, { ",", frame-local-place }, ";" ;
frame-local-place = CORE-NAME, [ "?" ], [ ":", frame-word ], [ "=", expression ] ;
frame-conditional = "if", logical-condition, frame-block, [ "else", ( frame-block | frame-conditional ) ] ;
frame-exit = "return", ( "ok" | "err" ), [ "(", [ frame-output, { ",", frame-output } ], ")" ], ";" ;
frame-output = [ CORE-NAME, "=" ], ( expression | "move", "(", CORE-NAME, ")" ) ;
frame-operation = [ call-policy ], frame-word, frame-arguments, [ frame-successors | "either" | "or", "retry" ], ";" ;
frame-successors = "?" | "else", CORE-NAME | "->", CORE-NAME, { ",", CORE-NAME } ;

(* S-FRAME-002. Logical places, signatures and exits are shared by both
   module styles. A declaration may also name a Core operation directly. *)
integer-type = "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" ;
range-type = "range", "<", signed-integer, ",", signed-integer, [ ",", integer-type ], ">" ;
array-type = "array", "<", place-type, ",", INT, ">" ;
object-view = ( "view" | "mutview" ), "<", place-type, ">" ;
place-type = integer-type | range-type | array-type | object-view
           | place-path, [ "<", place-type, { ",", place-type }, ">" ] ;
place-path = CORE-NAME, { ".", CORE-NAME } ;
place-parameters = "<", place-parameter, { ",", place-parameter }, ">" ;
place-parameter = CORE-NAME, [ ":", CORE-NAME ] ;
place-name = CORE-NAME, [ place-parameters ] ;
record-layout = [ "repr", "C" ], [ "align", INT ], [ "allocator", "c", CORE-NAME, CORE-NAME ] ;
anchor = "anchored", place-type, [ "via", CORE-NAME ] ;
permissions = "derive", CORE-NAME, { CORE-NAME } ;
place-field = CORE-NAME, ":", place-type ;
place-case = CORE-NAME, [ "(", place-field, { ",", place-field }, ")" ] ;
logical-type-decl = indented-interface | indented-impl | indented-variant | [ "private" ], [ "mobile" ], ( "record" | "resource" ), place-name,
                    record-layout, [ anchor ], { place-field }, [ permissions ], NEWLINE
                  | "type", place-name, "=", place-type, NEWLINE ;
braced-declaration = [ "pub" ], ( braced-function | braced-type | braced-provider | braced-interface )
                   | braced-impl ;
braced-function = "fn", place-name, [ progress ], logical-signature, ( frame-block | "=", expression, ";" ) ;
braced-type = [ "mobile" ], ( "record" | "resource" ), place-name,
              record-layout, [ anchor ], [ permissions ], "{", { place-field, ";" }, "}"
            | [ "mobile" ], "variant", place-name, [ anchor ], [ permissions ],
              "{", place-case, { ",", place-case }, [ "," ], "}"
            | "type", place-name, "=", place-type, ";"
            | "dynamic", CORE-NAME, "=", place-type, ( ";" | "{", place-field, { ",", place-field }, [ "," ], "}" ) ;
braced-interface = "interface", CORE-NAME, "{", { interface-member }, "}" ;
interface-member = "type", CORE-NAME, ";" | "fn", CORE-NAME, [ progress ], logical-signature, ";" ;
braced-impl = "impl", [ place-parameters ], place-path, "for", place-type, "{", { impl-member }, "}" ;
impl-member = "type", CORE-NAME, "=", place-type, ";" | CORE-NAME, "=", frame-word, ";" ;
progress = "[", "deadlock_free", "]" ;
effect-path = place-path, "@", ( CORE-NAME | INT ), { ".", CORE-NAME } ;
call-policy = "invoke" | "isolated" | "permit", "[", [ effect-path, { ",", effect-path } ], "]" ;
provider-effect = "effect", "pure" | ( "effect" | "nowait" ), effect-path, [ ":", CORE-NAME ] ;
provider-mode = "noescape" | "threadsafe", [ "noescape" ] | "transfer" ;
braced-provider = "extern", "c", [ provider-mode ], place-name, logical-signature, "=", CORE-NAME, [ "via", frame-word ], [ provider-effect ], ";" ;
parallel-call = "parallel", frame-word, frame-arguments, "|", frame-word, frame-arguments ;
lexical-function = "let", CORE-NAME, [ ":", place-type ], "=", [ "move" ], "fn",
                   [ logical-signature ], frame-block, ";" ;
logical-statement = "match", expression, "{", place-arm, { place-arm }, "}" | lexical-function | parallel-call, [ frame-successors | "either" ], ";"
                  | ( "return" | "fail" ), [ expression-list ], ";"
                  | ( "break" | "continue" ), ";"
                  | "on", "fail", ( frame-block | frame-statement )
                  | "with", ( "move" | "edit" ), place-path, [ "as", logical-field-bindings ], frame-block
                  | "retry", frame-block | "for", CORE-NAME, "in", expression, frame-block
                  | place, { ",", place }, "=", expression-list, ";" ;

place-arm = CORE-NAME, [ "(", CORE-NAME, { ",", CORE-NAME }, ")" ], "=>", frame-block ;
indented-interface = "interface", CORE-NAME, NEWLINE, INDENT,
                     { ( "type", CORE-NAME | "fn", CORE-NAME, [ progress ], logical-signature ), NEWLINE }, DEDENT ;
indented-impl = "impl", [ place-parameters ], place-path, "for", place-type, NEWLINE, INDENT,
                { ( "type", CORE-NAME, "=", place-type | CORE-NAME, "=", frame-word ), NEWLINE }, DEDENT ;
indented-variant = [ "private" ], "variant", place-name, [ anchor ], "=",
                   CORE-NAME, { place-field }, { "|", CORE-NAME, { place-field } }, NEWLINE ;
```
<!-- grammar:end -->

<a id="s-expr-001"></a>
**S-EXPR-001 - Precedence.** From tightest to loosest: postfix calls/member/index/`?`; prefix `!`, `-`, `await`; `* / %`; `+ -`; `<< >>`; `&`; `^`; `|`; `..`; `< <= > >=`; `== !=`; `&&`; `||`. Arithmetic, numeric bitwise and shift operators associate left. Operators within either comparison precedence level do not chain: `a < b < c` and `a == b == c` require explicit grouping. Range operators likewise do not chain. Assignment is a statement. Operands, callees and arguments evaluate left to right; boolean conjunction and disjunction short-circuit. Named call arguments MUST follow positional arguments and MUST NOT repeat a parameter.

A range `a..b` is half-open: it visits `a` through `b - 1`, or no elements if `b <= a`. Iteration MUST NOT wrap its index. A pair or larger tuple uses commas; `()` is unit and `(x)` is grouping. Array literals are homogeneous and require an inferred or explicit element contract. An uncontextualized empty array is an error.

## Values, domains and representation

The prelude supplies `Unit` (one value, `()`), `Bool` (`true`/`false`), `Text` (valid UTF-8), `Bytes` (octets), `Option[T]` (`Some(T)`/`None`) and `Result[T,E]` (`Ok(T)`/`Err(E)`). Domain declarations supply runtime integers. Text equality compares its scalar sequence without implicit normalization; database collation and approximate numeric predicates are separate operations. Bytes equality compares length and octets. There is no universal null, truthiness or implicit text/bytes conversion.

`Span[T]`, collections and tasks are library types with access/dependency/ownership contracts. An array literal constructs the standard homogeneous `Vector[T]`, moving non-copy elements; it carries `alloc` and traps on allocation failure. A fallible constructor is used when recovery is required. No hidden allocator is introduced merely by an unconstrained number. Standard library availability is a target capability, not a promise that all these types already lower through the present Core profiles.

<a id="vc-001"></a>
### VC-001 - Meaning and representation

**Fixed integers.** The types `i8`, `i16`, `i32` and `i64` are signed. Their unsigned counterparts use `u`, including the octet `u8`. `word` remains distinct. `range<low,high>` selects the narrowest containing integer, signed when low is negative. `range<low,high,i32>` selects a particular containing representation. Endpoints are inclusive decimal integers. Empty and unrepresentable intervals refuse admission. Type identity includes the interval and representation. A full interval denotes its fixed integer.

A typed literal must fit. Checked arithmetic, shifts and casts preserve the destination on refusal. A zero divisor, unrepresentable result or invalid shift count refuses. Signed quotient truncates toward zero. Right shift of a signed value extends its sign. Comparisons and ordering respect signedness. Wrapping arithmetic, masked shifts and bitwise operations require a full integer domain. A native scalar export uses the declared width and signedness and checks restricted arguments. [Integer operations and examples](../../core/tests/integration/integers/README.md)

**Packed words.** Each unsigned field occupies 8, 16 or 32 bits, from the low end upward. Arithmetic wraps per field unless the operation saturates. Means use exact addition and round down for `avg` and up for `avg_up`. Logical shifts reduce a scalar count modulo the field width. Widening and packing name the narrower width. Reductions include all product bits and wrap at 64 bits. These total word operations have no memory effects. [Operation table](../../core/std/packed-words.md)

Write `lane.OP(a,b,k)` or `lane.OP(a,k)` with static width `k`. In a value function the operands and result use one unsigned full-word domain. An imported module named `lane` keeps its ordinary name resolution. In logical word expressions `<<%` and `>>%` mask the shift count modulo 64. Ordinary shifts remain checked.

A domain spanning the entire unsigned 64-bit word admits `+%`, `-%` and `*%`. Each returns the mathematical result modulo 2⁶⁴. These operators have the precedence of their checked counterparts. Other numeric domains retain their own overflow and range rules.

A normal readonly `Bytes` parameter exposes unsigned packed readings at a byte offset. For example, `Word(data.u32be[at])` reads four bytes in big-endian order. The other widths are 16, 24, 48 and 64 bits, each with `le` or `be` byte order. `Word(data[at])` reads one byte. Both the access and the conversion to the named domain are checked.

<a id="ordinary-scalar-view-libraries"></a>
**Ordinary scalar and view libraries.** These modules compose checked
Source operations. They do not add Core instructions, native grants or
implicit imports.

- [std.be](../std/be.vive) and [std.le](../std/le.vive) read or write
  unsigned 1-to-8-byte fields at offset zero of the selected view. Use a
  call-local window to select an offset. `read(view input:Bytes,width:Width)`
  returns `Result[Word,Error]`;
  `write(edit output:Bytes,width:Width,value:Word)` returns
  `Result[Width,Error]`. Each module's `Width`, `Word` and `Error` are
  distinct nominals. A short view returns `Err(0)`; a writer checks length
  before word fit, and returns `Err(1)` for a word that will not fit.
  Both refusals leave bytes unchanged. Success writes exactly `width`
  bytes in the named order, including zero padding. Invalid domain
  input or window geometry faults rather than returning an error tag.
  [Big-endian cases](../tests/stdlib/be/CONTRACT.md) |
  [Little-endian cases](../tests/stdlib/le/CONTRACT.md)
- [std.words](../std/words.vive) accepts an unsorted readonly `Words`
  view. `total(view input:Words)` returns its checked unsigned sum;
  overflow faults. `count(view input:Words,key:Value)` returns the
  number of matches. Both yield zero on empty input.
  `find(view input:Words,key:Value)` returns the first view-relative
  `Found(Index)` or ordinary `Missing`, not a trap. It is distinct from
  sorted [`std.search`](#s-library-044).
  [Independent word-view cases](../tests/stdlib/words/CONTRACT.md)
- [std.order](../std/order.vive) provides `min`, `max`, `same`, `less`
  and `within` over one inferred numeric domain. It uses that domain's
  comparison, including signed interpretation; it does not coerce
  different nominals. `within` is inclusive at both endpoints and is
  false for reversed bounds. These value functions add no comparator
  callback or effect. [Order cases](../tests/stdlib/order/QUALIFIED.md)

A value-returning procedure can use `return;` to take its ordinary failure exit. This exit produces no value. Pending owner duties follow the same cleanup obligations as other Surface failures. A full authored module uses its declared package or file entry contracts. A file-imported Core procedure can give its body in Surface and retain its physical frame and linker name. See [file-authored procedures](../../core/spec/SPEC.md#file-authored-procedures).

Core typed-storage libraries can return both words of an unsigned 64-bit product. Surface multiplication continues to check its intermediate result in the declared bounded domain. [Core word arithmetic](../../core/spec/SPEC.md#vc-001)

A value has a meaning, a contract restricting legal values, and a physical representation. Surface MUST keep these distinct. `domain Name = lo..hi;` declares a nominal bounded integer domain with inclusive bounds. Its bounds are compile-time integers and MUST satisfy `lo <= hi`. This declaration does not select a machine width, wire format, signed transport or allocator.

Integer literals are exact compile-time values until given a numeric context; this does not link a runtime bigint implementation. An unresolved runtime number is an error in S0. The compiler MUST NOT silently choose a machine-width default or an allocating exact-integer representation. Public numeric boundaries require declared contracts.

Ordinary bounded arithmetic checks intermediate results in the resolved domain. Overflow, zero division and invalid runtime domain conversion trap consistently across build profiles. A provably invalid constant is rejected before execution. Division truncates toward zero; remainder is `a - trunc(a/b)*b`. Cross-domain conversion is explicit. Literal operands can serve as operation constants without being independently stored domain values; stored, passed and returned values MUST fit.

Traps stop the computation under the host policy; they are distinct from recoverable outcomes and do not promise cleanup. Resource-sensitive code SHOULD use library operations returning checked outcomes when recovery is required. Explicit modular and saturating arithmetic are different operations, with named contracts. Optimizers MUST preserve intermediate failure observability.

S0's required numeric family is declared bounded integers. Exact runtime integers, decimal families, floating precision families, units and automatic compact storage remain named extensions requiring their own arithmetic, codec, layout and deployment contracts. No implementation may substitute Core's wrapping word arithmetic for checked Surface arithmetic without establishing that the checks are unnecessary or emitting the required guards. Core's typed `sext` and `sar` provide explicit-width signed transport and shifts, but do not by themselves implement Surface division, overflow or conversion rules.

Core admits `and`, `or` and `xor` on unsigned 64-bit words. Scalar-0 S-NUMERIC-003 uses these operations with explicit Source result guards and preserved operand evaluation. Core wrapping operations alone do not establish a valid Source result. [Core VC-001](../../core/spec/SPEC.md#vc-001)

Core typed storage provides `f32`, `f64` and `fp.*` operations with a separate native floating-environment boundary. Logical frame expressions use these operations at their declared precision. The scalar-0 profile lowers bounded integers and Bool through word-only Core exports. See [Core VC-007](../../core/spec/SPEC.md#vc-007) and [VC-013](../../core/spec/SPEC.md#vc-013). A logical frame can call a private ambient operation when it needs the native caller’s rounding mode, sticky flags or contraction settings. For example, `private ambient dot f32.expr x0*x1 + x2*x3` declares a four-input binary32 dot product. Invoke it with `invoke dot a b c d result ?` and grant its declaring module for native export. [Ambient operations](../../core/spec/SPEC.md#vc-013) The same private Core boundary admits exact `bits` constants, conditional selection and checked native math names. `call_expr`/`native_expr` select private scalar calling policies; `region_expr` admits the bounded checked-loop route described in VC-013, with geometry preflight and original-worker fallback. These operations retain input occupancy and explicit module grants. They do not add scalar-0 floating domains, native owner ABI or unrestricted region fusion. The conditional RISC-V control adapter is a separate Core target path; its retained RV64D boundary receipt and the limits of local qualification are recorded in Core VC-013. Generated local includes restore enclosing compiler floating-point settings; reserved math C symbols refuse conflicting foreign export. [Finite local integration](../../docs/research/results/native-expression-integration-linux-20261117.json) remains separate from the earlier Surface ownership qualification.

A framed procedure can exchange IEEE binary16 encodings through word values. Declare `private ambient widen f32.from_f16_bits` to obtain an `f32` from an unsigned 16-bit encoding and `private ambient narrow f32.to_f16_bits` for the reverse cast. The `native_from_f16_bits` and `native_to_f16_bits` forms use the driver’s ordinary floating policy. The [Core floating reference](../../core/spec/SPEC.md) defines their host requirements and failure behavior.

A logical frame can receive several typed results from one
native expression. With `private ambient phase f32.native_expr [cos(x0), sin(x0)]`,
write `invoke phase angle cosine sine ?`. Both values become live on success. A native expression may also return a predicate as a word, or combine it with a float result such as `[x0 < x1, x0*x1]`.
The library procedures `ambient_f32_trunc_u32`, `ambient_f64_trunc_u32`,
`ambient_f32_trunc_u64` and `ambient_f64_trunc_u64` return an unsigned word
when the input's integer part fits the selected 32- or 64-bit range. Refusal
precedes native conversion and leaves the result vacant and flags unchanged.
[Core floating-point interface](../../core/spec/SPEC.md#vc-013)

Core ambient formulas also accept typed positional conversions
`from_i32/u32/i64/u64/f32/f64(xN)`: each index has one consistent source kind
and the indices remain consecutive. Integer operands retain word transport;
32-bit integer guards precede conversion, including canonical signed 32-bit sign
extension. Mixed native helper parameters do not change the public word ABI.
Core logical-frame headers share the `Source.Ambient` parser and may use an
ordinary checked call such as `x = add(x,y)?` after declaring the private ambient
operation. This is Core source convenience, not a new scalar-0 floating or
resource admission; origins and module grants remain unchanged. See Core VC-013 for the native region and conditional RISC-V control profiles. Native `ldexp`/`scalbn` exponent inputs use canonical signed 32-bit word transport; this does not add implicit Source conversion or a scalar-0 floating family.

<a id="s-numeric-001"></a>
**S-NUMERIC-001 - Full-word bounded development arithmetic.** Ordinary scalar-0
nominal domains and contextual integer operation literals admit values through
18446744073709551615. Bounds MUST be nonnegative and ordered. This development
ceiling follows the existing unsigned Core transport; it introduces no built-in
width-named type, implicit numeric default, signed interpretation, modular Source
arithmetic or allocating bigint. Unanchored runtime values remain inference errors.

```vive
pub domain Tick = 0..18446744073709551615;
pub next(n:Tick)->Tick { return n + 1; }
```

Evaluate arithmetic operands once, left-to-right, preserving their guards and
observable work. Keep the result internal until transport-overflow and declared
lower/upper domain checks succeed. For possible addition carry, require left <=
the physical sum; for possible multiplication overflow, require the high product
to be zero. Core's adjacent mul/mulhi operations supply the low/high product.
Subtraction retains right <= left before computing its result. Only omit these
new overflow checks when sound operand upper bounds prove L+R or L*R fits the
unsigned transport. Those bounds MUST cover actual operation constants as well
as declared runtime values: a contextual nominal type alone does not bound an
unstored literal. This MUST NOT omit operand evaluation, intermediate failures
or target-domain checks. Constant evaluation remains mathematical and rejects
out-of-domain constant intermediates. Later cancellation, multiplication by zero
or conversion cannot repair an earlier failed operation.

Existing narrow-domain emitted Core/API bytes remain unchanged. This extension
MUST NOT widen count-loop endpoint, raw operation-adapter literal, collection
capacity, allocation extent, byte/window or resource limits. S-ITER-001 retains its zero-based nonnegative full-word endpoint contract;
raw adapter and capacity roles keep their separately declared bounds.
Existing capture/resource trap continuations retain their specific cleanup rules;
no general cleanup or native refinement theorem is added.

<a id="s-numeric-005"></a>
**S-NUMERIC-005 - Bounded signed scalar values.** A negative-bearing domain
(`lo < 0`) MAY use inclusive bounds within -9223372036854775808..9223372036854775807.
Nonnegative domains retain S-NUMERIC-001's unsigned interpretation through
18446744073709551615. Domains remain nominal; neither declaration selects an
implicit numeric default. Mixed negative-to-unsigned-maximum intervals are refused.

```vive
pub domain Balance = -1000..1000;
pub adjust(value:Balance, delta:Balance)->Balance { return value + delta; }
```

Signed scalar values support Bool comparisons, recursive calls,
ordinary control flow, unary negation, checked addition/subtraction, comparison
and explicit conversion. Every operation checks its mathematical intermediate
against its resolved domain; later cancellation never rescues an earlier failure.
Signed carrier overflow traps before domain checking. The literal
`-9223372036854775808` is valid; dynamic negation of that value traps. Contextual
operation literals may lie outside their nominal interval but MUST fit the signed
carrier when their resolved domain is negative-bearing; an out-of-carrier signed
literal rejects S_CONSTANT. U64_MAX MUST NOT silently become mathematical -1.

Core/native transport remains unsigned 64-bit words. Encode mathematical negative
values modulo2^64 and interpret the high bit only for negative-bearing domains.
The declared domain endpoints determine interpretation; native C parameters stay
uint64_t, with existing status/result publication contracts. Signed ordering uses
sign-bit-biased unsigned comparison. Addition/subtraction MUST check sign overflow
before publication. Conversions evaluate the source first, reject negative-to-
unsigned and unsigned-at-least2^63-to-signed conversion, then check the target
interval. Representation equality alone never authorizes reinterpretation.

The signed domain determines only values of that domain. Host inputs, views, resources, providers and count loops retain their independent contracts.
S-NUMERIC-006 separately adds checked signed multiplication. S-NUMERIC-007/008 separately add checked signed division/remainder and bitwise
operations; S-NUMERIC-009 separately adds checked signed shifts. Unsigned-only graphs keep their existing capabilities and
emitted bytes; the presence of a signed domain does not reinterpret an unsigned
function's values. These exclusions are admission limits, not permanent language
choices or a native correctness theorem.

[Twenty independent histories](../tests/numeric/signed/CASES.json) were frozen
before implementation. [Separate refusal forecasts](../tests/numeric/signed/NEGATIVES.json)
were authored independently while implementation began, before target refusal
execution; [historical diagnostic adoption](../tests/numeric/signed/ADOPTION.json)
retains original no-function fixtures. Source,30 Core checks and20 CLI development
observations pass. Full qualification at `fdb4f5184` passes20 CLI/40 Reference/80
pointer/80 generated-value-header observations over the original20 histories.
Six static/four wire refusals and six historical assertions remain separate;
runner/supervisor0,161 compiled import identities unchanged. Prebuilt Core build
provenance remains unknown; [receipt](../tests/numeric/signed/QUALIFICATION.json).

<a id="s-numeric-006"></a>
**S-NUMERIC-006 - Checked signed products.** Within S-NUMERIC-005's
scalar profile, `a * b` MUST compute the mathematical signed product, check signed
carrier fit and then check the resolved nominal domain. Evaluate both operands
once in order. Every intermediate remains checked: a later multiplication by zero,
subtraction or conversion cannot erase an earlier overflow. Contextual constants
on either side MUST fit the signed carrier; U64_MAX does not become -1.

Existing Core `mul`/`mulhi` can obtain two unsigned product words. For unsigned
operand words A/B, their sign flags sa/sb and n=2^64, the signed product has the
same low word and a corrected high word `(hi - sa*B - sb*A) mod n`. It fits one
signed word exactly when the corrected high word is the low word's sign extension
(0 or n-1). Internal correction operations are wrapping Core word operations,
not Source-domain intermediates. Apply the declared result guard only after
carrier fit. This does not permit wrapping Source multiplication or a signed C ABI.

Minimum*0 and minimum*1 succeed; minimum*(-1), maximum*2 and minimum*(-2) trap.
A negative-only domain can use contextual positive literal2 when its product fits.
Unsigned multiplication and previously qualified caller/API behavior remain
unchanged. S-NUMERIC-007 separately adds signed division/remainder. All compound
signed-profile exclusions and deferred shift contracts remain; S-NUMERIC-008
separately adds signed bitwise operations. No new Core operation, numeric default or
resource/host authority is granted.

[Eleven independently frozen histories](../tests/numeric/signed/product/CASES.json)
and [two carrier refusals](../tests/numeric/signed/product/NEGATIVES.json) precede
implementation. The [algorithm review](../tests/numeric/signed/product/CONTRACT.md)
compares signed-high correction with a magnitude alternative. Exhaustive reduced-
width checks support review but establish neither native behavior nor a theorem.
44 focused methods normal/-O,8 Core admissions and11 CLI development observations
pass. Full `22abcb041` qualification passes11 CLI/22 Reference/44 pointer/44
value-root observations;22 portable-fallback pointer repeats, two Source refusals
and an admitted wrong-operation fault stay separate. Runner/supervisor0 and161
compiled imports unchanged; prebuilt Core provenance remains unknown.
[Receipt](../tests/numeric/signed/product/QUALIFICATION.json).
The earlier multiplication refusal has an explicit Source-only
[adoption](../tests/numeric/signed/product/ADOPTION.json), preserving original bytes.

<a id="s-numeric-007"></a>
**S-NUMERIC-007 - Checked signed division and remainder.** The signed value
profile admits `/` and `%`. Compute quotient q by truncating mathematical a/b
toward zero; remainder r=a-q*b has the dividend's sign or is zero. Evaluate left
then right once and retain every operand/intermediate guard. Zero divisor traps
after dynamic operand evaluation. Both compile-time operands with zero divisor
refuse S_CONSTANT before host arithmetic.

Only the selected Source result receives the carrier and nominal-domain guard.
Minimum/-1 quotient exceeds signed maximum and traps, but minimum%-1 is valid0;
the unused physical quotient is not a Source intermediate. Likewise, a quotient
may fit a negative-only domain while its unused remainder does not; do not reject
that quotient by guarding both physical outputs. This follows S0's mathematical
remainder and preserves the old root numeric-control observations as a separate
control, not the selected Surface rule.

Use existing unsigned Core divmod on unsigned magnitudes derived from sign masks.
Magnitude2^63 for the signed minimum remains a legal internal word. Fresh quotient
and remainder destinations MUST remain vacant on zero refusal. On success copy
the selected magnitude and settle BOTH temporary outputs before any later Source
carrier/domain guard. For a positive quotient require magnitude<=signed maximum;
then encode the selected sign with wrapping internal word operations. A remainder
uses the dividend's sign without checking overflow of its unselected quotient.
Those internal operations are not additional Source-domain intermediates.

Constant evaluation MUST use the same truncation/remainder rules, not Python's
negative floor-division policy. Contextual literals, nominality, exact JSON and
native uint64 transport remain unchanged. No new Core instruction, runtime, ABI,
default, compound profile, bitwise or shift permission follows.

[Fifteen independent histories](../tests/numeric/signed/divmod/CASES.json) and
[two static zero refusals](../tests/numeric/signed/divmod/NEGATIVES.json) precede
implementation. The [contract](../tests/numeric/signed/divmod/CONTRACT.md) reviews
Core std's wrapped minimum quotient as a control; Surface adds its own selected-
result guards.43 focused methods normal/-O,12 Core checks and15 CLI development
observations pass. Fixed `7c13df9ed` qualification passes15 CLI/30 Reference/60
pointer/60 value observations; two staticzero refusals and unchanged-oracle
remaindersign fault stay separate.116 expected statuses, runner/supervisor0,
161 compiled imports unchanged; prebuilt Core build provenance unknown.
[Receipt](../tests/numeric/signed/divmod/QUALIFICATION.json).
The earlier deferred-division refusal has an explicit Source-only
[adoption](../tests/numeric/signed/divmod/ADOPTION.json), retaining original bytes.

<a id="s-numeric-008"></a>
**S-NUMERIC-008 - Signed numeric bitwise operations.** The signed
scalar profile admits `&`, `|` and `^` with mathematical infinite-sign-extension
integer semantics. Operands remain within the signed carrier; Core's corresponding
word operation encodes the same signed result. For these admitted operands, upper
sign extensions remain uniform and no additional carrier overflow is possible.
Apply the declared nominal result guard; a bitwise result outside a negative-only
domain still traps. Numeric Bool operands remain invalid.

Evaluate both numeric operands eagerly and once, left-to-right, preserving their
work and failures. An identity such as `-1 | x` does not authorize skipping a
fallible x. Contextual literals retain their signed carrier budget: literal-1 is
a valid mask; U64_MAX never silently becomes -1. No unary complement, compound profile, new ABI/default or physical width-named
Source type follows. S-NUMERIC-009 separately adds checked signed shifts.

[Ten independent histories](../tests/numeric/signed/bits/CASES.json) and
[two carrier refusals](../tests/numeric/signed/bits/NEGATIVES.json) precede admission.
The [contract](../tests/numeric/signed/bits/CONTRACT.md) bounds finite/infinite
bitwise equivalence to the admitted signed carrier, not wider operands. Existing
lowering and mathematical constant operations are reused unchanged.47 focused
methods normal/-O,14 Core checks and10 CLI development observations pass; full
fixed-revision qualification passes at `5c16646d0`:10 CLI/20 Reference/40 pointer
/40 value observations, two carrier refusals and unchanged-API AND-to-OR fault
separate.106 expected statuses,runner/supervisor0,161 compiled imports unchanged.
Prebuilt Core provenance unknown; [receipt](../tests/numeric/signed/bits/QUALIFICATION.json).

<a id="s-numeric-009"></a>
**S-NUMERIC-009 - Checked signed shifts.** The signed value profile admits
`<<` and `>>`. Signed right shift computes floor(a/2^count), with sign extension;
this differs from signed `/` truncation toward zero. Signed left shift computes
the mathematical product a*2^count, checking carrier and nominal intermediate
fit before any later operation. Unsigned data keeps its logical shift semantics,
including when its separately typed count domain is signed.

Count must have an independently determined nominal numeric domain or the existing
literal-count role; the data type MUST NOT invent a count default. Evaluate both
operands once, then require count within0..63 before any Core shift, even for zero
data. A negative signed runtime count encodes a high word and fails the same
unsigned <=63 guard. Direct negative count literals retain S_UNSUPPORTED. Both
compile-time operands with an invalid converted count reject S_CONSTANT before
host shifting; no modulo-count or count64 zero-data exception is introduced.

After count admission, use existing Core sar with width64 for signed right shift.
For signed left shift, emit shl and arithmetic-shift the result back by the same
count; recovery MUST equal the original word before nominal guarding. This detects
lost sign/magnitude without using C signed-overflow arithmetic. Minimum>>63 is-1;
-1<<63 is minimum; 1<<63 and minimum<<1 trap. A later reverse shift cannot erase an
earlier nominal failure. No new Core ABI/default, unary complement, wider count or
compound-profile permission follows.

[Fourteen independent histories](../tests/numeric/signed/shifts/CASES.json) and
[two static count refusals](../tests/numeric/signed/shifts/NEGATIVES.json) precede
implementation. [Core semantic review](../tests/numeric/signed/shifts/CONTRACT.md)
requires the Source guard before Core's modulo-count operations.41 focused tests
normal/-O,20 Core admissions and14 CLI development observations pass. Fourteen
unsigned shift emissions match the pinned old emitter on the same current checked
graphs; this is not an old checker/native rerun. Fixed `540de79c5` qualification
passes 14 CLI/28 Reference/56 pointer/56 value observations, with two static count
refusals and the admitted wrong-rounding fault separate. All 133 expected statuses
match; runner/supervisor exit 0, 161 imports unchanged.
[Receipt](../tests/numeric/signed/shifts/QUALIFICATION.json).
The prior deferred-shift refusal has an explicit Source-only
[adoption](../tests/numeric/signed/shifts/ADOPTION.json), retaining original bytes.

<a id="s-numeric-010"></a>
<a id="s-numeric-011"></a>
<a id="s-numeric-012"></a>
<a id="s-numeric-013"></a>
**S-NUMERIC-010 through S-NUMERIC-013 - Signed leaves in compound values and loops.** A scalar domain with a negative lower bound keeps its signed interpretation through a copyable field, active outcome payload, call or loop body. A sibling domain can still use the full unsigned range. Equal ranges preserve distinct declared identities. Native value functions transport signed values modulo 2⁶⁴ in word leaves and apply the signed guard at every required boundary. An inactive zero payload is padding and is never checked against the inactive case's domain.

A signed computation can use a count index after an explicit domain conversion. The count endpoint itself must have lower bound zero. Adding a host input, byte or word view, resource or provider leaves these rules unchanged. [Signed arithmetic with borrowed bytes](../../core/tests/integration/packages/mixed_check.py)

[Earlier numeric rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-numeric-010)

<a id="s-tool-001"></a>
**S-TOOL-001 - Exact integer data in public Surface tool JSON.** Encode JSON
integer data within -(2^53-1)..(2^53-1) as numbers. Encode integers outside that
interval as canonical decimal strings: no exponent, decimal point, plus sign or
leading zero. Preserve Bool, null and ordinary text; do not infer numeric types
from text. Apply this representation before computing canonical public API
fingerprints, and consistently to API/Core-query presentation, context/editor
metadata, Surface CLI run results and existing source-map data. Previously safe
APIs/fingerprints remain byte-identical. Semantic checker values and native ABI
stay exact integer words; this is a tool wire rule, not Source text coercion.

CLI --inputs retains safe integer-number/Bool behavior. Large input values MUST
be canonical decimal strings, outside the safe interval. Positive values are at
most the unsigned word ceiling; negative values are at least -2^63. The declared
entry domain then selects signed or unsigned carrier admission. S-NUMERIC-005
CLI run results decode signed mathematical values; raw native words stay unsigned. Bare unsafe JSON numbers, small numeric strings, floats,
noncanonical strings and over-word values refuse S_INPUT/exit2. Decode before
nominal input checks. The elaborator and lowerer use exact integers internally. Decimal-string decoding belongs to the CLI boundary.

Generated standalone observation executables retain the **Core** observation
protocol, including raw numeric word payloads. Surface CLI run parses that exactly
then emits Surface tool JSON. This rule changes neither Core's protocol nor its
C/Rust ABI and makes no JavaScript-safe claim for raw Core executable output.
Source maps retain their existing fields; no input field is invented.

The [independent full-word gate](../tests/numeric/full-word/README.md) separates
34 original arithmetic rows, six informed narrow rows and four capture rows.
Native integer-product and confirmed portable split-word paths, actual trap output
activity, selected API/hash, real JavaScript JSON/BigInt, CLI and physical editor
composition are finite evidence. First fixture/observer repairs remain retained;
no new numeric default, count/capacity admission, native theorem, speed/size win or
whole-agent minimum 2x result follows.

<a id="s-tool-002"></a>
**S-TOOL-002 - Checked package callable signatures.**
`vive package signature ROOT [--entry MODULE.MEMBER]` MUST accept an admitted
source package directory or root `.vpkg` and describe only that root package's
public logical Surface contracts. Ordinary members and required checked numeric
scheme headers use the same compact signature report as Source queries. The
query MUST perform normal package admission and parse every logical module
through the existing interface decoder before projection, even when selecting
one ordinary member. Each map key MUST equal its canonical declaring origin.
A selected entry MUST NOT bypass malformed or missing required definitions.

Rows MUST retain sorted logical callable names, parameter names/types/access
modes, binder relationships, result lists, canonical declaration origin and
import/expression call hints. Type spellings retain their declaring module
context; physical ABI names are not Source calls. Serialized ordinary members
may report unknown coordinates as zero; embedded definitions retain their own
Source coordinates. Reports MUST omit required body text, native symbols and
private-finalizer data. Required definitions remain in the archive and remain
semantic input under S-INFER-005; this projection is not their replacement.

Nonempty checked callable effect bounds MUST be reported as `effects`, including
a declared spawn bound whose body currently does no spawn. Package members use
their admitted effect contracts; monomorphic Source queries use checked effects,
including private transitive requirements. Pure numeric templates remain empty.
An empty bound omits this compact key, preserving prior pure reports; canonical
API semantics still distinguish an omitted annotation from an explicit empty
annotation. Reporting adds no effects inference or caller authority. The normal
S-EFFECT-001 caller obligations remain mandatory.

Private finalizers MUST remain hidden even if a malformed public flag says
otherwise; explicit selection refuses S_VISIBILITY. Unknown or unqualified names
refuse S_SIGNATURE. A known physical/Core-only export selected through this
logical query refuses S_UNSUPPORTED; use its existing Source callable adapter.
Absent private helpers are not exposed by fallback to physical symbols. The
query adds no native generic entry, host-side Source parser, new cache identity
or admission shortcut. Existing package dependency/cache checks remain required.

The [frozen design](../../surface/tests/queries/package-signatures/DESIGN.md),
[pure expectations](../../surface/tests/queries/package-signatures/EXPECTED.json),
[effects supplement](../../surface/tests/queries/package-signatures/EFFECTS.md) and
[qualification](../../surface/tests/queries/package-signatures/QUALIFIED.md) retain separate before/after receipts.
This is metadata projection, not a compile-time, token or runtime performance
claim, and no Core instruction, ABI, ownership profile or theorem changes.

<a id="s-build-001"></a>
**S-BUILD-001 - Opt-in standalone size build.** `build --opt s` selects `-Os`
and dead stripping for the existing scalar, input-specialized Core observation
executable. Linux uses function/data sections and the ELF garbage-collection
linker flag; Darwin uses its dead-strip flag. Other size-build platforms refuse
before tools run. Existing default `2` and explicit `0`/`2` commands remain
unchanged. No LTO, stripping, static linking or unwind-policy change is implied.

Size builds MUST preserve program outcomes, the raw Core observation protocol
and executable publication. Compiler/linker failure MUST leave an existing
target's bytes and permissions unchanged; unsupported flags MUST NOT silently
downgrade. This adds no byte-input CLI host, native ABI or Source representation.
Smaller artifacts are a goal, not a guarantee for every input or toolchain.
[Independent size gate](../tests/build/size/README.md)

<a id="s-build-002"></a>
**S-BUILD-002 - Callable native library bundle.** `build-lib FILE --entry NAME
--output DIR` builds a Linux shared library for a closed Source-defined public
entry admitted by normal export groups. Inputs are supplied at runtime;
nonempty `--inputs` specialization rejects. Scalar/Bool and copyable outcome
contracts and normal readonly Bytes/Words retain their existing checks. Explicit Core providers require S-BUILD-003; the selected export ABI determines which host values and borrowed views can cross this library boundary. Pure native record signatures require S-RECORD-006. Existing standalone `build`, `run` and callable emissions keep
their meanings and default transports.

The command MUST use Core's existing checked `export-many --value-root` path and
its generated C header. The default C symbol is `vive_entry`; `--export-name`
selects another ASCII C identifier in Core's `vive_` namespace. `--calls inline|shared` selects existing Source
lowering, and `--opt 0|2|s` selects C optimization. This selects an artifact ABI,
not a new Source object model or per-type passing annotation. Callers MUST use
the generated header. The result's `ok` flag distinguishes normal Source returns
from trap; an ordinary Source Err remains a normal tagged return. Result payloads
are meaningful only when `ok` is true.

The new destination contains `libvive.so`, the generated header, selected
`api.json`, applicable Vive license/notices and `manifest.json`. The manifest
records the Source revision/fingerprint, symbol, strategy and artifact byte
identities; it is published last with no replacement. Readers MUST treat a
missing manifest as incomplete. The destination's parent MUST exist. Every
existing destination, including an empty directory or symlink, rejects without
mutation. Compilation, linking or stale-Source failure MUST NOT publish a
completed bundle. Source graph freshness is rechecked before publication;
cleanup retires only the producer's owned files. No whole-directory atomicity,
concurrent-writer exclusion or crash-durability guarantee is introduced.

Generated C MUST compile against its generated header; Linux linking MUST reject
unresolved required providers. The [frozen C consumers](../tests/build/library/CONTRACT.md)
define independent runtime outcomes and publication controls. Native rendering,
C compilation and platform ABI remain trusted boundaries. No fresh Core build,
portable deployment-size win, runtime speedup or whole-agent token gain follows.

<a id="s-build-008"></a>
**S-BUILD-008 - Optional compact ELF layout.** `build-lib --link-layout compact`
selects a Linux ELF packaging recipe for single entries and groups, independently
of `--opt` and call strategy. Omitting the option MUST preserve the existing
link flags and manifest schema. Other commands and unknown layouts reject.

The compact recipe adds `--strip-all` and `-z noseparate-code` to the linker,
with `--fatal-warnings` as separate diagnostic enforcement. An unsupported or
ignored option MUST fail without a fallback or completed bundle manifest.
Existing no-replacement/freshness rules still apply. Explicit compact manifests
record `link_layout` with its name, transformation flags and diagnostic flags;
public Source APIs, fingerprints, generated headers and calling transport remain
unchanged. The build uses existing admitted exports and grants no new authority.

The layout can place readonly data on executable pages; it MUST NOT introduce
writable-executable loads or weaken the existing stack/RELRO policy. Stripping
removes ordinary symbol/debug information; callers use retained dynamic exports.
This is an artifact choice, not a memory-safety proof or portable size guarantee.
The [frozen paired controls](../tests/build/compact-layout/CONTRACT.md) require
complete bundle accounting, loaded-library identity and dynamic-interface checks.
The [bounded native/layout gate](../tests/build/compact-layout/QUALIFIED.json)
passes 16 paired bundles and 28 reused calls at `8a31168be`. Complete delivered
bundles save 8,709–8,789 bytes after recipe metadata in these cases. This host's
missing platform license text remains open; load-time/RSS/full-deployment costs
are separate and unmeasured.

<a id="s-build-003"></a>
**S-BUILD-003 - Frozen checked provider builds.** `build-lib --core-library FILE`
MAY admit an explicit checked Core provider through existing Source binding
rules. The normal export-group command remains Source-only. This build profile
permits ordinary word calls and scalar Result/named outcomes, plus exact retained
readonly Bytes/Words inputs. Every binding, including unused declarations, MUST use only ordinary word or
scalar-outcome transport and exact readonly view inputs. Owning and stored Core
variant plans, host roots, mutable carriers, private operation units and native-record
entries remain excluded. Source entry and payload guards remain unchanged.

The builder MUST capture the authoritative checked Core closure and interface,
materialize separate private files preserving relative topology, and reload that
staged provider through Core. Staged closure membership, file order and bytes
MUST match the captured mapping exactly. The first profile admits regular
relative provider imports; absolute/symlink imports or unsupported relocation
MUST refuse rather than guess a new import resolver. Files MUST NOT be flattened:
separate private grants and duplicate helper names retain distinct lexical scopes.

The complete Source graph MUST also be materialized from captured logical import
filenames. Check both the original and staged Source against their corresponding
checked provider metadata. Public Source APIs and exact admitted call plans MUST
remain equal; full private-origin metadata is not assumed path-independent.
Core checking, export and C compilation consume staged inputs. Rechecking live
original files alone does not prevent an A→B→A edit from contaminating generation.
Original Source/provider freshness is still checked before the final manifest;
continuing staleness refuses without completed publication. Manifest provider
provenance identifies the authoritative captured revision and staged closure scope.

The existing Core value-root header/ABI, trust boundary and Source-only defaults
remain. No foreign/assembly trust flags are added. The
[frozen provider packet](../tests/build/library-provider/CONTRACT.md) separates
private-scope and ABA controls from reused UTF-8 numerical histories. Source
and tool provenance, modeled guarantees and native observations stay distinct;
no native theorem, performance or whole-agent gain follows.

<a id="s-build-004"></a>
**S-BUILD-004 - Native export groups.** `build-lib FILE --entries NAME... --output
NEW_DIR` MAY package one to eight distinct public Source entries in selection
order into one Linux shared library. This explicit group mode MUST NOT combine
`--entry` or `--export-name`. An explicit Core provider requires S-BUILD-005;
other commands MUST reject `--entries`. The existing single-entry mode and its manifest remain
unchanged, including its separately admitted frozen-provider profile.

All entries MUST pass the existing complete Source-only export-group and host
entry gates before backend work. Selecting a subset MUST NOT erase unsupported
unused declarations or dependency-private visibility. Closed scalar/outcome and
normal readonly Bytes/Words inputs retain their current guards. Owning, host,
mutable interfaces receive no new admission. Pure record entries require S-RECORD-006. Native symbols
are `vive_<entry>`; generated header filenames MUST be distinct ignoring case.

The builder emits the existing named roots and importing Core module from the
captured Source graph. Core MUST admit that module and generate each selected
value-root C header. Every C unit MUST compile against those generated headers;
the convenience `vive.h` contains includes only and defines no second ABI.
`libvive.so` contains the selected exports. Each entry retains its own generated
header, canonical API file and fingerprint in the ordered group manifest.
The group completion status is `built-native-library-group`, distinct from the
single-entry artifact. All distributed members, including license/notices,
MUST be inventoried. Intermediate Core/C files are not required runtime members.

Original complete-graph freshness, exclusive destination creation, owned-prefix
cleanup and final no-replace manifest publication apply to the entire group.
Backend failure or continuing root/dependency edits MUST NOT publish a completed
bundle. Normal Source Err0 remains distinct from a trap; payload words are valid
only when the generated result's `ok` is true. This packaging capability promises
neither cross-root code sharing nor a speed, deployment-size or token reduction.
The [independent packet](../tests/build/library-group/CONTRACT.md) preserves mixed
entries, module visibility, wrong-entry mapping and unchanged single-entry controls.

<a id="s-build-005"></a>
**S-BUILD-005 - Frozen-provider native groups.** The S-BUILD-004 artifact mode MAY
use one explicit checked Core provider through S-BUILD-003's frozen authority.
Structural selection errors (count, duplicates, invalid ASCII names, case-fold
collisions and conflicting flags) MUST refuse before provider queries. Source
visibility and complete-graph admission remain mandatory; this early structural
gate does not infer declaration visibility without checking the Source graph.

Capture and privately stage the complete Source and authoritative provider
closures once for the entire selected group. Recheck exact staged provider
membership/order/text without flattening private scopes. Original and staged
Source MUST agree on every selected `(entry, canonical API)` in selection order
and on all admitted binding plans. Comparing only the first API, an unordered
fingerprint set or an entry count is insufficient. Every generated root and its
imports MUST consume staged files. Original and staged Source/provider freshness
MUST cover final manifest publication, including changes to imported Source.

The existing group manifest, generated per-entry headers and APIs remain;
provider provenance additionally identifies the captured provider revision and
closure scope. An A→B→A edit to an original provider cannot enter any selected
root's emitted code. Continuing staleness refuses completed publication. The selected entry must meet the native ABI of the requested build. No owner, host,
mutable, private-operation, stored-Core-variant, native-record or foreign/assembly
trust grant is added. Unsupported imports still refuse; public Source export
groups remain Source-only. Single-entry and provider-free paths remain compatible.

The [independent group packet](../tests/build/library-provider-group/CONTRACT.md)
retains heterogeneous scalar/Result APIs, reused UTF-8 histories and explicit
[adoption](../tests/build/library-provider-group/ADOPTION.json) of the earlier
provider-group refusal. Earlier frozen negative receipts remain historical.
No code-sharing, native theorem, speed, deployment-size or whole-agent gain follows.

<a id="s-build-006"></a>
<a id="s-build-007"></a>
**S-BUILD-006 through S-BUILD-007 - Planning calls.** `--calls shared` emits shared procedures. The default `inline` strategy switches to shared calls on reachable recursion or large expansion. `auto` may also fold eligible single-use leaves of a large acyclic graph. Inlining preserves the order of actual evaluation, ordinary refusal, duties and result staging.

For planning, count one expansion for a procedure plus the expansions at its call sites. Counts saturate at 129. More than 128 expansions, 256 logical slots or 8,192 body lines selects sharing. These thresholds impose no limit on the source graph or size of an emitted shared frame. Automatic planning and inline fallback report the chosen strategy and reason. Source maps retain authored call locations. [Planning cases](../tests/component/test_call_planning.py)

[Earlier build rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-build-006)

<a id="s-numeric-004"></a>
**S-NUMERIC-004 - Checked nonnegative shifts.** Scalar-0 admits `<<` and `>>`.
The data and result share one resolved numeric domain. A nonliteral count MUST
have its own determined numeric domain, independently of the data domain. Bool
and nonnumeric operands are invalid. Ordinary call constraints may resolve a
private count parameter; the shift itself MUST NOT invent a numeric default.

A direct integer count, including a parenthesized literal, is an internal
operand role with exact value within the existing unsigned transport. It is not
a stored Source value, nominal type or public API type and need not fit the data
domain. Initially an unanchored computed count such as `n << (1+2)` is invalid
with S_INFERENCE; `n << Count(1+2)` or a count expression anchored by a typed value
retains ordinary intermediate checks. Literals beyond the existing transport
budget remain unsupported.

Evaluate data then count exactly once. After both operands, count >=64 MUST
trap, including when data is zero. For count within0..63, `>>` computes unsigned
floor division by2^count. Before `<<`, establish `data <= (U >> count)`, where
U=18446744073709551615; lost bits trap. This threshold is internal physical
scratch, not a Source value of the data domain. The selected result then receives
the ordinary lower/upper domain guards. Actual operation constants, including
constants beyond their contextual interval, MUST contribute to loss checks.

Both-constant invalid counts, lost bits and invalid selected results reject
S_CONSTANT. Dynamic data with literal64 stays admitted and traps after operand
evaluation. Earlier failures cannot be repaired by later shifts. S-EXPR-001 puts
left-associative shifts below addition and above numeric `&`. Current capture/
trap cleanup and output publication remain required. Rotations, complement,
signed/arithmetic or modular shifts remain excluded. Core shl/shr's modulo64
count policy does not define Surface behavior.
[Independent shift gate](../tests/numeric/shifts/README.md)

The [CRC-32 program](../tests/algorithms/crc32/README.md) composes these numeric
rules with normal read-only Bytes, count loops and checked helper windows.
Its finite Source/Core/native evidence adds no builtin, grammar or general
resource capability. Both requested window routes share checked Core frames;
independent checksum and scripted-refusal controls retain separate scopes.
The separate [provider-free client](../tests/algorithms/crc32/direct/README.md)
uses S-LIBRARY-019 with the same public APIs and sixteen reused lawful/window
answers. Historical provider refusals remain with the original client; no new
rule, edition or performance/whole-agent guarantee is introduced.

<a id="s-numeric-003"></a>
**S-NUMERIC-003 - Eager nonnegative bitwise operations.** Scalar-0 admits binary
`&`, `^` and `|` between values of the same nominal numeric domain. The result
retains that domain and MUST pass its lower and upper guards. Operation literals
retain their actual unsigned value, including literals outside their contextual
domain; stored, passed and returned values still MUST fit. Bool and distinct
nominal domains are invalid operands. Neither truthiness nor a numeric default
is introduced.

Both operands evaluate exactly once, left to right, even for `0 & rhs` and
`18446744073709551615 | rhs`. Earlier guards, effects and failures MUST remain
observable; later bit cancellation cannot repair an invalid intermediate result.
Both-constant folding follows the existing constant policy and checks the
selected result. Logical `&&` and `||` remain Bool-only and short-circuiting.

Precedence follows S-EXPR-001. In the development parser, `..` remains the
contextual separator for count loops and byte windows; it is not a general
range-valued expression. Shifts follow S-NUMERIC-004; complement remains unsupported. Existing Core
`and`, `or` and `xor` suffice without carry or high-product checks; no Core/ABI,
JSON, count/capacity, default type or representation change is implied.
[Independent bitwise gate](../tests/numeric/bitwise/README.md)

<a id="s-numeric-002"></a>
**S-NUMERIC-002 - Checked nonnegative division and remainder.** Scalar-0 admits
`/` and `%` at multiplicative precedence for ordinary named nonnegative domains.
Retain nominal operand unification/inference and reject Bool/views/mismatched
domains. Evaluate left then right once, preserving operand work and guards.
For b>0, a/b is floor(a/b), and a%b is r where a=q*b+r and 0<=r<b.
Zero divisor traps after operand evaluation, with no ordinary error payload.
Short-circuit/branch behavior and earlier intermediate failures remain visible.

Only the selected Source result receives its declared domain guard. The unused
physical quotient/remainder is not a value of that Source domain. Here U denotes
the admitted unsigned transport maximum:

| Domain 2..U | Selected result | Unused physical result | Outcome |
| --- | ---: | ---: | --- |
| 2 % 3 | remainder2 | quotient0 | succeeds |
| 8 / 2 | quotient4 | remainder0 | succeeds |
| 2 / 3 | quotient0 | remainder2 | traps below minimum |
| 8 % 2 | remainder0 | quotient4 | traps below minimum |

Use existing Core divmod with distinct fresh quotient/remainder words, initially
vacant, and take the current trap on refusal. Snapshot the selected result on
success, settle both internal words, then guard only that selected Source value.
Do not expand remainder into Source a-(a/b)*b, repeat operand evaluation or apply
a Source domain guard to the internal quotient. Existing temporary-word handling
must keep failure outputs vacant and avoid a live-word drop on those vacancies.
Enclosing capture/owner cleanup keeps its existing specific obligations.

When BOTH operands are compile-time constants, fold exactly and reject zero with
S_CONSTANT before host arithmetic. Keep constant intermediate-domain refusals,
even if later operations cancel them. A nonconstant left operand with known-zero
divisor remains admitted under ordinary operand rules and traps after evaluation;
this adds no new path refinement or purity assumption. Stored/passed values retain
their existing domain checks. No float, signed or modular arithmetic is added.

The [independent division gate](../tests/numeric/division/README.md) retains
28 arithmetic and six host/capture histories, with a separate informed16 loop
composition. Original unsupported forecasts remain frozen with explicit adoption.
Old +,-,* Core/API bytes, exact tool JSON, count/adapter/capacity limits and Core
source/ABI/review lock stay unchanged. Native pointer and by-value carrier
observations remain separate; no native theorem, broad resource guarantee,
performance/deployment win or whole-agent minimum2x result follows.

## Bindings, expressions and control flow

<a id="vc-002"></a>
### VC-002 - Evaluation and control

Recursive components undergo ordinary admission after linking. An inference hole needs consistent ground constraints. In a private positional component a cycle propagates equalities without choosing a default type. A recursive call preserves the same obligations as any other call, including both exit masks, required read-only access, loans and inherited effects. A successful check does not imply termination.

`name := expression;` introduces a binding after evaluating its initializer. An optional `: Type` supplies missing context. The same scope cannot declare that name twice. Assignment requires an existing writable place and preserves its type, ownership and dependency obligations. A nested scope may shadow a name; resolution is lexical, and diagnostics SHOULD identify both declarations when this causes a conflict.

Surface lowering emits the inputs, results and refusal states of a Core procedure. Core checks that declaration and its calls in the linked graph, including explicit slot bindings and private by-value words. The scalar and borrowed-byte host signatures used by Surface keep their declared ABI. [Core evaluation and control](../../core/spec/SPEC.md#vc-002)

Core may certify repeated/literal scalar inputs through immutable host-read
helpers using their destination-only slot footprint. This does not add Surface
projection syntax, change Source value snapshots, erase selected Count/Bool
guards or widen the host connector. A callee's private `val` copy remains distinct
from actual argument writeback. The [Core preservation boundary](../../core/spec/SPEC.md#vc-002)
and [focused controls](../../core/bench/scalar-inputs/host-reads/README.md)
retain the model/native distinction; existing Surface source and ABI need no
migration.

Value duplication depends on its copy contract. Binding, assignment, calls and returns move non-copy values when they transfer ownership. No implicit copy may duplicate a terminal obligation. Replacing a live owning place requires an admitted disposal or an explicit move of its previous value.

`if` and `while` require `Bool`. There is no numeric/string truthiness. A loop's body and backedge must restore the live ownership and dependency facts required by its header. `break`, `continue`, return and error propagation each account for the obligations they leave. A non-unit function must return a value on every returning path; divergence is permitted and is not a terminal receipt.

`return` exits the nearest function or spawned body. Returning through an ordinary nested block or task scope still performs its required cleanup/join policy. A child cannot use `break` or `continue` to escape into its parent's loop.

<a id="s-iter-001"></a>
<a id="s-iter-002"></a>
<a id="s-iter-003"></a>
<a id="s-iter-004"></a>
<a id="s-iter-005"></a>
**S-ITER-001 through S-ITER-005 - Serial count iteration.** `for i in 0..endpoint { body }` evaluates the endpoint once, before introducing the index. Both share an exact numeric domain whose lower bound is zero and whose upper bound fits an unsigned word. The singleton domain `0..0` is valid. The index is immutable by binding identity and local to the body. Changing the endpoint variable does not change the captured count.

The loop visits zero through the captured endpoint minus one in order. Fallthrough and `continue` advance exactly once. `break` and return bypass the increment. Nested loop transfers address the innermost loop. A reached increment fits the domain because the index is strictly smaller than the captured bound. All other domain guards apply. [Count example](examples/count-iteration.vive)

Signed computations, nested calls, retained views and acquisitions can occur in the body. Each back edge preserves the required live duties. Every break, return and refusal must also account for acquired values. The former owner counts on callers and helpers are retired. [Iteration and resource cases](../tests/component/test_iteration_local_transitions.py)

**Candidate sequence traversal.** The general traversal contract for independently indexed, editable or consuming sequence elements is separate from this count form. See [VC-014](#vc-014).

[Earlier iter rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-iter-002)

## Functions, outcomes and failure

<a id="vc-003"></a>
### VC-003 - Every outcome has a contract

In a value function, each actual is evaluated in source order. Taking arguments must identify distinct live duties by lexical binding and still be available when every actual is ready. A nested call that produces an owning argument gives the caller temporary custody until transfer. A failing argument or window check before transfer leaves cleanup with the caller. After entry the callee owns the transferred duties, including during input range checks. A retained loan never becomes an implicit cleanup target.

An owning result can carry an opaque resource or a named alternative. A stored provider result must be vacant on entry and live only on success. Every tag and substituted payload must match. Providers for the same linear source type must agree on its stored Core nominal. Taking an input into a stored variant consumes it on both exits. Retained views and immutable resource references survive. A source constructor cannot mint a provider-defined opaque variant.

A package module can declare a procedure once and define it with `implements` in either language. Surface calls keep their nominal parameter and result types, declared effects, evaluation order and value snapshots. By default a returned outcome, including `Err`, is a successful Core return. A shared declaration may instead map each of the two Core exits to a distinct constructor and its live payload slots. Such a Surface implementation must establish that no additional checked failure can escape. An ordinary Core fault retains its unwind behavior. [Mixed package guide](../../core/design/packages.md#mix-surface-and-core-procedures)

A private Core prototype may return a named Surface sum by supplying one checked, success-only nominal variant. The connector checks every visible case and its payload types, including concrete type arguments and declared resources. The binding supports retained word formals and, in the bounded consuming-input
standalone extension, one explicit private `take` input with an exact opaque nongeneric
unanchored ordinary Core nominal. That input MUST be consumed on both ordinary
Core exits; the returned owning variant MUST be present only on success.
Other word inputs retain exact names and separate Source snapshots. Loan/paired,
host-owned and constrained/generic inputs are not granted by this extension.
Before the call, argument evaluation/narrowing retains the input's cleanup duty.
On Core refusal, the provider has already settled the input: Source follows the
outer modeled-trap continuation without settling it twice or manufacturing Err0.
On success, selected-arm guards use the returned owner and its exact finalizer.
Private module-local consumers can sit behind a copying API. Public source contracts expose the nominal identities of their owner payloads. The provider remains scoped to the defining module of each owner. A stored owning sum must use the selected tag, live payload and exact checked Core nominal.

This adds no public owning ABI or normal-exit implicit settlement.
[Consuming-input contract and finite evidence](../tests/resources/buffered-writer/uncertainty/README.md)
The [guarded runtime gate](../tests/resources/buffered-writer/uncertainty/QUALIFIED.json)
preserves six original histories and three separate cleanup controls; its
synchronous receipt protocol establishes no general OS or async guarantee. Source can match the call immediately or store the result across other operations. A stored owning result moves once. Each selected arm receives its resource bindings and must settle or transfer them. A modeled trap uses the active arm's declared finalizers. Copyable scalar results can still cross public word boundaries with the declared tag and payload domains. [Executable collection and resource examples](../tests/libraries/variant-results/)

A frontend targeting typed Core storage can emit `stage results` at the
start of a producer. It may then write named success-only scalar results as
it computes them. A successful return publishes the values. On refusal,
the caller observes the producer’s declared refusal results and any earlier
writes to mutable inputs. The existing call signature describes both exits.
[Core source rule](../../core/spec/SPEC.md#vc-003)

When a frontend sends both ordinary call outcomes to one block, it may emit
`-> joined` in Core. Staged results still publish only on success, and Core
checks which owners and borrows are live on each incoming edge.
[Core call example](../../core/spec/examples/shared-call-target.vive)

When targeting typed Core storage, a frontend may discard an unused scalar
result that is vacant on entry and on refusal. It emits an unbound `_` in
that actual position. The callee still executes and produces its ordinary
outcome. A Surface call that exports a named result must still publish the
matching Core value on its declared outcome. [Core call rule](../../core/spec/SPEC.md#vc-003)

Function declarations omit an introductory `fn` keyword in S0. Ordinary public parameters and results MUST be closed; S-INFER-003 separately admits explicit Source-only public numeric schemes whose dependent contracts close per demanded instance. Private signatures MAY be inferred within a bounded, deterministic inference region. An omitted result denotes unit and is not a request for unrestricted whole-program inference. Bodyless functions are permitted only as interface requirements, declared host bindings or explicit checked-library bindings under S-LIBRARY-001, never as missing implementations.

<a id="s-record-001"></a>
<a id="s-record-002"></a>
<a id="s-record-003"></a>
<a id="s-record-004"></a>
<a id="s-record-005"></a>
**S-RECORD-001 through S-RECORD-005 - Copyable products.** A record has a nominal identity and ordered named fields. Construct a value by supplying all fields in declaration order. A value can contain an acyclic nested product. Equal layouts do not make two declarations interchangeable. Each copy has its own logical field values. Public contracts require public field types, including transitive fields. Private records are usable within their defining module and behind copying wrappers.

`(left,ready) := expression;` evaluates the operand once and binds fields in order. A single field needs a trailing comma. A pattern must have the exact arity. Distinct names bind independent values. An underscore discards a copyable field. A copyable product can be used beside retained views, hosts and resources. Its metadata contains the defining types and field order. [Declarations and records](../tests/records/README.md)

[Earlier record rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-record-001)

<a id="s-record-006"></a>
<a id="s-record-007"></a>
<a id="s-record-008"></a>
**S-RECORD-006 through S-RECORD-008 - Record transport.** At a value-function native boundary, copyable records flatten in recursive field order. The scalar leaf domains and bool checks apply individually. An outcome uses a declaration-order tag and storage for its widest alternative. Unused words are zero. The native wrapper validates a supplied tag, active scalar values and inactive padding before entry. A trap publishes no fresh output. Both lowering strategies use the same layout and nominal identities.

For this ABI, `native_words` identifies `word-leaves-v1`, logical parameter names and their offsets and widths, result width and physical formal names. `record_words` describes relative field positions once per record. The C object convention for a logical `repr C` product is separate. Copyable record parameters of value functions are value copies and take no `view`, `edit` or `take` qualifier. The chosen entry determines the ABI, even if another argument borrows bytes or another procedure owns resources. [Record calling convention](../tests/records/native/CONTRACT.md)

[Earlier record rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-record-006)

<a id="s-record-009"></a>
<a id="s-record-010"></a>
<a id="s-record-011"></a>
**S-RECORD-009 through S-RECORD-011 - Field updates.** A copied field can be replaced with an expression of its exact declared type. Evaluate the right side and all its calls, guards and propagation before replacing that field. Other fields retain their values. Effects of calls that already completed remain visible. A field update in a marked scope uses the same duty state and cleanup policy as an assignment. [Field cases](../tests/component/test_record_field_scopes.py)

[Earlier record rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-record-009)

<a id="s-record-012"></a>
<a id="s-record-013"></a>
<a id="s-record-014"></a>
<a id="s-record-015"></a>
<a id="s-record-016"></a>
<a id="s-record-017"></a>
<a id="s-record-018"></a>
<a id="s-record-019"></a>
<a id="s-record-020"></a>
<a id="s-record-021"></a>
<a id="s-record-022"></a>
<a id="s-record-023"></a>
**S-RECORD-012 through S-RECORD-023 - Ownership and nested products.** A by-value record stores scalar fields, finalized resources, records, named alternatives and Results in declaration order. It owns its fields when any field owns a resource. One generated owning record occupies one Core place. A public record requires publicly accessible field types. Generated alternatives and Results can themselves own records.

A constructor transfers its owning fields. A bound record allows reads of copyable metadata. Unpacking moves every field into a distinct lexical binding. Copying, discarding or overwriting an owned field is invalid. A consuming parameter uses `take`. Construction, an exact nominal argument, a propagated result or a nested call may transfer the product. A helper may also return a product it received. Every value must still be live at the point of transfer.

Cleanup opens the active owning fields and settles them in reverse declaration order. This includes ownership acquired while evaluating earlier arguments if a later argument fails. Public visibility supplies no generic native owning-record ABI. The optional worker report for a single-buffer product belongs to that physical adapter. [Composition fixture](../tests/modules/composition/entry.vive)

[Earlier record rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-record-012)

**S-INFER-001 - Private scalar parameters.** In scalar-0, a private parameter may omit `: Type`; ordinary public function declarations still require explicit parameter and result contracts. S-MODULE-004 separately derives a complete signature from an explicitly selected imported public contract, without body inference. The compiler solves one contract per private parameter across the module's bodies and calls. Different nominal domains or Bool/numeric uses conflict; this is monomorphic inference, not automatic generic specialization. An unconstrained parameter rejects even when its function is unused. Conversion contexts are resolved after call/body constraints, so declaration order cannot choose an operand's domain. Multiple incompatible contexts for an otherwise unresolved conversion operand require an annotation.
S-INFER-008 separately admits a bounded private explicitly view-mode resource type
hole; it does not infer modes or broaden the scalar/copyable rules above.

<a id="s-outcome-008"></a>
<a id="s-outcome-009"></a>
<a id="s-outcome-010"></a>
<a id="s-outcome-011"></a>
<a id="s-outcome-012"></a>
<a id="s-outcome-013"></a>
<a id="s-outcome-014"></a>
<a id="s-outcome-015"></a>
**S-OUTCOME-008 through S-OUTCOME-015 - Compound payloads and returned matches.** A copyable alternative may carry interleaved scalars, booleans, records and other copyable alternatives. Each field binds as its declared type. Public contracts require the public closure of every referenced field. A Result's error can itself be a copyable record. Active leaves occupy consecutive positions in declaration order. Copying or matching never changes the nominal contract. A failed field guard cannot publish a partial fresh result.

A match arm may use a block or a single explicit return. `return match work { Ok(x) => x; Err(e) => e; };` shares the return across its arms. The scrutinee is evaluated once. Only the selected arm computes its result. Ordinary exhaustiveness, payload binding and return-type checks apply.

[Earlier outcome rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-outcome-008)

<a id="s-outcome-016"></a>
<a id="s-outcome-017"></a>
<a id="s-outcome-018"></a>
<a id="s-outcome-019"></a>
<a id="s-outcome-020"></a>
<a id="s-outcome-021"></a>
<a id="s-outcome-022"></a>
<a id="s-outcome-023"></a>
<a id="s-outcome-024"></a>
<a id="s-outcome-025"></a>
<a id="s-outcome-026"></a>
<a id="s-outcome-027"></a>
<a id="s-outcome-028"></a>
<a id="s-outcome-029"></a>
<a id="s-outcome-030"></a>
<a id="s-outcome-031"></a>
<a id="s-outcome-032"></a>
<a id="s-outcome-033"></a>
**S-OUTCOME-016 through S-OUTCOME-033 - Expression matches.** An exhaustive `match` may supply a scalar, record or copyable alternative value. The expected type or a ground arm fixes the common result contract. Arms must agree on the nominal type. Constructor payloads have that arm's lexical scope and are evaluated only after its tag is selected. An expression join preserves the entering duties. A copied result neither transfers an owner nor extends the lifetime of an unrelated loan.

A match may appear beside live resources, in a marked scope, inside an iteration or on an argument path. Helpers may use providers and resource operations if their own contracts and the duty state at the join admit the call. Private callers, public functions and imported helpers use the same rule. Before resuming, a call closes temporary windows and references. Ordinary return arms, traps and Result propagation retain their own cleanup paths. [Expression and record cases](../tests/component/test_record_field_scopes.py)

[Earlier outcome rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-outcome-016)

<a id="s-infer-007"></a>
**S-INFER-007 - Numeric predicates with intrinsic Bool results.** An explicit
numeric template MAY return unshadowed intrinsic Bool instead of its numeric
binder. This applies to private templates, canonically public Source schemes
and required self-contained package definitions, preserving each route's existing
parameter/closure limits. A lexical binder named `Bool` remains the numeric
binder; a separately declared type named Bool is not intrinsic Bool. Other fixed
numeric results, Result/record/owner/view results and effect/custody extensions
remain unsupported.

The numeric instance identity and expression result are distinct. Each call MUST
allocate its fresh numeric T request using the existing exact binder-argument
constraints; its expression result is independently fixed intrinsic Bool. An
expected Bool result MUST NOT select a numeric domain, unify T with Bool or
supply a default. Bare numeric actuals without an exact numeric anchor refuse
S_INFERENCE. This distinction MUST hold in both ordinary expression checking
and watched private-signature discovery. Fixed Bool auxiliaries keep their own
closed cells. The instance key is the defining declaration and exact nominal T. A result or auxiliary value does not affect specialization.

A S-OUTCOME-022 arm-root scan MAY read a predicate's already checked fixed Bool
result metadata without requesting an instance, checking its body or inferring
its numeric arguments. Every arm then undergoes ordinary checking once, which
still MUST determine T and validate the demanded instance. An unselected arm
cannot hide bad typing, numeric ambiguity, effects or invalid body arithmetic.
Numeric literal-only match results and generic T-result calls gain no anchor.
Unused public scheme preflight and deferred dependent typing retain their prior
meaning; no representative T or universal generic proof is introduced.

For example, a concrete wrapper retains intrinsic Bool directly:

```vive
module numeric_predicates;
pub domain N=0..9;
pub earlier[T](a:T,b:T)->Bool { return a<b; }
pub run(a:N,b:N)->Bool { return earlier(a,b); }
```

Public header/query relationships and required package definitions retain their
existing schemas, canonical origins, preflight, consumer-local physical routing
and logical dependency/cache freshness. Original generic schemes remain
Source-level contracts, never native entries. Concrete package wrappers retain
their existing guarded word ABI, including the already supported logical Bool
result. No new native Bool or generic entry is introduced. Existing Source/private/artifact cohorts and all prior resource/effect
permissions remain distinct.

The [independent packet](../../surface/tests/inference/numeric-predicates/README.md),
[adoption](../../surface/tests/inference/numeric-predicates/ADOPTION.json) and
[qualification](../../surface/tests/inference/numeric-predicates/QUALIFIED.md) preserve the old artifact Bool-result actor
and its golden history unchanged, adopting only that named result refusal.
No performance, token, size, generic-native or theorem claim follows.

The maintained [std.order](../std/order.vive) module is ordinary Source using
these existing scheme profiles. `min` and `max` return the exact caller numeric
T; `same`, `less` and inclusive `within` return intrinsic Bool. Every numeric
argument retains exact nominal identity. Reversed interval endpoints yield false
under the declared conjunction. The module adds no conversion, numeric default,
implicit search path or compiler primitive. Vendor its source explicitly, or use
existing required package transport. Its [finite application checks](../tests/stdlib/order/QUALIFIED.md)
cover its own source/module boundary and do not widen S-INFER-007.

<a id="s-infer-006"></a>
**S-INFER-006 - Intrinsic Bool package auxiliaries.** A required self-contained
numeric definition under S-INFER-005 MAY additionally declare fixed intrinsic
Bool value parameters, interleaved with its numeric binder parameters. Every
parameter MUST have an explicit value contract equal to that one binder or
intrinsic Bool; the result MUST remain exactly the binder except for the
S-INFER-007 fixed intrinsic Bool predicate result. A lexical numeric
binder named `Bool` takes precedence: occurrences of its name are numeric binder
positions, not intrinsic Bool auxiliaries. Existing zero-parameter and result-
context cases remain unchanged; no numeric nominal default is introduced.

The existing checked closed-auxiliary rules apply unchanged to transported
definitions. A Bool actual cannot satisfy a numeric binder, a numeric actual
cannot satisfy intrinsic Bool, and equal bounds cannot merge distinct nominal
contracts. Bool arguments remain ordinary evaluated values. Values do not modify the specialization key.

Normal parsing/preflight, required authored definition bytes, canonical origin,
consumer-local instance routing and logical dependency/cache freshness remain
mandatory. No payload schema, type-closure serialization or native generic ABI
is added. Other closed numeric types, helper/import/provider/effect closures,
other non-binder results, owner/view/record/outcome contracts and non-value access
remain excluded from this package transport. Existing Source/private schemes
retain their broader, separately checked auxiliary profiles.

The [frozen packet](../../surface/tests/inference/package-bool-auxiliaries/README.md),
[manual expectations](../../surface/tests/inference/package-bool-auxiliaries/EXPECTED.json),
[adoption](../../surface/tests/inference/package-bool-auxiliaries/ADOPTION.json) and
[qualification](../../surface/tests/inference/package-bool-auxiliaries/QUALIFIED.md) preserve the original all-T corpus. Only its
named previously refused intrinsic-Bool actor is newly adopted; original bytes
and expectation history are retained. The six manual histories use two-input
concrete wrappers that compute Bool in Source. They do not establish a raw
third-argument native Bool guard. No performance, token, size or theorem claim
follows from this bounded transport permission.

<a id="s-infer-005"></a>
**S-INFER-005 - Required numeric definitions in package artifacts.** A logical
package interface MAY carry a public numeric scheme as required authored Source
input when it is one self-contained pure ordinary definition with one explicit
numeric binder, every parameter a value exactly that binder, and a result
exactly the binder. S-INFER-006 separately extends these inputs with intrinsic
Bool; S-INFER-007 separately permits a fixed intrinsic Bool predicate result. Zero-parameter definitions retain ordinary exact caller/result
context inference and do not introduce a nominal default. Each required row MUST contain precisely that
one definition and its canonical declaring package/module origin. Several schemes and ordinary members may share an interface.

The authored definition is semantic interface content, not optional optimization
summary or concrete body publication. Packing without summaries or selected
concrete bodies MUST preserve it. Scheme-free interfaces retain their existing
wire shape. Serialization sorts scheme rows deterministically. Reload MUST use
the ordinary Source parser and preflight, validating row name, origin/module,
unique declaration and full supported shape before any demand. Unicode source
coordinates MUST preserve the actual authored declaration slice. Malformed
payloads, duplicate/conflicting names and zero-demand lexical failures refuse.
Preflight does not choose a representative domain or prove all future instances.

Apart from S-INFER-006 intrinsic Bool inputs, this profile excludes
helper/import/provider/effect closures, other fixed auxiliary parameters,
non-binder results other than S-INFER-007 intrinsic Bool,
record/outcome/owner/view contracts and bodyless
interface scheme declarations. Existing private templates and broader Source-only
public schemes retain their own profiles and qualification. Each downstream call
MUST demand an ordinary fully checked instance under its exact caller nominal
contract, including caller-private domains; equal bounds do not merge identities.

The scheme's declaring identity remains canonical. Generated physical workers
MUST additionally distinguish consumer package identity and be routed into actual
local consumer Source units; an archived definition is not a file dependency or
a new native generic entry. Concrete wrappers retain existing native signatures,
guards and provider authority. Existing logical `module/*` semantic dependencies
MUST include required definition bytes: a header-preserving body edit invalidates
demanded instances and dependent cache output. No second cache identity algorithm
is introduced, and optional summaries cannot authorize stale reuse.

The [design](../design/package-numeric-schemes.md),
[frozen packet](../../surface/tests/inference/package-numeric-schemes/README.md) and
[qualification](../../surface/tests/inference/package-numeric-schemes/QUALIFIED.md) distinguish producer-without-demand admission,
source-absent consumers, joint linking and same-cache mutation. No Core IR, ABI,
resource permission, theorem or performance claim is added.

<a id="s-infer-009"></a>
**S-INFER-009 - Explicit scalar and flat-sum results for private view inference.**
S-INFER-008's eligible private explicit-view resource type hole MAY also occur
when the helper's explicit result is a scalar leaf, including intrinsic Bool, or
a named Source sum with at least one alternative and only scalar payload leaves.
Nullary alternatives remain valid. The named result MUST have no owning carrier;
records, nested outcomes, owners, host/view descriptors and borrowed results do
not qualify. S008's original explicit scalar Result remains admitted separately.
Existing exact nominals, sum arity/width and selected payload guards are unchanged.

This extends only the shared eligibility predicate. The exact ordinary resource,
selected taking finalizer, prepared carrier authority and eligible original
formal cell MUST still be determined and validated before body inference/defaults.
The finalizer's own closed result MUST still be scalar Result; the helper result
extension does not broaden finalization policy. Private nongeneric Source body,
one explicit view hole, no authored effects, other scalar value inputs, original
public-name exclusion and read-only, custody and scope checks remain S008's.

The result annotation is required: no mode, public contract or result inference
is introduced. No AST filling or count-profile authority follows from the resolved
resource fact. The [separate qualification](../../surface/tests/inference/private-resource-view-results/QUALIFIED.md) keeps Count, Bool and
Search explicit/inferred treatments and their original vector-find input contexts
distinct from S008's scalar-Result cohort. Reused inputs are not new independent
histories. No grammar, resource operation, Core/ABI/runtime metadata, generic
borrowing, performance/size/token or native theorem change follows.

<a id="s-infer-008"></a>
**S-INFER-008 - Private explicitly readonly resource input types.** A private
ordinary monomorphic statement-bodied helper MAY omit the type of one explicitly
written view parameter when its exact ordinary finalized Source resource type is
determined before body inference and numeric defaults. The original S008 cohort
requires explicit scalar Result; S-INFER-009 separately permits explicit scalar
leaves and flat scalar-payload named sums. No authored effect annotation is
allowed, and every other parameter MUST resolve to a scalar value input under
the existing inference rules.
Original public/interface/provider/generic declarations are excluded even if
linking hides their current visibility. No access mode or result contract is
inferred by this exception.

Existing monomorphic discovery MUST establish one exact named Source resource
with its selected finalizer and prepared ordinary owner-carrier authority. The
closed finalizer signature MUST take that exact resource and return scalar Result.
Equal Core carriers, numeric defaults or a guessed resource family cannot supply
the type. Every use/call MUST agree; ambiguity, conflicts or a scalar/record/
owning-outcome/host/view-descriptor substitute reject. Before body inference, the
eligible view-hole cell MUST already contain the validated resource fact. Only
that original eligible formal cell may receive this resource fact; existing
copyable/scalar discovery remains separate. Value/edit/take/resource-result holes
and arbitrary unresolved locals gain no owner inference.

The original explicit view mode, formal token and omitted-type AST remain intact;
no annotation is inserted to manufacture parsed-profile authority. In particular,
S-ITER-004's lexical resource-count gate still requires its explicit resource type.
Exact Source nominal/finalizer/live-duty identities, ordinary owner, signature, module and scope checks, no alias/reassignment and readonly edit/take
forwarding guards remain. Existing typed calls, reference lifetime/drop and Core
admission verify the resolved body; inference grants no new resource operation.

The [qualification](../../surface/tests/inference/private-resource-views/QUALIFIED.md) keeps explicit/inferred controls, exact
Source facts and real behavior receipts separate. No public contract, mode/return
inference, count profile, AST filling, grammar, Core operation/ABI or performance/
size/token/native theorem change follows.

<a id="s-infer-004"></a>
**S-INFER-004 - Private scalar return contracts.** In scalar-0, an ordinary
private monomorphic statement-bodied function MAY omit `-> Type` when one exact
scalar result contract is determined before ordinary body checking. Every value
parameter MUST also resolve to a scalar contract, and no authored effects are
permitted. Declared numeric domains and intrinsic Bool are scalar; equal numeric
ranges do not establish nominal equivalence. Public/interface/provider/generic
contracts and non-scalar record, outcome, owner or borrowed results remain
explicit. Existing inheritance from an explicit interface is unchanged.

All calls and returns share one monomorphic result identity during the existing
watched signature discovery. Typed callers, typed operands, independent explicit
constructors or intrinsic Bool MAY establish the identity, including through
private relay calls. Declaration order and branch/call occurrence order
MUST NOT choose a different contract. Ordinary checking MUST validate every use
and branch against the resolved exact contract; conflicting nominals refuse
S_TYPE. An unresolved result refuses S_INFERENCE, even for an unused helper.
A bare numeric return or a conversion around its call MUST NOT invent a nominal
result default. Bare outcome tags likewise do not determine a complete identity.

This discovery precedes the normal checked body pass; it does not add speculative
body checking, generic requests or runtime inference. A helper result already
ground at that point MAY supply S-OUTCOME-022 arm-root evidence. That lexical scan
still does not infer helper bodies, and a later local use cannot rescue a local
unanchored literal-only match binding. Guards, effects, custody, API closure and native entry rules apply.
An edit to a private body MUST invalidate its inferred signature and dependent
checked output even when the public header/API is unchanged.

The [complete example](examples/private-scalar-return.vive),
[independent packet](../../surface/tests/inference/private-scalar-returns/DESIGN.md) and
[qualification](../../surface/tests/inference/private-scalar-returns/QUALIFIED.md) separate explicit controls, inferred returns,
order metamorphs and a same-cache nominal edit/restoration. This scalar-0 adoption
is distinct from the broader S0 candidate's omitted-result unit rules. It adds
no Core instruction, calling convention, runtime metadata or performance claim.

<a id="s-infer-002"></a>
**S-INFER-002 - Exact private copyable inputs.** A private Surface function with a
body MAY omit a copyable Result, named-outcome or closed record input annotation
when calls, explicitly typed local bindings or its explicit return contract determine the
complete nominal input contract. Direct forwarding and local aliases can carry
that fact. All uses and calls MUST agree on the same contract, even when an input
is otherwise unused. This is monomorphic inference, not generic specialization,
structural matching, widening or an implicit conversion.

An outcome constructor requires an already determined complete context; its name
or payload alone MUST NOT choose an outcome type. A record constructor names its
exact declaration; projecting a field MUST NOT select a nominal type from its
spelling or shape. An unanchored private projection rejects S_INFERENCE; a wrong
field on a known record rejects S_TYPE. Matching alternatives likewise
does not select among nominal types. A replacement assignment does not determine
a missing parameter's entry contract. Conflicts and unresolved inputs reject;
add an annotation when exact facts are insufficient. Existing scalar conversion
inference remains unchanged. Opaque owners, owning outcomes, access modes,
public input contracts and Core prototype inputs are never inferred here.
S-INFER-008 separately permits one private explicitly view-mode ordinary resource
type hole under prepared-finalizer and prebody-determination requirements.

```vive
pass(work) -> Result[Value,Error] { return work; }
```

The return contract determines `work` above, so a caller can supply a contextual
constructor. Discovery reaches a fixed point. The checker then validates every use, payload, return and custody obligation.
It adds no runtime metadata and changes no tag/payload transport. The
[independent inference corpus](../tests/inference/outcomes/README.md) retains the
explicitly annotated control, source-order cases and historical refusal promotion.
The [record inference corpus](../tests/records/inference/README.md) separately
compares explicit/inferred scalar, nested and module record inputs, canonical
context and emitted Core text. Public/Core signatures remain explicit. Facts MUST
be established before body assignments; replacing an otherwise unknown input
with a record cannot invent its entry contract. This changes neither public
scalar ABI nor private word transport and adds no runtime inference metadata.

For example, `inc(n) -> Tiny { return n + 1; }` resolves `n` to `Tiny`. A helper `narrow(n) -> Tiny { return Tiny(n); }` can instead receive a distinct declared source domain when its calls establish that domain. A second incompatible caller is an error; the compiler does not silently instantiate another helper.

<a id="s-infer-003"></a>
**S-INFER-003 - Numeric value schemes.** A bracketed value-function scheme specializes at requested nominal numeric domains. Keep public scheme declarations separate from concrete functions. A request with the same bounds and a different nominal identity is a different instance. An unused declaration is still checked for visibility, lexical bindings and the scheme's admissible form. Each requested tuple undergoes ordinary type, effect, domain and body checks.

An instance retains its declaration, substitutions and requesting source site. Its generated name cannot be authored. A public scheme is a source contract. Use a concrete wrapper as a native entry. Signature identity alone cannot authorize reuse after a body edit. A required body in a package archive must match its published contract. Typed `fn` generics use angle brackets under [S-FRAME-002](#s-frame-002).

[Earlier infer rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-infer-003)

<a id="s-result-001"></a>
<a id="s-result-002"></a>
<a id="s-result-003"></a>
<a id="s-result-004"></a>
<a id="s-result-005"></a>
**S-RESULT-001 through S-RESULT-005 - Results and propagation.** A value function can return `Result[A,E]`. `Ok(value)` and `Err(error)` both complete normally. Each carries the exact declared payload type. A caller may forward an identical Result, match both constructors or bind and copy a copyable result. A trap has its own failure path. A scalar Result uses a tag and payload word. Neither zero nor a false Boolean is an error sentinel.

Postfix `?` evaluates a Result operand once. Success yields the value in the enclosing expression. An error propagates only when its type is identical to the enclosing error type. Marked owners run their individual cleanup policies. An unmarked obligation cannot be discarded. [Result cases](../tests/results/README.md)

[Earlier result rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-result-005)

<a id="s-outcome-001"></a>
<a id="s-outcome-002"></a>
<a id="s-outcome-003"></a>
<a id="s-outcome-004"></a>
<a id="s-outcome-005"></a>
<a id="s-outcome-006"></a>
<a id="s-outcome-007"></a>
**S-OUTCOME-001 through S-OUTCOME-007 - Closed alternatives and refutable patterns.** A nominal `sum` has an ordered nonempty set of distinct cases. Each case has an ordered payload that can be empty. The expected type determines the constructor. A helper must not share the name of an alternative of its own outcome result. Qualified calls still select their declared target. Construction evaluates payloads in source order. A trap while evaluating any payload publishes no result.

A copied outcome preserves the selected tag and payload independently of later assignment. An ordinary match inspects its operand once and handles each alternative exactly once, in any order. The pattern binds the exact number of fields. Each binding is local to its arm. A refutable local such as `Ok(n) := helper() else { return Err(0); }` binds only the successful pattern. The other path must leave the continuation by returning or transferring control to an enclosing loop. An underscore can ignore a copyable field.

At a value-function export, a tag is its zero-based declaration index. The tag is followed by enough words for the widest payload. An all-nullary sum needs only a tag. The caller must supply valid active leaves and zero inactive padding. Output staging and the same nominal field layout apply on the way out. Public inputs use explicit contracts. A private input can use exact monomorphic inference. [Alternative examples](../tests/structured/README.md)

[Earlier outcome rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-outcome-001)

## Ownership and finalization

<a id="vc-004"></a>
### VC-004 - Custody survives every path

A continuing path must agree with its peers about the live duties. A loop can acquire and finish fresh duties in its body. A loop back edge or expression-match join preserves the entering duties. Postfix Result propagation requires the enclosing Result's exact error type. Its error edge runs marked keep/replace cleanup from the innermost duty outward, using the state **after** the operand returns. It releases active residents before cleanup and cannot abandon an unmarked duty. A trap, including an out-of-range provider value, is distinct from a returned error. [Composition cases](../../surface/tests/modules/composition/entry.vive)

Each live non-copy obligation has one accountable owner. A move changes that owner without changing the resource's identity. A supported return must finalize through an admitted transition, transfer responsibility or return an owned retry/pending value. The checker MUST reject an abandoned obligation; losing a variable or reclaiming memory is not evidence that an external operation completed.

**Candidate general scope policy.** `using name := acquire()?;` installs the library's admitted lexical cleanup policy immediately after successful acquisition. Ordinary owning bindings still have terminal duties; `using` selects automatic scope handling rather than weakening those duties. Moving or consuming the resource removes that scope's obsolete cleanup action. Acquisition failure creates no fictitious owner.

Cleanup follows dependencies. Reverse acquisition order is the ordinary nested case, not the definition for arbitrary graphs. Fallible cleanup must fit the enclosing outcome/effect contract. The library states whether failure consumes local custody, returns a retry owner or returns a pending obligation, and how primary and cleanup errors combine. S0 imposes no universal cleanup-error wrapper. The implemented bounded spelling
below requires an explicit `keep` or `replace` policy and omits the acquisition
`?`; the general spelling in this paragraph remains a candidate.

<a id="s-loan-001"></a>
<a id="s-loan-002"></a>
<a id="s-loan-003"></a>
<a id="s-loan-004"></a>
<a id="s-loan-005"></a>
<a id="s-loan-006"></a>
<a id="s-loan-007"></a>
**S-LOAN-001 through S-LOAN-007 - Lexical resident loans.** A registered
producer in a direct match lends a resident through the exact retained parent
reference named by the provider result origin. The success binder refers to
that lexical parent binding, even under shadowing. A numeric query can be
supplied through its own call-scoped snapshot. A private word resident such as
`cell.value` is copied through an explicit checked domain conversion. A public
copying wrapper may hide the private resident type and its provider.

An anchored resident such as [`std.deque.Iter`](#s-library-030) has no `.value`
projection. Each acquisition MUST name an explicit checked provider target
whose success output is the exact instantiated anchored carrier loaned by
the parent reference. All producers of the same Source role MUST agree on that
carrier, including its type arguments, and on the Source parent type and
parameter position. Shared physical layout does not identify two carriers.
Registered operations use the same live parent binding and edit the local
resident; published words are copies. Neither kind of resident handle can be
copied, stored or returned.

An authored helper can borrow an anchored iterator along with a `view` of its parent. In `step(view q:d.Deque, edit it:d.Iter@q)`, the iterator belongs to `q`. The parent can appear before or after the iterator. The checker infers the origin when exactly one view parameter has the role's parent type. Otherwise the declaration must name the parent with `@q`. Every call checks the actual binding, even if the caller is another helper or two deques have the same type. An `edit` iterator can advance in place. A `view` iterator cannot be passed for edit. Both remain live on success and refusal. Multiple distinct iterators may share a parent. The resolved origins appear in the source API and contribute to its fingerprint. [Deque helper example](../tests/modules/composition/deque_helpers.vive)

A package publishes each public iterator's parent resource and the resolved parent of each iterator parameter. A separate `implements` body can rename its parameters. The dependency follows the corresponding positions. A public forwarding declaration inherits the origin. The same rules hold when the issuer and helper are in independently compiled packages. A client can acquire an iterator from a package in a lexical match and lend it to a helper from another package. A public iterator still cannot escape its arm as a value. [Source and archive cases](../../core/tests/integration/packages/mixed_oracle.py)

A live resident prevents editing or taking its parent. Other owners follow the ordinary transfer and branch-join rules. An arm can take an unrelated owner, acquire a marked owner or return an independent owning value. A break or continue ends the loans opened since entry to the target loop. Loans enclosing that loop remain live.

On arm exit, release the resident and any parent reference opened by the arm. A borrowed input or an outer arm keeps its own reference. Producer refusal creates no resident. A return evaluates its result, closes lexical loans in reverse order, then publishes the result. Copyable results are snapshotted and checked before the loans close. Propagation closes lexical loans before applying the marked-owner policies. Traps unwind the loans before settling the owners still live at the failing instruction. Unmarked duties cannot be abandoned. [Nested exits](../tests/modules/composition/resident.vive)

[Earlier loan rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-loan-001)

<a id="s-owner-001"></a>
**S-OWNER-001 - Experimental opaque synchronous owners.** The callable
`--core-library` profile admits a private declaration
`resource Handle using finish;`. `Handle` MUST resolve to an opaque nongeneric
ordinary Core nominal with no shared-view anchor or paired roots. Host-owned types, generic
families, exposed representations and borrowed owners reject in this implicit profile.
S-LIBRARY-002 separately admits explicit private word instances. The declaration
selects `finish` explicitly; neither the nominal resource flag nor matching exit
masks select a finalizer automatically.

A private bodyless acquisition declaration returns `Result[Handle,Error]` and
binds one vacant Core owner that is live only on success. An acquisition can supply a match, a marked binding, a returned value or an owning argument under S-MODULE-023. Opening `Ok(handle)` transfers custody of its owner. Copying or discarding it is invalid. The error payload retains its ordinary scalar domain guard.
An acquisition refusal creates no owner. An unused scalar success word from an
acquisition carries no owner and is not an application payload.

Private Core prototypes use `edit handle:Handle` to retain that exact owner on
both ordinary exits, or `take handle:Handle` to consume it on both.
S-LIBRARY-024 separately admits one call-scoped immutable view over an ordinary
word-buffer owner; its temporary reference is dropped on both ordinary exits. Check each supplied owner independently by nominal identity and mode. Exact
nominal identity is preserved. In the original one-owner path, its Surface
parameter name may differ: that sole checked nominal/mode identifies the Core
owner formal unambiguously. Scalar inputs still use the existing exact-name
contract. Source argument evaluation order and Core physical formal order both
remain unchanged. `edit` is exclusive retained
custody, not a promise of read-only behavior. Scalar inputs are still value
snapshots, and scalar Result payloads retain both-exit guards and explicit
singleton reconstruction. The selected trap finalizer MUST take only this owner
and consume it on both exits; retained-custody refusal is not total cleanup.

The designated finalizer's complete checked Source result MUST be non-linear:
neither `Result` arm may contain an owned resource, owning sum or owned product.
This is checked for every `resource ... using ...` declaration after its exact
taking-input and `Result` requirements, at the designated finalizer token.
`S_RESOURCE` reports “resource finalizer must consume its owner without returning
an owned value on either exit”. Consuming the original input alone does not make
an operation terminal when it publishes a fresh owned output place. Supported
copyable cleanup payloads are not banned; this global condition is not the
stricter scalar/physical-output phase-map gate of S-OWNER-016.

An owner-producing operation remains legal as an explicitly called transfer:
match its result and settle or transfer the returned duty. To migrate an invalid
designation, select a genuinely non-owning terminal for `using` and call the
owned transfer explicitly. No recursive implicit cleanup chain is introduced.

Ordinary finalization and error combination use explicit Surface calls and
matches unless a binding selects S-OWNER-012. All continuing branches MUST agree on owner custody; terminal branches
may consume and return while another branch retains its own live path. A live
owner cannot leave its acquisition arm, be assigned, be passed to an unrestricted
Surface function, or survive an ordinary caller return or `?` propagation.
S-OWNER-004 separately permits private retained/consuming owner helpers. A consuming call may
precede such a return. Short-circuit paths cannot disagree about consumption.
S-OWNER-005 permits loops that retain entry custody. Direct acquisition inside a
loop and helper calls hiding an acquisition while a caller owner is live remain
unsupported. S-OWNER-006 admits simultaneous opaque acquisitions with nested consumption.
A new owner may also be acquired after the preceding owner has been consumed.

While an owner is live, modeled Surface arithmetic/domain traps and the error
continuation of a checked shared Surface helper invoke its selected finalizer
exactly once. Both ordinary finalizer outcomes then continue the trap without
publishing caller outputs. Discarded cleanup payloads are not domain-guarded
again. Argument evaluation precedes the consuming call, so an argument trap
still finalizes the live owner. Once the consuming call returns, even a failing
returned-payload guard MUST NOT finalize it again. Core Fault, native faults,
process death, asynchronous cancellation and remote protocol completion are
outside this guarantee. Ordinary exit metadata does not certify fault freedom.

The [finalizer-output packet](../tests/resources/finalizer-owned-results/CONTRACT.md)
separates owned success/error designations from the exact same explicit repack
operation and a copyable nonzero cleanup payload5. At `1f3b8a577`, old tools
`3555c8cd6` actually admit all four Source APIs and the provider. Both invalid
cleanup clients emit but fail Core admission in both call modes; no invalid
native program is run. Both positives pass Core admission. An initial Reference
invocation from the wrong working directory fails `unknown module Vive`; the
corrected four Core-directory invocations pass eight literal observations.

Tools `40b77eb07d6d6feaad83a194d2c19f59936ca043` build successfully in55.558
seconds; focused96 passes0 (10.698 unittest/10.807885758 supervised seconds).
At `d0de5b37286ce69458e55a4a105a8dca83ef1f9c`, the [runtime receiver](../tests/resources/finalizer-owned-results/check.py)
passes55 expected statuses (49zero/six Source refusals2), eight Reference and
16 native observations across four positive cells. Eight executable ELFs are
retired (125408 logical/131072 allocated bytes). Complete word frames, false-path
sentinels, output canaries and actual C prototypes are checked; invalid Source
API/emission requests refuse before artifact publication. Only the scalar
Payload5 control is qualified here; copyable record/named payload positives
remain unrun. The [adoption sidecar](../tests/resources/finalizer-owned-results/ADOPTION.json)
preserves the S-OWNER-016 `FINALIZER-OUTPUTS.json` and `01d127` baseline; current
bad-using and unused-bad-member recipes now refuse at `using` even when unrolled.
The last full2883 remains at pre-guard `3555c8cd6`; no fresh full suite, invalid
native execution, general native proof or external-resource guarantee is claimed.

Both emitters use existing typed Core calls and nominal local slots. Complete
linked source MUST still pass Core checking; the generated client retains its
imports and requires any foreign grant for the original declaring module. No
owner crosses the public word-only export ABI. This is not general `using`
binding expansion, a universal cleanup-error wrapper or completion of all
resource profiles. The [source and replay guide](../tests/resources/owned/README.md)
and [independent evidence](../../docs/spec/results/surface-owners.json) distinguish
the unchanged thirteen-case oracle from later boundary and mutation holdouts.
The [direct-owner replay](../../docs/spec/results/surface-owner-direct.json)
additionally checks wrapper-free binding and mixed scalar/owner order.

<a id="s-owner-002"></a>
<a id="s-owner-003"></a>
**S-OWNER-002 through S-OWNER-003 - Owner transitions.** A provider prototype maps each alternative onto the exact live places on its corresponding exit. A taking operation can return the original owner on refusal, a replacement owner on success or different owner types on the two exits. Arbitrary word carriers do not authorize a transition. Validate retained inputs, active payload types, finalizers and protocol duties before using a projected result.

A match takes custody of active owning fields before checking guarded scalar values. A borrowed field stays tied to its declared backing. Ordinary provider refusal, a returned error and a trap have different effects on publication and cleanup. [Checked provider transitions](../tests/modules/composition/provider.vive)

[Earlier owner rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-owner-002)

<a id="s-owner-004"></a>
<a id="s-owner-005"></a>
<a id="s-owner-006"></a>
**S-OWNER-004 through S-OWNER-006 - Retained and taking inputs.** A resource argument identifies an exact live binding. A read-only view cannot be upgraded to edit or take. An edit retains the owner on both exits. A taking group transfers the innermost live duties together, in source order. Owners with the same physical representation can still be distinguished by name and defining module. A taking call may carry other scalar, host or view inputs. Its declared exits determine which owners return.

A loop back edge must agree with the entering custody state. Other exits must account for their live duties. Nested calls and lexical acquisitions have no independent owner-count limit. A pending duty without a permitted terminal action still requires an explicit transfer or settlement. [Owner composition](../tests/modules/composition/boxes.vive)

[Earlier owner rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-owner-004)

<a id="s-owner-007"></a>
**S-OWNER-007 - Private view-dependent duties.** The experimental
`emit-core-unit` profile selects a private procedure with one
explicit `view root:Root` and one `take duty:Duty` parameter per selected body.
The two resource types are declared privately without `using`. They MUST be
associated by a private, explicitly typed Core terminal prototype: one retained
`slice<word>` root and one opaque, non-constructible, non-host-owned nominal
anchored directly to that exact view. The public checked declaration MUST
consume the duty on both ordinary exits, retain the view on both and contain no
other formal roles. Generic or constrained procedures, alternate/paired roots,
projected fields and public pending types reject. Ordinary public procedures and lexically imported modules can coexist with private duties and terminals. Only the defining module can select its own unit for emission. Each duty needs its matching terminal. [Private units](../tests/component/test_operation_units.py)
Closed nominal arguments, physical types, formal order and anchor identity come
from that checked declaration; equal layouts or equal-range views cannot supply
an alternate dependency.

```vive
module retire;
domain Done = 0..0;
resource Slot;
resource Ready;
close_ready(view slot:Slot, take ready:Ready) -> Result[Done,Done];

retire(view slot:Slot, take ready:Ready) -> Result[Done,Done] {
    return close_ready(slot,ready);
}
```

The terminal prototype MUST name both checked incoming roles exactly once with
`view` and `take`, in either source order. Its outputless ordinary exits require
explicit singleton numeric Result payloads; success and refusal retain different
tags even when both payloads are zero. Body parameter names and order may differ:
the one declared view/duty association fixes the anchor. Source code gains no
constructor, issuer or private provider access.

Every ordinary body return MUST consume its duty and retain its view. A duty or
view MUST NOT be copied, reassigned or used as a scalar. While the duty is live,
only the checked terminal call is admitted: arithmetic, conversions and other
calls reject, including constant arithmetic. An early return or propagation
that would abandon the duty rejects. Branches and loop continuations retain
consistent custody. Literals, copies and comparisons of already checked closed
values remain available; they create no failing range edge. The duty has no
trap finalizer. After consumption, closed-value work keeps its ordinary range
checks; a modeled trap retains the view and publishes no output words.

`emit-core-unit --entry NAME --core-library FILE --output FILE` emits private
`surface_NAME` with typed root/duty inputs and the existing closed-value output
layout. Provider/reserved-name collisions reject. The complete generated graph
still requires ordinary Core admission. This command does not grant a native
owning entry or change `emit-core-export`; split owning outcomes, general
pending cleanup, cancellation and OS adapters remain outside the profile.
[Independent receivers and rejection cases](../tests/operations/retire/README.md)
distinguish actual terminal success, controlled consuming refusal, post-consumption
domain failure and allocation denial before the duty exists.

<a id="s-owner-008"></a>
**S-OWNER-008 - Private whole-operation forwarding.** A standalone private
module may forward a closed public operation from an explicit checked
`--core-library` provider:

```vive
module completion;
finish = core.target_first(value:0);
```

The qualifier `core` selects that provider only when no ordinary Surface import
has that name. An explicit import named `core` keeps S-MODULE-004 resolution.
The operation profile MUST contain only private forwarding declarations: imports,
local types, ordinary bodies, public declarations and a declaration named `core`
reject. Its units cannot be imported as Surface modules.

The checked operation MUST have one `slice<word>` root retained at entry and on
both ordinary exits. Remaining closed roles may be word buffers or opaque ordinary
nominals anchored directly to that exact root, with their complete nominal type
arguments. Generic/constrained procedures, finite families, alternative or paired
dependencies, projected anchors, constructible or host-owned nominals reject.
Every word role MUST be an input retained on both exits and MUST be bound by
name to an integer literal in `0..4294967295`. Unknown, repeated or resource
bindings, expressions, Boolean words and out-of-range literals reject. No
unvalidated scalar argument enters beside a live duty.

The remaining signature is the complete provider boundary: role order, exact
closed types, anchors, entry occupancy and both ordinary exit sets. For
`target_first`, success returns the backing buffer and a separate `LateAck`
duty; refusal returns the original `Read<Both>`. Both consume the target receipt
and retain the exact view. A same-typed second view cannot substitute. These
roles are private flat Core slots, not a stored product, scalar Result tag or
new host representation. The explicit product candidate remains unimplemented.

`emit-core-unit` emits private `surface_NAME`, creates the bound local words,
calls the selected public operation and drops those words on each ordinary
exit. Retention does not imply read-only access: the provider may overwrite its
private word arguments. The binding does not promise to return their values.
Provider/reserved-name collisions reject. The generated graph MUST still pass
ordinary Core admission. No finalizer, wait, cancellation, duty-abandoning
trap or runtime allocation is synthesized. This rule neither authenticates
external completion nor proves native behavior.

Private authoring context MUST retain all remaining typed roles and both exit
sets, including in `source` and `auto` formats. Ordinary public `api`, standalone
execution and native export remain closed to these units. Context source
revisions do not bind the provider or compiler; re-query the explicit provider
when checking or emitting. Destructuring, general bodies, captured resources,
stored closures and async adapters remain outside this profile.

<a id="s-owner-009"></a>

**S-OWNER-009 - Private operation continuations.** A standalone module may
declare one private operation with a success body, a refusal body, or both:

```vive
module completion;
finish = core.target_first(value:0) {
  observed := 777;
  exchange(data, 0, observed) else {}
  drop(data);
  return (observed, late);
}
```

The selected checked provider and literal bindings MUST satisfy S-OWNER-008.
The module MUST contain exactly this private declaration: no imports, local
types, aliases, ordinary functions or public declaration. An explicit import
named `core` retains its Surface meaning and does not admit an operation body.
The closing brace terminates the declaration, without a trailing semicolon.
The experimental explicit `ok`/`err` wrapper is not an additional source spelling.

The following body handles ordinary success; `else { ... }` handles ordinary
refusal. An omitted body forwards its complete exit unchanged. A written body
MUST finish with `return (roles...);`, or the terminal call in S-OWNER-010. A return names every remaining live non-root
role exactly once. The original exact root remains live implicitly. A written
empty body, a missing duty, a spent role, or an action after return rejects.
Return-list order asserts membership, not positional transport order.

The admitted actions are `name := literal;`, `drop(name);`, and
`exchange(buffer, index, word) else {}`. Each local has private raw Core-word
type. Local names MUST be distinct within a branch and MUST NOT shadow any
provider role, including hidden bound words. Initializers and indices MUST be
integer literals within `0..4294967295`. Exchange requires a live word buffer
and live word; its explicit empty refusal body continues with the unchanged
operands. Nonempty or omitted exchange-refusal bodies reject. Disposal requires
a live word or word buffer; the root and opaque duties acquire no disposer.

An observed word may contain all 64 bits. This profile provides no arithmetic,
comparison, annotation, domain conversion or stored
outcome for that word. In particular, no narrowing guard may introduce a trap
that abandons a live duty. Check the full frame, including hidden operands and branch locals.

The compiler derives all private roles, types, exact anchors and ordinary exits.
Formal order is incoming provider order, surviving body-local outputs by first
initialization (success then refusal), then remaining provider outputs in their
original order. Omitted exits preserve every role even when a later provider
query adds a duty; a written exit must explicitly account for the new role.
Reusing parsed syntax MUST NOT reuse earlier provider facts or lexical identities.

`check`, `emit-core-unit` and all private context formats retain this complete
contract. Context additionally includes the authored declaration and distinguishes
written bodies from identity-forwarded exits. Source maps identify each explicit
action; generated identity forwarding maps to the declaration. Core admission
still must check the emitted graph. Public API selection, standalone execution,
native owning export, imported operation units and named scalar-body editing
remain closed. A source revision binds neither the provider nor compiler.

This rule adds no Core instruction, stored product, callback object, implicit
finalizer, cancellation, wait or runtime allocation. A custody contract does not
authenticate a completion event or establish behavior equivalence. The
[independent admission and behavior controls](../tests/operations/composition/ADMISSION.md)
retain those distinct obligations.

<a id="s-owner-010"></a>

**S-OWNER-010 - Bounded nested operation continuations.** The private standalone
profile of S-OWNER-009 may end a written body with a checked operation call:

```vive
module settlement;
finish = core.late_ack() {
  recycle() {
    close_ready() both { return (reused:1); }
  } else { return (reused:0); }
}
```

The initial `core.NAME` selects the sole provider. Nested `NAME` and `core.NAME`
resolve only to that provider's public callable declarations. A call matching
the private entry's name MUST use `core.`. Calls to provider operations named
`drop` or `exchange` also require qualification. There is no import search,
overload selection or dynamic dispatch.

A nested call MUST have success and refusal bodies. `both { ... }` explicitly
selects one authored policy for both outcomes and requires identical complete
post-call live frames. Equal frames do not establish equal behavior. Calls and
returns terminate their sequence. A nested leaf returns the enclosing initial
outcome; an inner refusal does not become the outer refusal automatically.

Actuals use `formal:role`. Each actual MUST satisfy the checked formal's closed
type, exact anchor, entry occupancy and both ordinary exits. An omitted incoming
resource role requires exactly one matching live role; spelling cannot resolve
ambiguity. Word inputs require explicit bindings. Omitted outputs take their
formal names only when compatible and vacant. Calls retain the original exact
root. A new provider obligation MUST be retained or explicitly repaired.

Bare return entries retain membership semantics. A binding `field:literal` or
`field:word` instead introduces a semantic word-result field. Collect the initial
success fields before provider elaboration, ordered by ASCII spelling. Every
leaf of that success outcome MUST bind exactly those fields once. Labels MUST
NOT shadow provider slots or live roles. Initial refusal cannot bind success
fields, and bare words cannot replace named fields when a result row exists.
Opaque duties remain membership entries. Permuting field bindings preserves
transport order; renaming a field can change the derived interface. Result
fields lower to ordinary flat Core roles, not a stored product.

All leaves returning the same initial outcome MUST have the same complete live
frame. An incompatible frame reports `S_TREE_RETURN`, the earlier return and
typed role differences with exact anchors; it supplies no implicit disposer.
Later receipts cannot be invented as inputs. Distinct resources remain separate
until checked calls explicitly discharge or transfer their obligations.

The existing raw-word locals, bounded literals, exchange refusal and disposal
rules remain. Hidden initial literal operands are initialized before the first
call and disposed on both ordinary exits. They are unavailable to authored
bodies. A local slot has one fixed
type and cannot be redeclared while occupied. Every expanded action and transfer must satisfy its continuation.

Normal `check`, private context and `emit-core-unit` identify this profile as
`private-nested-operation-continuation`. Context preserves source, ordered roles,
types, anchors, both exits, bound literals and identity-forwarded exits. Its
`result_fields` lists semantic labels in contract order, or an empty list for
ordinary membership alone. Core admission remains `not-run` until the emitted
unit is actually checked. Source revisions do not bind external providers;
after a provider edit, query and regenerate the complete unit. Type-correct
stale Core alone cannot establish semantic freshness.

Flat programs retain S-OWNER-009 contracts and diagnostics. Imported private
units, public API selection, ordinary execution, owning host exports and scalar
body editing remain excluded. This extension adds no Core instruction, runtime
object, raw-word conversion, implicit cleanup, concurrency or physical I/O
guarantee. Its [independent public-tool and native qualification](../tests/operations/settlement/nested/source/integration/ADMISSION.md)
is separate from internal experimental receipts and broader S0 admission.

<a id="s-owner-011"></a>
**S-OWNER-011 - Lexical incoming roles and terminal handlers.** A private standalone
operation may declare additional caller-held roles before its initial selector:

```vive
module lexical;
finish(ack:late_ack.notice(slot)) = core.target_first(value:0) {
  late_ack(notice:ack) {
    recycle() { return on_ready(); } else { return on_retired(); }
  } else { return on_late(); }
} else { return on_pending(); }
```

The header `local:operation.formal(root)` selects one public provider operation's
incoming formal. It declares a required caller-held value with that exact closed
type and anchor. It does not call the selected operation, construct a receipt or
authenticate an event. The selected formal MUST be incoming, anchored to the
initial retained word-slice root, and distinct from every existing or hidden
initial role. Unanchored additional inputs and a second root are unsupported.
Every initial word formal MUST be bound to a literal within `0..4294967295`.

The balanced header followed by `=` selects this grammar. It does not change
scalar parameter declarations or the initial-outcome return rules of S-OWNER-010.
The initial and every written nested call require both ordinary continuations.
Each block contains exactly one terminal call or return. Calls use the same
public provider, explicit `formal:role` bindings, unique exact-type/anchor input
inference and vacant output slots as the nested profile. An explicit input
cannot invent a missing value. Hidden initial literal operands are inaccessible.

`return handler(...)` calls a static provider operation and forwards its success
and refusal as the corresponding outer outcomes. Untouched live roles accompany
both outcomes. Alternatively, `return ok(roles...);` or `return err(roles...);`
selects an outer outcome directly. Each list names every live non-root role once;
order asserts membership and does not permute transport. Call a provider operation
named `ok` or `err` as `core.ok(...)` or `core.err(...)` in a terminal return.

Every return to one outer outcome MUST have the same complete role identities,
types, anchors and occupancies. Incompatible frames reject with `S_LEX_RETURN`;
there is no synthesized join, disposer or recovery policy. New word outputs use
canonical ASCII field-name order; renaming a field can change the private ABI.
Both outer outcomes must be defined. A terminal handler expands into an ordinary
call and two complete returns, not a closure or captured continuation.

This profile permits one private declaration, one provider and one root, with no
imports, local type declarations or neighboring functions. It adds no raw arithmetic, stored linear
sum, implicit cancellation/wait/finalizer, scheduler or physical I/O guarantee.

Normal `check`, context and `emit-core-unit` identify
`private-lexical-operation-continuation`. The derived public API remains empty;
public entry selection, imports of this private unit, scalar body editing and
owning host exports reject. All context formats preserve the entire declaration,
header locations, each resolved call and its location, exact bindings, ambient
roles and both live exit sets. Generated instructions have explicit source origins.
Source snapshots detect edits during checking; they do not bind external provider
behavior. Re-query and regenerate after provider changes. The emitted procedure
still requires ordinary Core admission and independent native validation.

See the [admission and qualification guide](../tests/operations/whole_read/lexical/ADMISSION.md).
The finite receiver suite includes handler refusal, retained duties, allocation
denial and type-correct wrong-value controls. It is not a general refinement proof
or evidence of the whole-agent token-efficiency target.

## Access, dependencies and validity

<a id="s-owner-012"></a>
<a id="s-owner-013"></a>
<a id="s-owner-014"></a>
<a id="s-owner-015"></a>
<a id="s-owner-016"></a>
**S-OWNER-012 through S-OWNER-016 - Marked failure and iteration-local ownership.** `using keep handle := acquire(args);` or `using replace handle := acquire(args);` binds a successful `Result[Owner,Error]` for the enclosing lexical block. Acquisition refusal propagates the error after cleanup of earlier marked owners. A marker's finalizer must take the owner on both exits and return the enclosing error type. Success still requires explicit consumption or transfer.

Each remaining marked owner is finalized once in reverse acquisition order. `keep` preserves the current error on finalizer failure. `replace` substitutes that finalizer's error. A successful finalizer leaves the error intact. A consuming call removes transferred duties before post-call cleanup. Provider payloads undergo domain checks even when their value would be discarded. An invalid payload traps. `Err(0)` remains an ordinary error.

Explicit error returns and exact-error postfix propagation follow the duties live after the operand returns. An assignment, field update, argument or return can contain propagation. Each binding has its own policy. Propagation releases active resident loans before cleanup and cannot abandon an unmarked duty. A caller failing before transfer still owns its pending arguments. A callee owns transferred arguments during entry guards.

Within a loop, a fresh owner may pass through an alternative, a stored provider transition or another helper. All continuations must settle it or return it to an admissible frame. An incoming retained view grants no terminal authority. [Iteration cases](../tests/component/test_iteration_local_transitions.py) · [Marked propagation and finalizer order](../tests/component/test_composable_modules.py)

[Earlier owner rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-owner-012)

<a id="vc-005"></a>
### VC-005 - Loans refer to actual backing

**Owned octets.** A live `buffer<u8>`, `ref<buffer<u8>>` or `slice<u8>` can lend its initialized extent as `bytes` for a call. Only the direct exclusive buffer can lend `mutbytes`. The actual can be the whole place or a window `data[first,count]`. Bounds and separation are checked before transfer. Shared loans can overlap. A writer needs exclusive access to its range, including against other live views. Last use releases local views when their dependents have ended. The caller recovers the same storage after either ordinary exit. Completed writes remain visible even if the callee refuses. [Checked octet loans](../../core/std/tests/byte_buffer/main.vive)

The generic map's `Iter<K,V>` anchors its cursor to a shared map view. Each step lends the original key and value. A `Drain<K,V>` takes the map and yields owned entries. Finishing an empty drain returns the backing. Refusal retains the drain. Closing can also dispose of remaining entries.

An index or capacity supplied to a storage operation stays read-only unless that place also serves as a destination. Reserving a buffer changes its storage. Moving a resident between sparse slots can change both stores. Neither operation edits its numeric selectors.

**Fields and anchors.** A shared reference names the actual projected place. Mutating a disjoint sibling through a helper preserves the loan. Overlapping edits, transfers and disposal must wait until last use. A single-anchor record or variant may contain immutable `bytes`, `ref<T>` and `slice<T>` fields. Every possible origin of a stored loan must derive from the exact shared view named by the aggregate's slot. An extracted field can outlive the aggregate while retaining its backing. The anchor occupies no storage. This grants no right to store an unanchored loan or use a borrowed generic argument in a heap collection. [Borrowed map fields](../../core/std/map.md)

The parent view MUST remain live after construction moves the payloads. To lend the parent's entire byte range as a field, first open another window covering that range. Unpacking the record or matching the variant returns the original descriptors. The [KV wire format](../../examples/durable-kv/wire/wire.vive) uses a sealed UTF-8 key and a value slice. A caller cannot manufacture the key or refill storage while its loan is live.

A private anchored value can also carry evidence. In the [KV journal](../../examples/durable-kv/journal/journal.vive) a receipt borrows the exact store through its file until acknowledgement consumes it. This prevents a skipped sync, an intervening revision, a substituted view or a second acknowledgement in the checked client. The [journal proof](../../core/tests/integration/foreign_callback/README.md#journal-writes-before-acknowledgement) ties acknowledgement to successful writes and sync on the same file. Storage providers and the filesystem determine what persists.

Extracting a helper can preserve a known vacancy even when the caller passes the sparse table itself. The checked body must leave it unchanged on the exit in question. One helper may borrow the table for inspection, pass it to a joined worker, and try a fallible insertion. If every refusal path keeps the original table, a caller with a known vacancy can still insert there after refusal. An edit that writes before refusing invalidates that inference, including in a warm package cache. Package admission uses bodies in the same unit. Optional optimization summaries from other units do not strengthen the typing contract. [Executable example](../../core/tests/integration/typed_modules/frame.vive)

A loan identifies its root, footprint, access mode and lifetime. Compatible reads may coexist. An exclusive edit cannot overlap another active read or edit of the same backing. Distinct pointer values, mapping addresses, descriptors or close tokens do not establish disjoint backing. Foreign adapters must declare the real alias and dependency relationships they rely on.

Logical frame procedures can use the byte-plane and cursor libraries
directly. A plane checks a signed row pitch and separates logical
bytes from readable padding. A cursor tracks the unread byte or bit
interval of its input. For example, `invoke bit_cursor_open_be data 3 27 cursor ?`
opens the 24 bits starting at bit 3, counting from the
high bit of each byte. A 25-bit read refuses and leaves all 24 bits
available. The caller can still take 11 bits from the front and 13
from the back. The descriptor named by `@data` must accompany the
cursor across calls.
[Core row and cursor contracts](../../core/spec/SPEC.md#bounded-byte-positions) · [Framed parsing example](../../core/bench/bit-reader/cursor.vive) · [Vorbis setup parsing](../../ports/ffmpeg/vorbis/parser.vive)

A Core provider can lend a read-only byte range to a private C leaf for one synchronous call. A frontend using this facility must preserve the exact view and its lifetime through either ordinary exit. The host grants the declaring Core module. The current Surface external binding transports words. [Core foreign byte inputs](../../core/spec/SPEC.md#foreign-byte-inputs)

A typed Core provider may pass a quoted byte sequence to a synchronous read-only parameter. This lets the provider keep a fixed pattern in its own source. Surface scalar-0 keeps its existing argument grammar. [Core quoted byte arguments](../../core/spec/SPEC.md#quoted-byte-arguments)

A frontend emitting a Core byte-view call can pass one whole mutable parent together with `view[offset,0]` in either argument order. The offset may equal the parent length. A larger offset takes the refusal exit before the callee runs. A word whose value happens to be zero does not supply the literal-count evidence. This is a Core call rule. [Core byte windows](../../core/spec/SPEC.md#vc-005)

A Core provider can contract an exclusively owned initialized buffer with `buffer.shrink_to`. A resident loan must end before the call because the backing can move. The provider retains every initialized element on either ordinary exit and retains the old backing on refusal. Surface S0 has no direct contraction operation. Its private whole-operation forwarding profile continues to check the roles and exits of an explicitly supplied provider. [Core buffer contraction](../../core/spec/SPEC.md#buffer-contraction)

A child can hold a scoped exclusive or disjoint mutable loan only while the parent remains live and its conflicting authority is suspended. Join returns authority after supported completion. Loans cannot escape into a longer-lived result, container, callback, task or foreign retention without an admitted dependency contract.

A mutable byte view can supply one or more shared byte inputs to a synchronous call. The caller retains its original authority. A window bounds the temporary extent. A reference or slice returned by a logical procedure records its possible input origins. Every possible backing must remain live until last use of the result. [Returned loans and byte windows](../../core/spec/SPEC.md#vc-005)

**Anchored positions.** A position depends on the exact view specified by its slot. Two descriptors with the same extent and contents cannot substitute for each other, even when empty. An `anchored Root via field` wrapper requires a position derived from that field of that root. A paired position such as `Pair@a&b` retains both views in order. A result `ref<T>@a|b` can depend on either view and can outlive the position if its possible origins remain live. A paired position cannot escape into a heap collection or cross a freestanding owning-host boundary. [Positions in bytes](../../core/spec/SPEC.md#positions-in-immutable-bytes) · [Two-input iterators](../../core/std/borrowed-iteration.md)

Core storage can lend one owned buffer to two synchronous, disjoint mutable children. A frontend targeting this operation emits one `split.call` with the root, the cut and the ordinary operands. It preserves the two child roles through forwarding and resumes with the original owner on both ordinary exits. A bad cut refuses before callback entry. The Core callback can open a shared read view of either child and pass it to a synchronous helper. The view borrows the backing buffer. The callback ends its view and derived references before writing through either child. A provider can swap two residents using indices relative to one child. An invalid index refuses before either value moves. An exchange or swap committed before a later refusal remains visible. Surface S0 has no admitted source connector for this operation in this edition. [Core spelling and exit rules](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Authored forwarded client](../../core/bench/typed-slice-loans/lexical/forward_pair.vive). A Core callback may split one of its own live children again. Its cut is relative to that child, and both descendant loans stay inside the callback. The scalar-0 Surface profile continues to use its existing scalar grammar. [Core nested split](../../core/spec/examples/storage-nested-split.vive)

Core storage also accepts `ranges.call` for two runtime half-open ranges. A frontend targeting this instruction preserves the original parent and request order, passes four endpoints relative to that parent, and restores it on either outcome. The Core callee sees just the two checked children. This is a Core storage interface. The current scalar Surface connector does not emit it. [Core admission and examples](../../core/spec/SPEC.md#validity-and-references)

A Core provider can synchronously pass one initialized element of a mutable child to a checked handler. It checks the index against that child before entering the handler. On success or ordinary refusal the child owns the element the handler leaves, and the caller regains its state. This supports scoped first, last, indexed and forward or reverse visits. Surface scalar-0 continues to use its existing call forms. Returning a mutable element reference or storing one across visits would need a separately admitted Surface rule. [Core resident edits](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Child bounds and refusal](../../core/spec/examples/storage-resident-edit.vive)

<a id="vc-006"></a>
### VC-006 - Liveness is not validity

A value may depend on another value remaining live, on a structural fact remaining true, or both. Advancing a cursor can invalidate a row view while the cursor remains open. Resizing storage, resetting an arena or renewing a generation can invalidate a witness. The checker must track the relevant invalidation, rather than treating all dependencies as one lifetime.

Generation-checked keys include the issuing identity and generation required by their contract. Finite key spaces need an exhaustion policy. No rule promises unlimited finite-key reuse together with permanent rejection of every stale key.

## Records, sums and generic code

<a id="vc-007"></a>
### VC-007 - Values compose their duties

`cell<T>` owns exactly one initialized value at a stable address. `cell.new dst item ?` allocates storage and moves the item into it. Allocation refusal leaves the item live and the destination vacant. `cell.borrow view src ?` lends a shared reference rooted in the cell or its incoming shared reference. `cell.take src dst` consumes the cell, moves out its value and frees the storage. A live loan prevents taking or dropping the cell. A cell cannot be copied or forgotten. Disposal and worker transfer require the corresponding permission on `T`.

`slots.exchange_field table index field item ?` exchanges a live item with one field of an occupied product in exclusive indexed storage. The field and item types must agree, the product must be open to the caller and the item must be separate from the table. A missing resident leaves both operands unchanged. Success preserves occupancy, the other fields and the backing address.

**Typed storage.** `array<T,N>` holds a positive constant number of initialized elements inline. Pack and unpack transfer the elements in order. An array can lend one element or a bounded slice, exchange a resident with another live place, or fill every position by copying one value. Indexing an array, buffer or slice reads a copy. Assignment through exclusive access requires permission to forget the displaced resident. Copying, forgetting, disposing and transferring an array to a worker each require the corresponding permission on its elements.

`repr C` on a public product fixes C object layout in declaration order. Optional `align N` requests a power-of-two minimum alignment. Public C products contain fixed scalars, inline arrays and other C products. Generated C checks size, alignment and field offsets. A buffer or sparse store retains resident alignment through growth. A [Box](../../core/std/box.vive) wraps a cell and keeps its value at a stable address across descriptor moves. [Objects and alignment](../../core/tests/integration/objects/README.md)

**Allocation policy.** A product may name `allocator c pool_alloc pool_free` after its representation and alignment. The two distinct symbols must be valid C identifiers. Each instance selects this pair when it is the direct resident of a buffer, sparse store or compactor, including the cell in a box. Inline containment propagates alignment independently of allocation policy. Erased descriptors, compiled workers and a C state retained across calls carry the resident's allocation and release policy.

The provider supplies `void *pool_alloc(size_t bytes, size_t alignment)` and `void pool_free(void *data)`. Allocation returns fresh aligned memory or null. The requested size can include sparse membership bytes and need not be a multiple of the alignment. After relocation or disposal of initialized residents, release receives the original non-null pointer. Failed resize preserves occupancy, values and capacity. The provider must preserve the floating environment, return without unwinding and support concurrent use by workers. The declaring module's grant follows reachable storage across package boundaries. Reference uses its own logical allocator. [Allocation examples](../../core/tests/integration/allocators/README.md)

A generic type parameter in an object field, typed view or scoped callback argument must satisfy `cObject`. Substitution carries the requirement through fields and calls. An unused type parameter and the opaque callback context impose no object requirement. A closed instance cannot use a private product, owner or borrowed descriptor as an object resident.

**Object views.** `view<T>` and `mutview<T>` borrow a region with T's object layout. Opening checks a byte offset, an element count and, on a nonempty view, alignment of the resulting address. A mutable view suspends parent access. Reading checks the index and the validity of restricted integers and booleans, including in nested fields. Writing preserves padding. Native accesses copy object bytes through typed temporaries and use native byte order. Reference models aligned bases and little-endian storage. [Object views and native callers](../../core/tests/integration/object_views/README.md)

The by-value type graph must be acyclic. A record or named sum can contain scalars, records, named sums, Results and finalized resources. A copyable alternative uses its tag, active payload and zeros up to the largest alternative, recursively. `Result[A,E]` names two types. A directly nested `Result[Result[...],...]` spelling is outside this value grammar. Each opaque owner retains its defining module's authority, including in a generated aggregate in another module.

A value record with any owning field owns the entire product. Records and alternatives can nest and can mix copyable and owning fields. Every public result and owning product must expose only public types throughout its fields and alternatives, including in a standalone file. Destructuring transfers the active fields, and cleanup settles owning fields in reverse declaration order. Its public visibility does not imply native owner transport.

Write `pub record Row<T> { revision:word; payload:T; }` or `pub variant Change<T> { Set(item:Row<T>), Delete }`. Calls infer generic arguments from actual places when possible. An explicit application supplies the complete tuple. A field inherits its type's duties. `derive copy forget` requests the named permissions. `mobile` requests worker transfer.

A match such as `match result { Found(row) => { ... } Missing => { ... } }` must cover each variant case exactly once. Matching a value transfers its active fields. Matching a shared reference lends them. An anchored field inherits the variant's view. Only the declaring module constructs an anchored alternative. Public alternatives can be opened by a caller. An anchored record keeps its representation private. A field assignment like `block.samples[index] = value;` uses the same exclusive place as an array edit. [Typed module example](../../core/tests/integration/typed_modules/store.vive)

A named alternative received from Core carries the duties of its active payload. A private provider can expose matching while retaining constructor authority. Source stores this value in a typed Core place and uses Core's checked case transfer when it is matched. Copyable stored values may be read repeatedly. Matching an owning stored value consumes it. Ordinary public Source exports continue to expose their checked scalar contracts.

The Core declaration interface supplies inferred key, ordering, disposal, worker and static-call requirements on generic procedures. The scalar-0 connector continues to submit concrete calls to Core. Existing annotations and concrete calling conventions remain compatible. Surface generic requirement syntax is a separate language decision. [Core value duties](../../core/spec/SPEC.md#vc-007)

A checked Core provider can use a nominal policy to select a procedure at compile time. Its generic helpers call that procedure with ordinary argument inference. A provider can bind a generic implementation for a concrete nominal receiver and override individual type tuples. Core checks the selected implementation’s requirements and resource settlement, including across prebuilt packages. A provider may use the library’s checked Ordering internally and expose an ordinary scalar result through its existing provider interface. Surface has no syntax for declaring or binding these Core methods. [Core static procedure bindings](../../core/spec/SPEC.md#static-procedure-bindings)

A Core provider can sort a borrowed mutable child by its declared element order or select a rank within that child. An owning payload moves with its resident. The provider can return an ordinary scalar through its supported Surface interface. [Core slice ordering](../../core/std/slice_natural_order.vive)

A Core provider can also inspect a vector through a shared reference or deduplicate consecutive elements by a mutable predicate or projected key. Surface clients can observe a supported scalar result through an existing provider declaration. Core checks custody and the callback’s refusal exits inside that provider. [Core vector operations](../../core/bench/vector-dedup-by/README.md#direct-callbacks)

For shared adjacent deduplication, a Core provider lends both current residents to its comparison policy and explicitly settles discarded owners. Core also supplies UTF-16 conversion and checked UTF-8 edits. Zero-reserve map/set construction leaves the backing empty. Reservation or insertion can later allocate or refuse, so concrete providers must requalify observable capacity, allocation and refusal histories. Each exposed Surface operation still needs a separately qualified provider binding. These Core additions do not admit new scalar-0 text, borrowed-result or callback connectors or change its host ABI. [Core text operations](../../core/std/coverage/TEXT.md) · [Core collection operations](../../core/std/coverage/README.md)

The word facades expose the following in-place sequence operations through
their checked providers. They keep the edited owner on both ordinary
exits and publish `Done(0)` or `Refused(0)`.

| Public operation | Behavior on success |
| --- | --- |
| `std.vector.dedup(edit vec:Vector)` | Keep the first word of each adjacent equal run, in order, without allocating. Equal words in separate runs are not merged. |
| `std.vector.resize(edit vec:Vector,target:Count,value:Value)` | Grow by appending copies of `value`, or truncate to `target` while preserving the prefix. |
| `std.deque.resize(edit deq:Deque,target:Count,value:Value)` | Grow by appending copies in logical ring order, or truncate the logical suffix. |

Resize does nothing if `target` equals the live length. On growth the
provider reserves the complete additional length before appending. A
refused reservation leaves the original contents intact. Neither resize
binds a user callback or transfers an owning seed; the fill value remains
a reusable scalar. The growth and truncation paths retain their respective
capacity policies.

The [Core word-resize replay](../../core/bench/sequence-resize/README.md#component-cost)
exercises these word providers, including wrapped growth and allocation
refusal. It is not an end-to-end replay of the Surface aliases.

Core declaration queries expose the client methods required by a fixed nominal receiver. When an exact override can change those duties, the public query identifies a callable application for concrete Core admission. Private forwarding helpers can change without changing the client’s obligation. Surface’s provider profile determines which declarations it admits. [Checked declaration interface](../../core/design/checked-declarations.md)

A Core `dispose` duty can include an `ifFault` application. Surface’s declaration readers preserve its procedure and type arguments. Core admission decides whether the selected callback can fault while a resident is live. An ordinary specialization with no reachable faulting choice contributes no fault-only disposal requirement through forwarding. The existing Surface execution profiles define which source uses are supported. [Expected public declarations](../../core/bench/static-methods/conditional-duties.json)

A Core provider can use ordinary cached-key slice helpers with either disposable keys or explicit key settlement. It completes key disposal or settlement before moving residents and retains the original child order on projection, scratch-allocation or settlement refusal. These helpers add no Surface syntax or collection lowering. [Core cached-key calls](../../core/spec/SPEC.md#static-procedure-bindings)

A frontend emitting an ordinary Core storage call may omit the full type list when the declared actual slots determine every parameter consistently. A vacant output may determine a parameter. A parameter absent from all formals needs an explicit Core type argument. Surface source inference follows the rules below. [Core call rules](../../core/spec/SPEC.md#vc-007)

A Core provider can copy overlapping elements within one exclusive `word`, `f32` or `f64` buffer. It reads the original range, preserves floating-point bit patterns and checks both extents before a write. A Surface provider can keep using the existing operation interface. This edition adds no Surface collection expression for the copy. [Core scalar buffer copy](../../core/spec/SPEC.md#scalar-buffer-copy)

Core typed storage admits same-precision binary32 and binary64 square root. Surface scalar-0 has no floating square-root expression or automatic lowering for it. [Core arithmetic](../../core/spec/SPEC.md#vc-007)

**Generic contracts.** A product owns its live fields together. A sum owns only the selected arm. The wrapper inherits the dependencies, mobility and cleanup duties of those fields. Partial initialization also accounts for any staged temporary. Only the defining module may construct a private representation. Supply each field once in its declared position. An alias preserves the identity and permissions of its target. Typed procedures can pass an explicit tuple with `<...>`. The separate value-function scheme uses `[...]`. An unresolved or inconsistent application cannot select an implementation.

**Library calls.** Apply the checked per-exit contracts of the selected operations to storage growth, movement, compaction and disposal. A successful resize preserves existing residents. A refused resize leaves the old storage available. A live resident loan prevents relocation. For behavior of individual operations and physical storage, see [VC-007 in Core](../../core/spec/SPEC.md#vc-007).

An iterator that lends residents keeps its collection borrowed. A yielded reference retains its declared backing independently of the cursor. A consuming iterator transfers ownership of each extracted entry and remains responsible for the rest. [Borrowed iteration](../../core/std/borrowed-iteration.md) · [Owning collections](../../core/std/owned-collections.md) · [Generic maps](../../core/std/map.md) · [Linked lists](../../core/std/linked-list.md) · [B-trees](../../core/std/btree.md)

`interface` declares callable contracts; `impl` supplies one coherent implementation for an interface/type pair. There is no implicit global instance search, user-defined operator overloading, higher-kinded inference or polymorphic recursion in S0. A backend may share compatible bodies or specialize within a budget; it must preserve all ownership and semantic contracts.

Interface calls use a qualified interface member and infer the coherent implementation from the closed argument/type context. Implementations preserve parameter modes, effects and outcomes. S0 has named functions and structured spawned bodies. The closure forms in VC-012 are supported. User macros, generators and reflective evaluation are outside this candidate grammar. They require explicit extensions rather than undocumented syntax.

#### Word hash-set facade

The [std.hashset](../std/hashset.vive) Source module uses the explicitly
supplied [checked word-set provider](../../core/std/owned_hash_set.vive).
`Count`, `Key` and `Value` are distinct full-word domains; `Found` and
`Inserted` each contain 0 and 1. `Done`, `Empty` and `Refused` are distinct
zero singleton domains. `Set` is an opaque owner with `release` as its
finalizer.

| Public operation | Ordinary result |
| --- | --- |
| `init(reserve:Count)` | `Result[Set,Refused]`; create a set only on success. |
| `len(view set:Set)` | `Result[Count,Refused]`; report the number of resident keys. |
| `capacity(view set:Set)` | `Result[Count,Refused]`; report usable dense slots, not map load capacity. |
| `contains(edit set:Set,query:Key)` | `Result[Found,Refused]`; return 1 for a present key and 0 for an absent key. |
| `insert(edit set:Set,item:Key)` | `Result[Inserted,Refused]`; return 1 for a new key or 0 for a duplicate, without replacing the resident. |
| `remove(edit set:Set,query:Key)` | `Result[Empty,Refused]`; discard a matching resident and return `Ok(Empty(0))`, or refuse an absent key. |
| `take_item(edit set:Set,query:Key)` | `Result[Value,Refused]`; remove and return the stored word, or refuse an absent key. |
| `clear(edit set:Set)` | `Result[Done,Refused]`; remove all residents and retain storage for reuse. |
| `reserve(edit set:Set,additional:Count)` | `Result[Done,Refused]`; reserve room for live length plus the additional count, or leave the set intact on refusal. |
| `release(take set:Set)` | `Result[Done,Done]`; consume the set and release its backing. |

All edit calls retain the set on both ordinary exits. A refused insert
does not publish the private Core item slot; the Source error payload is
`Refused(0)` and the caller's key value is a reusable scalar. Clearing or
removing residents does not shrink the dense storage. The word facade
does not export the generic Core cursor, filter or set algebra.

The [independent histories](../tests/stdlib/hashset/QUALIFIED.md) cover
membership, removal, clearing, reuse and growth. The
[Linux replay](../tests/stdlib/HASH-NATIVE.md#results) separately observes
both backing allocations and denials during initialization, reservation
and insertion growth. It does not observe every representable capacity.

## Tasks, observations and results

<a id="vc-008"></a>
### VC-008 - Scopes own child work

**Joined work.** Fallible `parallel` has five continuations in order of both workers succeeding, left only, right only, neither and failure to start. Unstarted work retains both incoming frames. A total `fork` has no ordinary unstarted outcome. The Reference interpreter runs both workers even when the launch policy would refuse a fallible request. Each started worker can publish distinct owners on success and refusal. Grouping continuations requires valid custody on every incoming path. Workers may recurse. Writes before launch happen before a worker runs, and worker writes happen before the parent resumes after join.

A generic launch requires that its selected worker cannot fault or reach a foreign provider without a concurrent-call contract. A declaration query can expose `workerSafe` and the procedure's type arguments, or an opaque `selectedCall` for a private selection. Each concrete instance discharges the duty. An unrelated method implementation cannot disqualify a safe selection. Shared reference and slice elements require `sharedElement`. Core scalars include booleans, octets, words, fixed or refined integers, `f32` and `f64`. Captured places undergo the same checks as explicit worker arguments. A closure environment can move to a worker when each capture is mobile.

Sharing and transfer have separate requirements. Core follows the reachable fields and elements of ordinary records, variants, arrays, cells, buffers and sparse slots. Each must support the requested permission. A private type or resource can opt in with `derive share` for immutable access or `mobile` for transfer. The checker still examines its fields. Opaque host storage, custom allocators, untyped owners and anchored positions do not qualify for shared reads. A parameter that contributes no resident field imposes no duty.

Two distinct local references may borrow the same shareable record. Neither worker may edit or take the borrowed place. Both loans last through the join and can end on the unstarted edge. [Executable example](../../core/std/tests/sync/results.vive)

In a logical body, write `isolated f(inputs, outputs)?` or `if try isolated f(inputs, outputs)` to require isolation at a call.

An isolated call requires a worker-safe callee with no protocol interaction, choice, external call, native assembly, ambient operation or opaque host storage. Core follows the selected implementations transitively, including recursion. Unsupported native storage includes custom allocators. An open call can publish an `isolated` requirement for a procedure and type tuple. The client that supplies the implementation must discharge it. Packages carry the result for opaque workers. A thread-safe provider can block, so its concurrent-call permission alone cannot discharge isolation.

Byte windows separate access to payload bytes. Repeated uses of one descriptor still share its auxiliary stack of saved words. Every receiving formal and its selected callees must leave that stack untouched. This includes saving, restoring, moving and bulk cleanup. A generic call can leave a `sharedBank` requirement for each shared argument. Core checks the selected implementation at instantiation. A separately compiled worker publishes the argument positions whose stacks may change. A worker can still use its own private stack while sharing a caller's byte descriptor.

`task_group` runs a buffer of mobile jobs implementing `IndependentTask`. Jobs consume their inputs and return typed success or error payloads. The run callback must be isolated. A worker reserves the job’s original index under the queue lock and fills that slot outside the lock. A failed job requests cancellation. Cancellation prevents further claims once observed. A claim racing with the request can still run. At return all started jobs have joined. Construction refusal preserves the whole input. Successful construction returns the unstarted prefix in the original buffer and sparse results for the claimed suffix. Thread creation failure can reduce the number of workers.

A logical frame can reserve one vacant result in a fixed `destinations<T>` arena. `slots.claim(ticket,out,i)?` returns `ticket:destination<T>@out` where `out:ref<destinations<T>>`. Pass that exact view with the ticket. `slots.fill(out,ticket,item)` moves the result, and `slots.cancel(out,ticket)` returns the slot empty. Both consume the ticket. The owner converts the arena into readable sparse storage with `slots.finish(results,pool)` after every loan ends. See [Core VC-005](../../core/spec/SPEC.md#vc-005) and the [worked example](../../core/std/sync.md#reserve-a-result-slot).

The callback of `shared_with` must also be isolated. Both ordinary exits release the lock and preserve edits. To synchronize with a host while holding a lock, use an explicit guard. A separate opt-in checks lock order.

A restricted call sets an upper bound on interactions. Framed Surface uses `permit[write@store.file,sync@store.file] log.execute(store,view,req,response,n)`. Core uses `call.permit[write@0.file,sync@0.file]` before the callee and actuals. Each entry names an effect, an input and optionally a field path. A path covers its descendants. The checker follows selected methods, callbacks and both exits. Unknown resources or effects do not meet a bound. The callee must also be worker-safe. See the [store guard](../../examples/durable-kv/service/server.vive).

A framed `fn run [deadlock_free](...)` or Core `proc run deadlock_free in ...` promises that the checked lock, join and channel interactions cannot deadlock. Implementations inherit the promise from a method. The checker considers refusal, a failed launch and cancellation. It declines unresolved waits, potentially circular lock orders and blocked channel cycles. Ordinary calls do not pay to explore schedules. [Provider contracts and proof assumptions](../../core/std/sync.md#resource-scoped-calls) apply. The result says nothing about termination, starvation, unchecked peers or arbitrary OS waits.

The [task library](../../core/std/sync.md) consumes two jobs on launch and returns their independently typed `TaskResult<Value,Error>` outcomes after join. A worker returning an error requests cooperative cancellation. Its sibling can already have completed. Launch refusal retains both jobs.

In logical bodies write `parallel f(args) | g(args) -> both, leftOnly, rightOnly, neither, unstarted`. A binary continuation, `if try`, `?`, `else` or `either` can group valid exits. Arguments follow physical frame order. Scalar reads and by-value inputs are independently captured. A lexical function can be a worker. The scalar value-function scope in S-TASK-001 retains its own syntax and admission rules.

<a id="s-task-001"></a>
**S-TASK-001 - Scoped, copyable results.** A value function returning Result with copyable success and a singleton-zero launch error can put a scope in a block, a branch or a loop. The scope need not end the function. It starts with one or more bindings of the form `child := (spawn jobs { return worker(args); })?;` naming the enclosing group. A direct call binding immediately after the launches, independent of any await, selects the foreground worker. Without it the caller has no foreground work. The same capture and effect rules apply to every worker and its callees. All worker captures are snapshots or checked loans taken before the first launch. The public spawn capability and the exact nominal result of each worker are checked independently. Dispatch selects the worker specialization established for that call.

Each successful launch gives the scope an observation with that child's result type. `await child` consumes the observation and yields the result wherever an ordinary value of that type is expected. The rest of the scope can combine observations in any order, branch, use earlier results and update outer values. On every ordinary path each observation must be consumed exactly once. Continuing branches must leave the same observations. An outer observation cannot be consumed in a repeating loop or on just the optional side of a short circuit. A return, propagation, transfer out of the scope, new task scope or fallthrough out of the scope requires all observations to be consumed. A nested binding shadows the original number or observation by lexical identity. An observation cannot be copied, assigned, captured, passed to a helper or returned. Scope-local names expire at the closing brace. A new scope can reuse the same names.

Launches run in source order. The parent starts the foreground only after the last launch succeeds. All started workers join before ordinary continuation statements execute. A failed launch skips work that has not started. If a started worker traps, the parent traps after joining. Otherwise launch refusal returns the represented error zero with canonical inactive padding, including for a wider parent result. A worker's own Result error is an ordinary value. A trap in the continuation can discard unobserved copyable results because every worker has already joined. This behavior provides structured parallelism with a join barrier, without an ABI for escaping handles, readiness polling or independently resuming a continuation.

Capture names and literals are checked against the selected worker's closed, effect-free body. Payloads can be scalars, records and outcomes with scalar leaves. Each capture is an independent snapshot, including the active tag and defined padding. An application error is a value, even if its representation equals the launch error. Postfix `?` forwards an error only with the exact enclosing error type. Source-level trapping guards inside a worker use the joined trap path. A trap before dispatch starts no worker. Each public caller that can launch needs spawn authority even if an early return skips the launch.

A shared view must come from one original readonly Bytes or Words formal. A worker can reuse an incoming Bytes value. Words lowering creates a separate checked span per worker. Reading a word checks its selected element's domain at the point of use. The host retains the backing until join. This profile excludes provider calls, escaping observations, arbitrary borrowed roots, owning results and nested launches inside a worker. Use typed procedures for jobs or results with mandatory resources.

<a id="s-task-002"></a>
**S-TASK-002 - Disjoint mutable byte-window tasks.** In a mutable scope, the workers in launch order followed by the optional foreground partition one incoming edit Bytes root into adjacent windows, in increasing or decreasing address order. The first window by address starts at zero, every adjacent end and start name the same checked binding, and the last ends at the unchanged canonical extent. Window guards run before any launch. Empty windows are allowed. On later launch refusal, writes by workers already started remain visible. Full parent access resumes after the physical join. [Three typed results](../tests/concurrency/scopes/source.vive) · [Mutable windows](../tests/concurrency/scopes/partition.vive) · [Launch and join tests](../tests/component/test_scoped_tasks.py)

Each mutable worker has one `edit Bytes` input and may write only through that window. A canonical binding such as `end := Index(data.len)` must refer to the original parent. A changed or shadowed extent earns no partition. An ordinary edit parameter passed to a readonly formal does not acquire sharing authority. Read and write footprints are checked through all loaded callees before issuing Core splits.

**Earlier pair fixtures.** The [two-window study](../tests/concurrency/disjoint-byte-workers/QUALIFIED.md) and [module study](../tests/concurrency/disjoint-byte-modules/QUALIFIED.md) retain their original inputs and separate observations.

The unchanged [eight-case packet](../tests/concurrency/scalar-pair/README.md) and
separate [ordered holdout](../tests/concurrency/scalar-pair/ORDERED.md) have passed
fixed-commit Core/Reference/native execution at9467424a4, including real Linux
EAGAIN and pthread boundary counters in both call modes. GCC and Clang each
repeat18Reference/40native observations of the same corpus; see the
[qualification](../tests/concurrency/scalar-pair/QUALIFIED.json). This is finite evidence, not general task handles, resource concurrency,
a speedup/token gate or a native theorem.
[Joined-tail propagation](../tests/concurrency/joined-propagation/QUALIFIED.json)
records sixteen Reference and thirty-six native observations with public result
words and actual pthread phase events kept separate. The [mixed-width study](../tests/concurrency/result-workers/STATUS.md#mixed-width-workers)
qualifies scalar/Result orientations independently of the original both-Result cohort.

The separate [Result-worker qualification](../tests/concurrency/result-workers/QUALIFIED.json)
passes its eight original application-error/trap histories through both call modes
and native interfaces. Its native refusal remains separate from Reference; the
prior full2773 regression predates this extension.

**Candidate extension for stored observations.** The following collection and tuple rules are a design proposal.

`scope group { ... }` owns every child created by `spawn group { ... }`. The body determines capture requirements from known uses and callable contracts. Capture inference cannot invent shared mutation or transfer a non-mobile value. Spawn returns `Result[Observation[T], SpawnError]`: success registers the job with its scope and transfers the declared captures; refusal registers no job and retains the captures with the caller. A failed spawn cannot lose custody. A successful observation refers to the job; the scope retains responsibility for the actual work.

Observations may be stored in ordinary collections whose dependencies keep their scope live. A helper's stack does not own the job merely because the helper created an observation. Dropping an observation does not cancel its scope's duty. `await observation` observes completion under the result policy.

A linear result needs an explicit join/recovery or an admitted scope-owned terminal policy, including completed-but-unobserved results. Error, early return and cancellation cannot silently lose it. A discardable result has an explicit discard contract. Runtime task limits, spawn refusal and scheduling behavior are capabilities, not implied by lexical syntax.

This complete candidate module uses the declared `std.tasks` scope/spawn capability. It is grammar-checked, not an executable Surface concurrency result:

```vive
module spec.tasks;
import std.tasks;
domain Flag = 0..1;

pub pair() -> Result[(Flag, Flag), tasks.SpawnError] !{spawn, alloc} {
    scope jobs {
        left := (spawn jobs { return 1; })?;
        right := (spawn jobs { return 0; })?;
        return Ok((await left, await right));
    }
}
```

If the second spawn is refused, the first child remains scope-owned and its admitted join/result policy applies before the function returns `Err`. General spawn does not silently run a potentially blocking child inline; traversal's independently justified serial fallback is a separate contract.

**Core target available in this edition.** Typed storage can dispatch two named procedures. Custody transfers and joined view descriptors occupy distinct actual slots. Repeated Source scalar values and literals require distinct physical capture slots for every occurrence. Readonly certification does not waive Core parallel capture disjointness. Until the join, workers may borrow compatible live view parameters of the enclosing procedure: word spans, byte views, and shared references or slices of shareable elements. A helper can read a slice and an element reference from the same vector. Its caller retains the backing. A generic Core helper infers the element requirement through its calls. The element must permit shared reads throughout its reachable representation. Overlapping readers are allowed, and a writable byte range must be disjoint from the other arm’s access. The caller selects a continuation from both ordinary worker outcomes or recovers its unchanged state on launch refusal. Use a logical procedure for this worker form. The value-function scope has the separate capture and completion rules above. [Core worker rule](../../core/spec/SPEC.md#vc-008) · [Core library and real resource transfers](../../core/bench/concurrency/mobile-buffer/README.md)

## Cancellation and quiescence

<a id="vc-009"></a>
### VC-009 - Cancellation is a protocol

**Cooperative cancellation and sharing.** Clones of a mandatory `Cancellation` token share a monotonic request. A check can take the ordinary failure path and its cleanup. A request alone neither interrupts blocked I/O nor proves completion.

`SharedRoot<T>` owns recovery of a mobile value. A `Shared<T>` handle exchanges for a nonmobile mandatory guard and the exclusive payload until unlock. Close refuses with the root intact while a handle or guard remains live. Unlock synchronizes with the next lock on the same cell. `shared_with` restores the handle on both ordinary callback exits, preserving earlier edits. `AtomicWord` loads, stores, exchange, strong compare-and-exchange and fetch operations use sequential consistency, as do cancellation requests and checks. Word arithmetic wraps modulo 2⁶⁴. The [C11 and pthread provider](../../core/std/sync.md) is trusted and has no Reference implementation.

Cancellation request, cancellation acknowledgement, target completion and target quiescence are distinct events when the driver model distinguishes them. A timeout does not permit freeing backing that a kernel, device, callback or peer still accesses. Correlation tags remain reserved until the event identity can safely be retired.

A cleanup shield, deadline, abort fallback or recovery transfer requires an admitted policy. A library without a valid termination path cannot manufacture one. Cooperative cancellation does not promise that blocking foreign work stops. Long-lived service owners must expose a shutdown/recovery contract; prefix safety does not prove eventual shutdown.

![An obligation moves through success, refusal or pending recovery without disappearing](../../assets/spec/obligations.svg)

## Communication and synchronization

<a id="vc-010"></a>
### VC-010 - Protocol safety and progress are distinct

Channels have payload, capacity, endpoint custody and protocol contracts. Sending a non-copy value transfers its custody only on the operation's declared outcome. Publication requires the release/acquire relationship and stable payload conditions of its library. A payload fitting in a word does not imply permission to share it.

Surface MUST preserve Core's admitted endpoint/network progress guarantees when selecting that profile. Core's finite straight-line reliable capacity-one SPSC network checker is a bounded result; it does not establish general actor, recursive network or distributed deadlock freedom. Broader progress analysis must declare its assumptions and checking budget.

Typed concurrency checking, parallel compiler checking and runtime scheduling are separate capabilities. None may be advertised as evidence for the others.

The separately versioned Core `JoinPlan` study at `08ad40e` checks heap-only workers and four continuations. Its post-return recombination premise assumes represented child exits in one common valid world; it does not implement a Surface fork connector or establish fault, progress or emitted-C guarantees. Ordinary Core fork still observes the conjunction of the two child results.

## Libraries and resource protocols

<a id="vc-011"></a>
### VC-011 - Libraries declare the protocol once

A framed library can own an unfinished object as a private `resource Draft`.
The publisher has a signature such as
`take draft:Draft -> result:Handle ! draft`. It returns the handle on
success. A refusal gives the caller the draft, including any partially
initialized fields. Bind the publisher to `publish_pending<Draft,Handle>`
and a procedure that consumes the draft on either exit to
`discard_pending<Draft>`. Call `publish_or_discard` to dispose of the draft
on refusal, or call the publisher directly to recover it.
[Construction guide](../../core/std/resource.md#constructing-an-object-before-publishing-it) ·
[Core ownership contract](../../core/spec/SPEC.md#vc-011)

An admitted resource API supplies identity/backing, legal states, input access/dependencies, validity, mobility, all outcomes, terminal/recovery actions and host assumptions. New primitive protocols require the Core model and preservation/interference/partition laws appropriate to their admission path. Ordinary procedure libraries reuse those primitives.

Applications use ordinary functions, records, sums, scopes and containers. They should not restate a protocol graph at every call, nor require a separate keyword for each resource family. All profiles use the same obligation model.

A protocol's phase and instance identity must remain real checked facts even when its physical fields are unchanged. Ordinary Core named-frame states describe physical occupancy. Core rejects duplicate explicit state layouts within one frame, including reordered fields, but one explicit full/empty alias and raw cleanup remain legal. A Surface connector must not erase `Pending` and `Ready` into structural layouts and then claim lifecycle checking. It needs an admitted phase/instance-aware Core library or must reject that lowering as unsupported. The [Core obligation study](../../core/design/protocol-obligations/README.md) and separate Lean models document this integration gap.

Core checks and preserves complete nominal type arguments, including phantom phase arguments nested in other types. Its pending-read library uses that identity for two `ReadJob` phases with equal layouts. The checked type-equality and call-admission theorems do not add a Surface resource connector, phase-dependent destructor or general lifecycle guarantee. Structural System frame states remain a separate mechanism.

`resource Handle[State];` declares a nominal opaque non-copy family. Construction, transition and finalization are available only through its admitted library interface; client code cannot manufacture a handle from scalar bits. The package's protocol descriptor identifies the family, states, operations, per-outcome custody, terminal/recovery policy, backing/dependencies, mobility, host assumptions and the selected Core adapter/law obligations. An implementation MUST validate these against the actual admitted operations and evidence. An unchecked JSON claim or foreign annotation is not a proof. S0 defines these required descriptor fields; its serialized package-manifest schema remains an explicitly unimplemented tooling interface.

The following is a complete candidate module against a declared `std.files` interface; that adapter is not implemented by this specification:

```vive
module spec.files;
import std.files;

pub copy_file(view input: files.Path, view output: files.Path)
    -> Result[Unit, files.FileError] !{io, alloc} {
    using source := files.open(input)?;
    using sink := files.create(output)?;
    files.copy(source, sink)?;
    return Ok(());
}
```

`files.FileError` must admit the file library's primary/cleanup error policy. The API declares read/edit modes for copy and a terminal policy for each handle. No physical file descriptor is silently copied. SSH remains an equally required [complete worked contract](../../docs/vive/07-resources-and-ssh.md#ssh-lifecycle-contract); its earlier notation is a separate research snapshot.

## Modules, effects and interfaces

<a id="vc-012"></a>
### VC-012 - Public contracts are closed

A package can set `contract = "api.json"` under `[package]` to pin selected public promises. A replacement MUST preserve the declared frame, exact loan origins and exit duties. It may require less of its callers or provide more guarantees. [Package contracts](../../core/design/packages.md#pin-a-public-promise) cover generic requirements, permitted effects and the authority needed from providers. The editor enforces the same commitments on proposed edits.

Self-contained numeric package bodies are checked with a rigid numeric binder at definition and reload. `numeric` records the signedness and endpoint constraints that specialization requires. A new body may weaken those requirements. Closed instances still check the nominal type, carrier, interval and Core graph. [Numeric domain requirements](../../surface/design/package-numeric-schemes.md)

A worker may publish that an index fits a particular view and width on success or refusal. Its caller can reuse the fact only on the matching edge while the index and extent remain valid. The [optimizer](../../core/design/loop-optimizer.md#when-a-check-can-disappear) checks proposed removals against the transformed access. A missing optional summary or invalid proof leaves the ordinary check available. Such summaries give no typing authority.

An expression reads scalar operands in source order. A later edit or move cannot change an earlier operand, including a call argument or a store index. A call can omit ordinary refusal only if every possible implementation permits it. A replaceable default alone cannot justify the omission.

Use `./dev coverage FILE PROCEDURE` or `./dev coverage PROJECT MODULE.MEMBER` for per-entry [proofs and assumptions](../../core/design/checked-declarations.md#check-proof-coverage). For a resolved graph and the selected input-preservation plan, the [Core typing decision](../../core/design/explicit-typing.md) succeeds exactly when the rules admit a derivation. The [Surface decision](../../surface/design/inference-proof.md) covers resolved value annotations. Separate certificates relate expanded source, selected bodies and Reference execution. Lexical expansion, external replies and native rendering have separate trust boundaries. The editor can report an unfinished expression's type and exit duties with [typed holes](../../editors/vive/README.md#typed-holes). Executable builds require the completed program.

Header inference unfolds local and imported aliases with the same substitution rules as final type checking. A generic result can therefore name a public alias such as `Index<T>` for a map of records. Inference preserves the underlying nominal identities and origins. The caller of a lookup can release a temporary text query while the returned field still borrows the collection.

Local type declarations and explicit specializations in physical procedures use the same defining identities as logical procedures, including across imports. In a value-compatible frame with input `x` and fresh word output `y`, the exits `ok(x,y) err(x)` retain `x` just as `ok(=,y) err(=)` does.

**Interfaces.** An interface declares methods and associated types. The first input is `Self` or `ref<Self>`. An implementation supplies each member exactly once. The receiver's defining module owns its implementation. For a primitive receiver the interface's module owns it. A receiver fixes one tuple of associated types in declaration order. Target and method agree on substituted types, by-value copying, both exit masks and loan origins. The target cannot upgrade read access to edit. Specialization discharges the selected static requirements. A concrete receiver determines associated output types even when no input carries them.

A generic implementation such as `impl<T> Read for Cell<T>` applies its receiver constructor to all implementation parameters in order. Associated types may depend on those parameters. Targets correspond by parameter position. Generic and concrete implementations cannot overlap. Sibling methods must agree on the receiver and associated-type domain after alias resolution. An interface query reports ordered members and method families.

A dynamic declaration that lists implementations is a nominal variant with a closed set of alternatives. Each satisfies the same associated-type tuple. Dispatch is an exhaustive checked match. A shared receiver lends the selected payload. A consuming receiver restores its case on the exits that retain it. Module aliases and compiled packages preserve defining identities, static bindings and required generic bodies. [Interface and dispatch examples](../../core/std/accumulate.md)

An open declaration such as `pub dynamic Decoder = Decode<word>;` fixes the associated types and omits the alternatives. Each method has a shared `ref<Self>` receiver. A `ref<Decoder>` borrows a descriptor that pairs an opaque state pointer with a pointer to a table of typed function pointers. The declaration order fixes the table slots, exposed as `openMethods` by the declaration query. Vive cannot own or construct this descriptor. Other inputs follow the scoped C ABI. Methods cannot consume or replace value inputs or return loans. A mutable byte input grants edits to the borrowed bytes.

`nativeC export-vtable FILE VIEW RECEIVER SYMBOL OUT_DIR` specializes the implementation and emits a C header and constant table. It requires C-representable state and fresh results only on success. Refusal or fault returns false without publishing results. Reachable indirect dispatch requires the declaring module's foreign grant. The host supplies matching state and table, keeps the library and memory live and honors the synchronous, non-escaping, non-unwinding contract. Reference cannot call a host table. [Plugin and host](../../core/tests/integration/open_interface/README.md)

**Lexical functions.** A local function binds free places at its lexical declaration. Read and edit captures refer to their original places, even under shadowing. Consuming use transfers a capture at declaration and consumes it on invocation. A moving function transfers every capture at declaration. The compiler lifts the body to a private worker with ordinary call and loan checks.

A closure annotated with a single-method interface constructs a private nominal environment. Associated types and captured fields can use the enclosing type parameters. A concrete specialization supplies their actual types. A read capture duplicates its value. Edit and take captures move into the environment. A moving closure also transfers read captures. Editing a capture requires a writable receiver. Consuming one requires a taking receiver. The environment and its uses undergo ordinary ownership and mobility checks. [Lexical and stored closures](../../core/tests/integration/callable/closure.vive)

For example, `pub interface Accumulate { type Item; fn push(edit self:Self, item:Item); }` declares a method. `impl Accumulate for Total { type Item = word; push = add; }` binds its target. Call `Accumulate.push(edit total,n)?;`. A dynamic declaration can select several implementations with `dynamic Op = Accumulate<word> { Sum:Total, Max:Largest }`. In an indented module, indent the members under the declaration.

`let f = fn(x:word) -> result:word { return x +% count; };` captures an original place. `let f:Transform<word> = fn { ... };` stores an implementation and inherits the method signature without the receiver. An explicit procedure signature is also allowed. Use `move fn` to transfer all captures.

Core's checked nominal metadata identifies actual borrowed host declarations
with optional `hostView: true`. Surface query and selection tools MUST preserve
that fact and the complete reachable schema without inferring it from record
shape, packing visibility or procedure uses. Missing metadata from an older
tool grants no host admission. This query extension changes no Surface syntax,
owner/resource admission or host ABI; a later host connector needs its own
checked contract and qualification. [Core classification rule](../../core/spec/SPEC.md#vc-012)

A module has one declared path. Imports precede declarations; aliases are explicit. Name resolution is lexical and deterministic. Private declarations are visible within their module; `pub` exports a closed contract. Duplicate public names within one module are errors; qualifiers keep imported names separate. Mutual recursion requires signatures sufficient to close the inference region.

`import std.files;` binds the qualifier `files`; `import std.files as f;` explicitly changes it to `f`. Imported members are qualified, while prelude and local-module names are unqualified. An import does not open every public member into the local scope. Duplicate qualifiers and ambiguous names are errors.

<a id="s-module-001"></a>
<a id="s-module-002"></a>
<a id="s-module-003"></a>
<a id="s-module-004"></a>
<a id="s-module-005"></a>
**S-MODULE-001 through S-MODULE-005 - Qualified modules and forwarding.** In the standalone value driver the resolved parent directory of the entry is the project root. `import units;` loads `units.vive`. `import math.units as u;` loads `math/units.vive` beneath that root and binds `u`. Nested named imports use the same root. Each imported file must declare the requested module. The entry filename can differ from its module path. Source imports do not fetch code or grant native authority.

Imports precede declarations. Qualifiers are unique within the importing module. A qualified name selects a public member. A private declaration remains local even if another module exports the same spelling. Public value signatures are closed. A forwarding declaration such as `pub limited = u.check(limit:10);` binds the named scalar formals to typed literals and inherits the remaining inputs, result and effects from the target. A repeated, unknown or out-of-range literal binding refuses admission. All loaded declarations are checked.

A nominal identity consists of the declaring module and member. Aliases, diamonds and relocation preserve identity. Equal numeric bounds do not unify different domains. Each canonical file is read once. The loader checks every incoming module name, tracks open and completed paths and retains the source spellings for edit freshness. A lexical cycle, conflicting identity, missing file, mismatched declaration or symlink escape refuses. A qualifier named `core` is an ordinary module binding when it selects an imported declaration.

`pub resource Name using finish;` exposes the nominal type while keeping provider mapping and finalizer authority with its defining module. The importing source can use its public contracts. Nominal identity survives identical physical owner layouts. A provider cannot bind a resource from another module. A private resource can appear behind a public copying wrapper. [Module tests](../tests/component/test_modules.py)

[Earlier module rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-module-001)

<a id="provider-bound-editor"></a>
The experimental `./surface/vive edit inspect|apply` command accepts an explicit `--core-library FILE`, an optional `--lake PATH` and `--core-query interpreted|compiled`. With a provider, the freshness token binds the complete Surface source graph and Core’s ordered canonical provider paths and exact loaded texts, including private bodies and unused imports. Ordinary source-only edits retain their existing revision. `apply` replaces one root brace-delimited body after a complete Surface check and final source rechecks. It reports `core_admission: not-run`. Provider operations, native execution and foreign grants are outside this command. The cooperative lock and fsync cover the single-file replacement. External writers can still race after the final checks. Compiler identity, foreign implementations, tests and intent are outside the revision. Full checked queries use the interpreter by default. Compiled queries require explicit selection. Source and edit refusals exit 2. Refresh, I/O and envelope failures exit 3 without using stale results. A response-write failure can follow a successful replacement. Inspect the current source before retrying.

Provider-bound `inspect --context` additionally returns selected checked-signature
context from the same checked model, with the existing final source/provider
checks and unchanged edit revision. It includes required nominal types, direct
callee contracts and caller names; it supplies no flow-sensitive custody map,
effect summary or `custody_basis`. Semantic failure suppresses context and returns
`context_status: unavailable-surface-check-failed` with the inspection diagnostic.
The flag requires `inspect` with `--core-library`; other routes reject it as
`E_ARGUMENT` before querying or writing. Default inspection and `apply` remain
unchanged.

**Migration and limits.** Import-free files keep their existing unqualified API
names and single-file behavior. Adding the first import selects the stricter
module profile: expose domains used in public contracts with `pub`, and expect
module-qualified nominal IDs in API metadata. S-MODULE-002 adds named outcomes.
S-MODULE-003 adds private resources and bodyless Core bindings with an explicit
checked provider. S-MODULE-004 adds literal-bound forwarding of public value
contracts, including those private resource implementations. Records, generic
imports, general re-exports and cyclic imports remain
unsupported. Import-free owner/library sources retain their existing profile.
The [independent module corpus](../tests/modules/README.md) records actual Core,
reference and native observations; it establishes neither general native
correctness nor token savings.

<a id="s-module-012"></a>
<a id="s-module-013"></a>
<a id="s-module-014"></a>
<a id="s-module-015"></a>
<a id="s-module-016"></a>
<a id="s-module-017"></a>
<a id="s-module-018"></a>
<a id="s-module-019"></a>
<a id="s-module-020"></a>
<a id="s-module-021"></a>
<a id="s-module-022"></a>
**S-MODULE-012 through S-MODULE-022 - Owning results across modules.** A function can return a finalized opaque resource, an owning product, a Result or a named alternative. The result can come from an exact formal, a constructor, a stored nominal or another resolved call. Owned arguments require `take`. Nested owner-producing arguments remain caller-owned temporaries until all actuals complete. Each temporary is distinct by call site and operand position.

Generated alternatives may have no owner in one case and several in another. Opening a case transfers all active fields. Register the active owners for cleanup before checking scalar payload domains. Declaring-module operations retain authority over opaque resources and provider-mapped variants. A constructor cannot forge a stored provider variant. A public signature cannot reveal a private type. An imported type retains the identity of its defining module.

A declaration can be public while its physical ownership contract lies outside the word or view export ABI. A public copying wrapper around it can still be exported. The [composition examples](../tests/modules/composition/entry.vive) exercise public and private helpers, returned alternatives, nested arguments and cleanup.

[Earlier module rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-module-012)

<a id="s-module-006"></a>
<a id="s-module-007"></a>
<a id="s-module-008"></a>
<a id="s-module-009"></a>
<a id="s-module-010"></a>
<a id="s-module-011"></a>
**S-MODULE-006 through S-MODULE-011 - Imports over borrowed memory.** Read-only `Bytes` and `Words` inputs, editable bytes, scalar values, records, resources and checked providers can share a graph. A helper can forward a whole input or a checked window under the declared access mode. A window checks its bounds before entry and closes on either return. It cannot escape as an unanchored value. The caller retains the backing. Earlier writes remain visible on refusal.

Qualified lookup uses the importing module's bindings. A forwarded name retains the defining contract, including type identity, modes and loan origins. A name cannot be made public by granting the wrong module or importing an unrelated declaration. Provider-backed byte comparison still needs its byte-order provider. [S-LIBRARY-042](#s-library-042) · [Borrowed module checks](../tests/component/test_count_resource_views.py)

[Earlier module rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-module-006)

<a id="s-effect-001"></a>
**S-EFFECT-001 - Explicit bounded spawn authority.** An ordinary Source function
MAY put `!{spawn}` or `!{}` between its result contract and body. Omission leaves
existing pure API objects unchanged. An explicit annotation contributes an
`effects` array to the public API and its canonical fingerprint, including an
explicit empty array. Unknown/duplicate effects and annotated Core bindings or
bodyless declarations reject `S_EFFECT`; malformed punctuation rejects syntax.

Source export visibility is independent from native-root/link visibility. Every
originally public declaration MUST retain its explicit or omitted effect bound
when imported. Making its generated/link representation private MUST NOT enable
private inference for that declaration. Genuinely private unannotated helpers
still infer; omitted effects stay omitted in API syntax and fingerprints.

A public function MUST declare the spawn authority required by any transitive
call. Private functions without annotations infer these requirements over the
checked call graph; an explicit private annotation is an upper bound.
A declared callee requirement remains caller-visible even if its current body
uses no spawn. Public omission and explicit `!{}` permit no spawn requirement.
Module forwarding MUST preserve that contract; changing an unrelated private
body cannot change the selected public API. Body edits use the actual parsed
body span after the annotation, not its braces.

This development slice admits authority declarations and propagation, not task
execution or general effect inference. It grants no Core host operation or
runtime capability. Existing experimental resource/library admission remains
separate; alloc/io/net and the other general effects below remain candidates.
S-TASK-001 separately admits the bounded scalar-child execution connector.

Effects are finite nominal capabilities such as `alloc`, `io`, `net`, `clock`, `random`, `spawn` and `unsafe`. Public functions declare them; omission denotes pure. Private effects may be inferred within a bound. An implementation cannot add an effect behind a public interface. An effect reports interaction/authority; it does not prove an external response or liveness. There is no mandatory dynamic effect dispatcher.

## Host data and foreign calls

<a id="s-library-001"></a>
**S-LIBRARY-001 - Explicit checked Core word bindings.** The experimental
`--core-library FILE` option binds private bodyless declarations to public Core
word procedures. An unqualified prototype binds the identically named public
Core procedure. Explicit scalar Result instances follow S-LIBRARY-002; explicit
instances for named outcomes remain outside this profile. Every prototype,
including unused ones, MUST have explicit scalar parameter domains and either a scalar `Result[A,E]` or a named sum with
exactly the alternatives `Ok` and `Err`. The alternatives carry their declared numeric or Bool fields in order. Public prototypes, inferred
signatures, scalar-only results, other alternatives and outcome-valued inputs
reject. The generated entry name `surface_export` is reserved. This is a bounded
callable bridge; general FFI syntax and a production language freeze remain open.

```vive
module word_client;
pub domain N = 0..9;
pub sum Answer { Err(N), Ok(N,N) }
deliver(n:N) -> Answer;
pub run(n:N) -> Answer { return deliver(n); }
```

The compiler queries the checked public Core interface afresh. Core formals
MUST be plain words without loans or generic parameters. Surface input names
MUST match exactly the live-on-entry formals; Surface declaration order determines
argument evaluation, and names determine placement in Core's formal order.
An ordinary callee MAY retain, mutate or consume each private input copy on either
ordinary exit. Input occupancy never makes an input into a payload result slot.
Unaccounted vacant formals reject. Formal names such as `value` and `error` have
no special output meaning.

For scalar `Result[A,E]`, each ordinary exit MUST produce one unambiguous
initially vacant word, or its explicit Surface payload domain MUST contain
exactly one value. An absent word reconstructs that unique value, including a
nonzero singleton; Bool is not a singleton. A present word MUST be guarded even
for a singleton domain. Existing singleton reconstruction is unchanged.

For a named sum, each exit MUST produce exactly its alternative's declared field
count, through initially vacant word formals in Core declaration order. A
singleton field still requires its own word. An empty alternative contains no
payload word. The two exits MAY share vacant formals, but each exit's complete
arity must match. Surface alternative order determines the ordinary tag: Core
success constructs `Ok`, and Core refusal constructs `Err`, in either declaration
order. The Surface carrier contains the tag and maximum payload width; inactive
padding is zero. This introduces no numeric default, automatic narrowing or new
Core representation.

Scalar arguments are copied left to right into distinct call-local snapshots,
including repeated occurrences of one Source binding. Every selected payload is
snapshotted before temporary storage is restored or dropped. All active fields
MUST satisfy their own Surface domains, including fields of an ignored result;
Bool is guarded to zero or one. Invalid Source inputs or active payloads trap.
An ignored or zero-input call still executes. Core Fault keeps its whole-program
unwinding path. Ordinary refusal, Fault and Source traps retain distinct causes;
a native false return leaves every caller output untouched and exposes no
Reference diagnostic message. S-OWNER-001 and owner-transition profiles keep
their separate requirement that scalar inputs survive both ordinary exits.

Named Core exports support inline and shared Surface calls.
`emit-core-export` requires `--output` to anchor a relative `.vive` import whose
path fits Core's single-token syntax. Standalone Core emission rejects these
bindings. Both strategies preserve Core privacy and avoid generated helper-name
collisions. The bounded module rules retain nominal identities, visibility and
explicit public type closure. Checked Source, API, context and provider-bound
edit routes select this same word profile; process success from an inspection
can still report invalid, repairable Source. A checked query or edit is not final
Core admission or host authority.

Final linked Core still requires checking and native export. Dependencies must
be regenerated/rechecked after changes; a query does not freeze their bytes.
API fingerprints describe Source contracts. Provider-bound edit revisions cover
the complete loaded Source/Core closures and canonical targets, including private
and unused text; they are separate from API fingerprints. Foreign execution
requires Core's existing grant for the exact declaring module. Borrowed bytes,
automatic ordinary finalization, general resource/concurrency and richer host
transport retain their separate profiles.

The [word admission qualification](../tests/libraries/multi-output/admission/CANDIDATE.md)
retains normal Source-to-Core-to-Reference/native cases, malformed declarations,
argument snapshots, zero-input calls, both alternative orders, Fault/publication,
legacy scalar Results/singletons, dependency edits and exact host-grant controls.
Its finite receipts keep the actual source/tool revisions and unchanged original
oracles; they establish no general native-refinement theorem. Earlier
[scalar bridge](../tests/libraries/README.md),
[singleton](../tests/libraries/singletons/README.md) and
[consumed-copy](../tests/libraries/consumed-words/README.md) qualifications retain
their own narrower historical pins.

**Internal byte-control note.** The separately gated read-only byte experiment
uses a private Core adapter when a call-local window targets a provider whose
ordinary error carries scalar fields. The adapter receives a named whole byte
descriptor and transports either provider outcome through success-only carriers.
Before-entry window refusal follows the caller's trap edge without inventing an
ordinary error payload. Scalar snapshots, selected-domain checks, inactive zero
padding, Fault unwinding and host publication retain their existing meanings.
The [frozen regression and finite execution evidence](../tests/libraries/borrowed-bytes/window-outcomes/README.md)
cover both ordinary outcomes and ignored invalid payloads. This repairs internal
lowering. Core VC-002/003/005 and
VC-013 need no semantic change, new instruction, grant or ABI.

An [explicit private Source-profile candidate](../tests/libraries/borrowed-bytes/admission/CANDIDATE.md)
additionally separates builtin read-only inputs from provider selection and
resolves declared domain/sum/resource identities named `Bytes` first. Its bounded
module and callable paths have finite Reference/native evidence. Those receipts
retain their private-profile pins; they do not stand in for the later normal
CLI/context/edit/host qualification. This candidate does not widen Core's rules.

<a id="s-library-003"></a>
<a id="s-library-004"></a>
**S-LIBRARY-003 through S-LIBRARY-004 - Read-only byte and word inputs.** In value functions `view input:Bytes` borrows bytes and `view input:Words` borrows unsigned words. The corresponding Core inputs are `bytes` and `span`. They must be live on entry and retained on both ordinary exits. An imported public helper can forward the whole input or a window. An input descriptor cannot be rebound, stored, consumed or returned as an owning value. Its lifetime is the call. A nominal type that shadows a built-in name does not acquire the built-in transport.

For an explicit provider binding, names determine the checked Core formal positions. Evaluate actuals once in source order. Match each selected output to its active payload position. An ordinary error, including `Err(0)`, is separate from a failed domain or range guard. At a borrowed host boundary the caller supplies initialized storage throughout the synchronous call. The wrapper checks representable extent and required separation before entry. Examples and the original cross-layer controls are in the [borrowed-input tests](../tests/component/test_count_resource_views.py).

[Earlier library rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-library-003)

<a id="s-library-012"></a>
<a id="s-library-013"></a>
<a id="s-library-014"></a>
<a id="s-library-015"></a>
<a id="s-library-016"></a>
<a id="s-library-017"></a>
<a id="s-library-018"></a>
<a id="s-library-019"></a>
**S-LIBRARY-012 through S-LIBRARY-019 - Byte and word windows and projections.** `edit input:Bytes` grants exclusive access for a synchronous call. `view` grants shared access only. An edit input can supply a read-only argument, retaining its original access on return. A reader cannot supply an edit argument. A downgrade goes through a checked read-only frame, including on calls to a provider.

Value syntax `input[first..last]` selects a half-open range. Evaluate and snapshot endpoints in order. Require `first <= last <= input.len` before entering the callee or evaluating later actuals. Valid empty ranges include the end of empty storage. Use byte positions for Bytes and element positions for Words. A nested window uses its immediate parent's extent. The caller recovers that extent on both ordinary exits. Writes to its backing remain visible if a later step fails. The same obligations apply to an imported or forwarded call.

`Value(input[index])` reads an indexed element, and `Count(input.len)` converts the extent. Supply an explicit numeric domain. The index is an admissible literal or independently typed expression and is evaluated once. Check the bounds, then the declared result domain. A failed check traps without publishing a new result. Other elements acquire no domain promise. [Core byte windows](../../core/spec/SPEC.md#vc-005)

[Earlier library rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-library-012)

<a id="s-library-044"></a>
**S-LIBRARY-044 - Provider-backed search queries.** A module importing [std.search](../std/search.vive) supplies [the Core search provider](../../core/std/search.vive), including when checking or exporting the module. On a sorted unsigned word span, `lower` returns the first index whose value is at least the key and `upper` the first whose value is greater. If there is no such index, the result is the span length. `find` returns the first match or an error carrying the insertion index. `bounds` reports membership and both indices. All indices are relative to the selected span. Imports, windows and private prototypes are checked at their use sites under S-MODULE-011. See the [search histories](../tests/stdlib/search-provider/QUALIFIED.md).

<a id="s-library-043"></a>
**S-LIBRARY-043 - Checked hashmap entry procedures.** The ordinary hashmap
facade MAY bind `remove_entry(edit map:Map,query:Key)->Removal` and
`take_entry(edit map:Map,key:Key)->Removal` to the checked
`map_remove_entry[word,word]` and `map_take_entry[word,word]` frames, where
`Removal` is the flat named outcome `Ok(Key,Value)` first and `Err(Empty)`
second. Mapping MUST retain the exact Map on both ordinary exits and the
scalar snapshots; the Ok edge publishes the stored key and value as two fresh
words in formal order; refusal reconstructs the declared `Empty(0)`
singleton. For `remove_entry` the provider receives a retained, loan-free `ref<word>` to a copy of the query. `take_entry` takes the query word. Neither operation allocates. More generally an explicitly bound retained-owner operation can take several such numeric inputs, including alongside view inputs. Bind the exact formal names. Each reference has its own snapshot. Both exits release every temporary reference and snapshot before resuming the caller.

The insert, upsert, lookup, membership, capacity and clearing contracts
remain unchanged. No public loan, new provider adapter shape or Core ABI
change is introduced. See the
[qualification](../tests/stdlib/hashmap-remove-entry/QUALIFIED.md) for the
finite present-key, missing-key, boundary-pair, reinsertion, composition and
refusal evidence.

<a id="s-library-042"></a>
**S-LIBRARY-042 - Provider-backed bytes comparison.** The ordinary bytes
facade MAY bind private named-sum prototypes `byte_equal(view
left:Bytes,view right:Bytes)->Comparison` and `byte_compare(view
left:Bytes,view right:Bytes)->Ordering` to the checked `byte_equal` and
`byte_compare` Core procedures (the std.utf8 prototype pattern), with public
Source members composing over them. Mapping MUST retain both exact readonly
byte views on the single reachable ordinary exit; the provider's fresh word
publishes the query answer. equal reports identical contents as Bool;
compare returns the unsigned lexicographic order code (0 less, 1 equal, 2
greater); unequal lengths MUST NOT compare equal even over a shared prefix.
Both Core procedures are single-exit total queries, so the nullary Err arms
are unreachable for this checked provider, and neither query allocates.
Checking any module that imports std.bytes MUST supply the byte-order
provider through the ordinary checked import contract.

The other two public `std.bytes` operations are ordinary editable Source,
not calls to the comparison provider. `fill(edit input:Bytes,value:Byte)->Count`
replaces every selected byte. `reverse(edit input:Bytes)->Count` reverses the
selected bytes in place. Each returns the selected length; empty input
performs no stores, and reversing a singleton leaves it unchanged. With a
call-local window, neither operation writes outside the selected extent.
Invalid window geometry or an out-of-domain fill value prevents the call
from writing; it does not undo prior caller writes.

The [edit replay](../tests/stdlib/bytes/EVIDENCE.md) and
[comparison replay](../tests/stdlib/bytes-comparison/QUALIFIED.md)
qualify different operations. Neither binding exports a loan or changes
the native ABI.

#### UTF-8 validation of borrowed bytes

[std.utf8](../std/utf8.vive) supplies
`validate(view input:Bytes)->Validation` and `valid(view input:Bytes)->Bool`
through the explicitly selected readonly Core provider. The `Validation`
outcome is `Ok(Count)` or `Err(Count,Step)`, where `Count` is a full-word
byte count and `Step` ranges from 0 through 3.

Success returns the extent in bytes, not the number of Unicode scalars.
An ordinary error returns the number of bytes occupied by complete scalar
encodings before the invalid fragment, relative to the selected view.
`Step=0` means truncation. `Step=1` denotes an invalid leading byte or first
continuation, and `Step=2` and `Step=3` denote invalid later continuations.
`valid` returns true exactly for `Ok`. Invalid geometry or malformed
provider transport is a fault, not `Err` or false.

The operation validates UTF-8 scalar encoding, rejecting overlong forms,
surrogates and encodings above U+10FFFF. It does not normalize text, count
graphemes, or acquire a string owner. The
[qualification](../tests/libraries/utf8/README.md) separates standalone
and ordinary module replays; the Boolean view reuses the validation
histories.

<a id="s-library-041"></a>
**S-LIBRARY-041 - Checked deque remainder verbs.** The ordinary deque facade
MAY bind `rotate_left(edit deq:Deque,count:Count)` and
`rotate_right(edit deq:Deque,count:Count)`, each `Result[Done,Refused]`,
`make_contiguous(edit deq:Deque)->Result[Done,Refused]`,
`swap_remove_front(edit deq:Deque,index:Count)->Result[Value,Empty]` and
`swap_remove_back(edit deq:Deque,index:Count)->Result[Value,Empty]`,
`truncate(edit deq:Deque,length:Count)->Result[Done,Refused]` and
`clear(edit deq:Deque)->Result[Done,Refused]` to the checked
`deque_rotate_left[word]`, `deque_rotate_right[word]`,
`deque_make_contiguous[word]`, `deque_swap_remove_front[word]`,
`deque_swap_remove_back[word]`, `deque_truncate[word]` and
`deque_clear[word]` frames. Mapping MUST retain the exact Deque and the
scalar snapshots on both ordinary exits; the swap_remove variants publish the
displaced resident as a fresh value word. Rotations refuse a count above the
length before any mutation and are head-only on a full ring;
make_contiguous reorders in place with its ordinary Err structurally
unreachable; truncate drops the logical suffix without moving the prefix and
leaves a beyond-end request unchanged; clear truncates to zero, resets the
head and retains the backing, its Err arm unreachable for this checked word
binding like the membership queries.

The push, pop, lookup, reservation, edit and release contracts remain
unchanged. No public loan, new provider adapter or Core ABI change is
introduced. See the
[qualification](../tests/stdlib/deque-remainder/QUALIFIED.md) for the finite
rotation, swap-remove, contiguity, truncation, clearing and refusal evidence.

<a id="s-library-040"></a>
**S-LIBRARY-040 - Checked deque edit verbs.** The ordinary deque facade MAY
bind `swap(edit deq:Deque,left:Count,right:Count)`,
`remove(edit deq:Deque,index:Count)->Result[Value,Empty]` and
`insert(edit deq:Deque,index:Count,item:Value)->Result[Done,Refused]` to the
checked `deque_swap[word]`, `deque_remove[word]` and `deque_insert[word]`
frames. Mapping MUST retain the exact Deque and the scalar snapshots on both
ordinary exits. Swap exchanges two logical residents without moving the ring
head or allocating; it refuses when either index is outside the live length
before any mutation and treats an equal-index request as a no-op success.
Remove preserves order by shifting the hole toward the nearer endpoint,
advancing the head when the prefix moves, and publishes the displaced value
or Empty. Insert refuses an index beyond the end before growing or moving any
resident and retains the item and the deque on refusal. Core names the
formals left, right, index and item; scalar matching is by name.

The push, pop, lookup, reservation and release contracts remain unchanged.
No public loan, new provider adapter or Core ABI change is introduced. See
the [qualification](../tests/stdlib/deque-edits/QUALIFIED.md) for the finite
swap, removal-branch, refused-insert, accepted-insert, composition, guard and
refusal evidence.

<a id="s-library-039"></a>
**S-LIBRARY-039 - Checked vector edit verbs.** The ordinary vector facade MAY
bind `swap(edit vec:Vector,i:Count,j:Count)`, `clear(edit vec:Vector)` and
`truncate(edit vec:Vector,length:Count)`, each `Result[Done,Refused]`, to the
checked `vector_swap[word]`, `vector_clear[word]` and `vector_truncate[word]`
frames. Mapping MUST retain the exact Vector and the scalar snapshots on both
ordinary exits. Success returns the exact singleton Done(0); refusal returns
the exact singleton Refused(0). Swap refuses when either index is outside the
live length before touching any resident, leaving contents, length and
capacity unchanged; clear truncates to zero retaining the backing without
allocating; truncate drops the suffix in increasing index order and leaves a
beyond-prefix request unchanged. The clear and truncate Err arms are
unreachable for these checked word bindings. Core names the formals i, j and
length and scalar matching is by name, so the facade parameters carry those
names.

The push, pop, insert, remove and capacity contracts remain unchanged. No
public loan, new provider adapter or Core ABI change is introduced. See the
[qualification](../tests/stdlib/vector-edits/QUALIFIED.md) for the finite
swap, refused-swap, clear-reuse, truncate, beyond-prefix and refusal evidence.

<a id="s-library-038"></a>
**S-LIBRARY-038 - Checked deque capacity reservation.** The ordinary
deque facade MAY bind `reserve(edit deq:Deque,additional:Count)` and
`reserve_exact(edit deq:Deque,additional:Count)`, each
`Result[Done,Refused]`, to the checked `deque_reserve[word]` and
`deque_reserve_exact[word]` frames. Mapping MUST retain the exact Deque and
the scalar snapshot on both ordinary exits. Success returns the exact
singleton Done(0); refusal returns the exact singleton Refused(0). The policy
checks the wrapped addition and the two-to-the-sixty-third ceiling before any
rounding or allocation, so a refusal returns the identical ring with its
residents, order and capacity unchanged; a request whose need already fits is
an allocation-free no-op; reserve_exact lands on the exact required count
rather than the rounded growth target.

The push, pop, lookup and release contracts remain unchanged. No public
loan, new provider adapter or Core ABI change is introduced. See the
[qualification](../tests/stdlib/deque-reserve/QUALIFIED.md) for the finite
ring-growth, refusal, exact-target, no-op, edge and refusal evidence.

<a id="s-library-037"></a>
**S-LIBRARY-037 - Checked word-map clearing.** The ordinary std.hashmap facade
MAY bind `clear(edit map:Map)->Result[Done,Refused]` to the checked
`map_clear[word,word]` frame. Mapping MUST retain the exact Map on its single
reachable ordinary success exit and return the exact singleton Done(0).
Clearing removes every resident, retains the backing and its usable capacity,
and leaves the map reusable without requesting allocation; the declared
Refused(0) Err arm is unreachable for this checked word binding, matching the
vacuous arms of len, capacity and the membership queries.

The insert, upsert, lookup, membership and removal contracts remain
unchanged. No public loan, new provider adapter or Core ABI change is
introduced. See the
[qualification](../tests/stdlib/hashmap-clearing/QUALIFIED.md) for the finite
reuse, growth-retention, empty-map, boundary and initialization-refusal
evidence.

<a id="s-library-036"></a>
**S-LIBRARY-036 - Checked word-map capacity management.** The ordinary
std.hashmap facade MAY bind `reserve(edit map:Map,additional:Count)`,
`shrink_to(edit map:Map,minimum:Count)` and `shrink_to_fit(edit map:Map)`, each
`Result[Done,Refused]`, to the checked `map_reserve[word,word]`,
`map_shrink_to[word,word]` and `map_shrink_to_fit[word,word]` frames. Mapping
MUST retain the exact Map and the scalar snapshot on both ordinary exits.
Success returns the exact singleton Done(0); refusal returns the exact
singleton Refused(0). Contents survive every rehash; an empty map may drop to
no backing and any nonempty backing keeps at least eight buckets, so a small
map never shrinks; a request whose need still fits the recomputed backing
rehashes onto the current backing without allocating; a refusal retains the
map, its contents and its capacity.

The insert, upsert, lookup, membership and removal contracts remain
unchanged. No public loan, new provider adapter or Core ABI change is
introduced. See the
[qualification](../tests/stdlib/hashmap-capacity/QUALIFIED.md) for the finite
reserve-growth, guard-refusal, shrink, denied-shrink, no-op and refusal
evidence.

<a id="s-library-035"></a>
**S-LIBRARY-035 - Checked word-map membership and emptiness.** The ordinary
std.hashmap facade MAY bind `contains(edit map:Map,key:Key)->Result[Bool,Refused]`
to the checked `map_contains[word,word]` frame and
`is_empty(view map:Map)->Result[Bool,Refused]` to `map_is_empty[word,word]`.
The contains mapping MUST retain the exact Map and the Key snapshot on its
single ok exit; the is_empty mapping MUST retain the borrowed map view. Both queries are total
on their single ok exit: contains reports the probe outcome as Bool(1) for a
present key and Bool(0) for an absent key; is_empty reports whether the map
holds no resident. The declared Err arms are unreachable for these checked
word bindings and carry the exact singleton Refused(0), matching the vacuous
refusal arms of len and capacity. contains declares its owned map editable
because the retained Core probe binding requires it, while is_empty borrows a
view. A probe requests no allocation. The caller may reuse the original scalar key
and the map after either outcome.

The insert-only duplicate, upsert, lookup and removal contracts remain
unchanged. No public loan, new provider adapter or Core ABI change is
introduced. See the
[qualification](../tests/stdlib/hashmap-membership/QUALIFIED.md) for the
finite lifecycle, filled-capacity, boundary, refusal and growth-rehash
evidence. Its [placement correction](../tests/stdlib/hashmap-membership/QUALIFIED.md#placement-correction-2026-11-23)
distinguishes the historical wrapped chain from the separate current-placement
case.

<a id="s-library-034"></a>
**S-LIBRARY-034 - Copied word-map upsert.** The ordinary std.hashmap facade
MAY bind `upsert(edit map:Map,key:Key,value:Value)->Result[Done,Refused]` to the
checked `map_put[word,word]` frame. Mapping MUST retain the exact Map and the
snapshots of Key and Value on both ordinary exits. Success returns the exact
singleton Done(0); refusal returns the exact singleton Refused(0). A present
key is replaced in place and the stored count is preserved; an absent key
inserts one new resident. A refusal retains the original map contents, key and
value. The caller may reuse the original scalar key, value and map after
either outcome.

A replacement preserves the usable capacity without allocation; an absent-key
insertion follows the existing map_insert growth and refusal policy. The
insert-only duplicate contract of S-LIBRARY-032 and the lookup and removal
contracts remain unchanged; upsert never reports whether the key was present.
No public loan, new provider adapter or Core ABI change is introduced. See the
[qualification](../tests/stdlib/hashmap-upsert/QUALIFIED.md) for the finite
replacement, duplicate-guard, absent-key, full-word-boundary, and
allocation-refusal evidence.

<a id="s-library-033"></a>
**S-LIBRARY-033 - Copied word-map removal.** The ordinary std.hashmap facade
MAY bind `remove(edit map:Map,key:Key)->Result[Value,Empty]` to the checked
`map_remove[word,word]` frame. Mapping MUST retain the exact Map and the
snapshot of Key on both ordinary exits. Success returns the removed Value;
a missing key returns the exact singleton Empty(0). A stored zero is a
successful result. The caller may reuse the original scalar key and the map
after either outcome.

A hit removes one resident, preserves reachability of its remaining peers,
and keeps the usable capacity. A miss preserves the contents and capacity.
Neither outcome requests allocation. No public loan, new provider adapter or
Core ABI change is introduced. See the
[qualification](../tests/stdlib/hashmap-remove/QUALIFIED.md) for the finite
hit, miss, reinsertion and allocation-refusal evidence. Its
[placement correction](../tests/stdlib/hashmap-remove/QUALIFIED.md#placement-correction-2026-11-23)
limits the original collision-chain observation to the earlier provider.
[Separate entry-procedure cases](../tests/stdlib/hashmap-remove-entry/QUALIFIED.md#placement-correction-2026-11-23)
exercise the current wrapped placement.

<a id="s-library-032"></a>
**S-LIBRARY-032 - Checked word hash-map subset and requirement transport.**
The ordinary std.hashmap Source module MAY bind the existing checked
HashMap<word,word> procedures below. Count, Key and Value span
0..18446744073709551615, Inserted spans 0..1, and Done/Refused span 0..0.
Their declaring-module identities remain distinct. Opaque Map selects release
as its exact finalizer; public Source ownership does not add a native owner ABI.

| Public operation | Checked word binding and result |
| --- | --- |
| init(reserve:Count) | map_init[word,word]; Result[Map,Refused] |
| len(view map:Map) | map_len[word,word]; Result[Count,Refused] |
| capacity(view map:Map) | map_capacity_ref[word,word]; Result[Count,Refused] |
| insert(edit map:Map,key:Key,value:Value) | map_insert[word,word]; Result[Inserted,Refused] |
| release(take map:Map) | map_drop[word,word]; Result[Done,Done] |

Init publishes an owner only on success. Reserve requests live-entry capacity,
not raw buckets; capacity reports usable entries under the existing Core policy,
not guaranteed allocatability over the full Count range. Insert retains Map on
both ordinary exits, snapshots Source scalar key/value arguments, and publishes
a fresh Inserted value 1 for a new key or 0 for a duplicate. A duplicate preserves the
resident pair rather than replacing its value. Ordinary growth refusal preserves
the map; returned physical input words do not become new Source result payloads.
Release consumes the owner. Existing exact nominal/finalizer, checked carrier,
readonly-reference disposal and scalar publication rules remain mandatory.

Provider selection MUST preserve declared word arity, ordering and float-family
restrictions and reject an unbound key parameter. A key bound MAY be discharged
only by the actual Core property check for its concrete word substitution.
Only unconditional property requirements on known parameters whose actual word
type passes that same property check MAY be removed. Conditional disposal,
method/binding, selected-call and nominal obligations MUST remain represented;
selected calls do not become unconditional properties or reveal private goals.

Saved checked declarations MUST decode the existing requirement projection,
including supported properties, bindings, opaque selected calls and fault-
conditional disposal. Unknown kinds, fields or malformed types reject that
entry; malformed transport MUST NOT silently erase its obligations. Missing
legacy explanatory metadata uses explicit defaults, not a claim to recover exact
source origins. This transport remains a trusted checked-declaration boundary,
not an end-to-end theorem or a bypass of actual Core admission.

The [five-history qualification](../../surface/tests/stdlib/hashmap/QUALIFIED.md) records independent insertion,
duplicate, capacity, scalar-snapshot and allocation/refusal observations. Without
lookup it does not observe the resident payload after a duplicate; collision,
iteration, generic keys, escaping references, full-range allocation and
performance/size/token/native-proof claims remain outside this subset. The Core
machine, standard library and ABI are unchanged.

#### Owning word-map resource operations

`std.hashmap.drain` and `std.hashmap.into_iter` take the whole map, not an
index range. Both preserve its backing in the new owner without allocating.
Their declared `Err` payload would return the map; the concrete constructors
have no reachable ordinary refusal. The caller must settle the returned
owner even if it never reads from it.

| Public operation | Ordinary result |
| --- | --- |
| `drain(take map:Map)` | `Result[Drain,Map]`; transfer the map into a drain. |
| `drain_len(view drain:Drain)` | `Result[Count,Refused]`; read the remaining entry count. |
| `drain_finish_empty(take drain:Drain)` | `Result[Map,Drain]`; recover an empty map with the same capacity, or return the unchanged nonempty drain. |
| `release_drain(take drain:Drain)` | `Result[Done,Done]`; consume the drain, dispose of its entries and release the backing. |
| `into_iter(take map:Map)` | `Result[MapInto,Map]`; transfer the map into a consuming iterator. |
| `into_len(edit iter:MapInto)` | `Result[Count,Refused]`; read the remaining entry count without advancing. |
| `release_into(take iter:MapInto)` | `Result[Done,Done]`; consume the iterator, dispose of its entries and release the backing. |

The public word facade exposes neither `drain_next` nor `into_next`.
Without pair-yield access, a caller using only this facade must empty the
map before acquisition to recover it through `drain_finish_empty`.
`release_drain` and `release_into` are destructive finalizers, not routes
back to a map.

The [public allocator replay](../tests/stdlib/HASH-NATIVE.md#results)
checks both resource families with the original word backing. The
[private pair replay](../tests/stdlib/hashmap-pair/QUALIFIED.md)
observes stored keys and values through isolated defining-module bindings;
it does not add either operation to the public API. The separate
[typed `std.map`](../../core/std/map.md) provides typed pair operations
under its own checked contracts.

<a id="s-library-031"></a>
**S-LIBRARY-031 - Concrete word-vector replacement.** The ordinary std.vector
module adds `replace(edit vec:Vector,index:Count,item:Value)->Result[Value,Empty]
= vector_replace_word`. It retains the module's exact existing nominals. At a live
index, success replaces that element with item and returns the displaced word.
Length, capacity and all other element positions stay unchanged. An index outside
live length returns ordinary Empty(0), preserves the original contents and
publishes no success word. Spare capacity alone does not admit an index.

The concrete Core word helper copies index and item to private local words before
the checked buffer exchange and publishes the displaced word through a fresh
success-only output. The caller's Source index and item remain reusable unchanged.
The edited owner remains the same on both ordinary exits; no allocation, borrowed
result or owning-element transfer is introduced. Existing exact owner maps,
scalar guards/snapshots, vacancy checks, readonly edit denial and trap cleanup
remain authoritative. No live Core input is reclassified as a fresh Source result;
no rollback promise is added for later guards or caller effects.

This is a Core standard-library addition plus one Source alias, not a change to
Core language/checker/IR, compiler, provider binder, lowerer or native ABI. The
[eight-history replacement cohort](../../surface/tests/stdlib/vector-replace/QUALIFIED.md) records one real candidate
and independently frozen literal outcomes. Earlier mutation, read/query and full
cohorts retain separate pins. Generic/owning exchange, escaping references,
additional owner authority, native owner entries and performance/size/token/
native theorem claims remain excluded.

<a id="s-library-030"></a>
**S-LIBRARY-030 - The ordinary std.deque word module.** Programs MAY include the
maintained std.deque Source module and its existing checked owned_deque Core
library in their explicit source graph. Count and Value span
0..18446744073709551615; Done, Refused and Empty each span0..0. These remain exact
declaring-module nominals; equal bounds never equate them with std.vector types.
Deque is opaque and selects release as its exact finalizer. Large public bounds
retain S-TOOL-001's canonical decimal-string encoding and existing word transport.

| Public Source operation | Existing checked word binding and result |
| --- | --- |
| init(cap:Count) | deque_init[word]; Result[Deque,Refused] |
| push_front(edit deq:Deque,item:Value) | deque_push_front[word]; Result[Done,Refused] |
| push_back(edit deq:Deque,item:Value) | deque_push_back[word]; Result[Done,Refused] |
| pop_front(edit deq:Deque) | deque_pop_front[word]; Result[Value,Empty] |
| pop_back(edit deq:Deque) | deque_pop_back[word]; Result[Value,Empty] |
| len(view deq:Deque) | deque_len_ref[word]; Result[Count,Refused] |
| capacity(view deq:Deque) | deque_capacity_ref[word]; Result[Count,Refused] |
| get(view deq:Deque,index:Count) | Source wrapper over private deque_get[word]; Result[Value,Empty] |
| release(take deq:Deque) | deque_drop[word]; Result[Done,Done] |

Acquisition creates one owner only on success; release consumes it. Both push/pop
outcomes retain the original edited owner. Push consumes only a private Core
word snapshot, leaving the Source Value actual reusable; pop publishes a fresh
word on success and ordinary Empty(0) on empty input. Front/back operations retain
logical order through ring wrap and growth. Capacity reports backing element
slots, not live length: requested initial capacity three rounds to four under the
existing deque policy. Arithmetic/allocator refusal remains explicit and does
not promise that every representable Count is allocatable.

Readonly len/capacity use S029's catalog-revalidated ordinary nominal carrier and
S024/S026's exact retained-reference/scalar/drop rules. Public visibility grants
no Source fields, owning host entry or additional resource authority.
The [eight-history module qualification](../../surface/tests/stdlib/deque/QUALIFIED.md) uses one real imported
candidate and independent literal expectations. Earlier direct-deque and nominal-
view evidence retains separate pins. No compiler, Core library/checker/IR,
grammar, ABI, provider or performance/size/token/native theorem change follows.

The additive public `get(view deq:Deque,index:Count)->Result[Value,Empty]`
returns a copied logical-index word or ordinary Empty(0) for an empty/out-of-live-
range index. Private DequeWord/deque_word uses existing deque_get[word] and the
catalog-validated lexical resident/certified copied-return mechanism. Resident and
adapter end before publication; no reference escapes or new compiler grant is
introduced. The prior eight public contracts remain unchanged. The
[lookup qualification](../../surface/tests/stdlib/deque-get/QUALIFIED.md) reuses eight exact original deque case
objects, including outputs: eight reused, zero new. Added first/last/end/MAX/empty
checks and temporary front99 mutation/readback/restoration preserve saved copies
and the original drain/allocation/refusal tuples. Earlier direct/module/query
cohorts retain separate pins; no Core/lowerer/ABI or generic borrowed API changes.

#### Borrowed word-deque iteration

`std.deque.iter(view deq:Deque)` and `range(view deq:Deque,start:Count,stop:Count)`
return `Result[Iter,Refused]`. `iter` covers the whole logical deque, and
`range` covers `[start, stop)`. A range refuses if `start > stop` or if
`stop` exceeds the live length. Acquiring the cursor does not allocate or
consume the deque. Match the result directly: the `Ok` binder is a lexical
cursor for that exact deque, not an independent owner.

Supply [the whole facade provider](../../core/std/deque_into_iter.vive)
even when the caller uses only borrowed operations. It imports the ring
primitives and provides the consuming bindings checked with the same module.

| Operation inside the acquisition arm | Result |
| --- | --- |
| `iter_len(view deq:Deque,edit iter:Iter)` | `Result[Count,Refused]`; inspect the unvisited count without advancing. |
| `iter_next(view deq:Deque,edit iter:Iter)` | `Result[Value,Empty]`; copy the first unvisited word and advance the front. |
| `iter_next_back(view deq:Deque,edit iter:Iter)` | `Result[Value,Empty]`; copy the last unvisited word and retreat the back. |

Both step operations share one interval, including across ring wrap. When
it is empty, either step returns `Err(Empty(0))` without changing the deque
or cursor. No element reference escapes in the returned word.

While the cursor is live, the caller may view the issuing deque, but must
not edit or take it. Supplying another deque with the same type or contents
does not satisfy the anchor. The cursor cannot be rebound, stored, returned,
or used after its arm. It has no consuming finalizer or close operation;
ordinary arm exit closes the loan and restores access, including when it
ends before exhaustion. The caller still must settle the owner on ordinary
return. This is distinct from the owning `drain` and `into_iter` families.

The [frozen Source histories](../tests/stdlib/deque-iter/QUALIFIED.md) and
[Linux native replay](../tests/stdlib/deque-iter/NATIVE.md) cover the wrapped
word ring, mixed ends, exhaustion, reacquisition, and reuse of the parent
after early close. The replay does not cover invalid ranges or an empty
parent. The binding does not export generic element references or a
freestanding native cursor.

#### Owning word-deque traversal

Both constructors take the deque. Success moves custody of its backing
into a new owner; ordinary refusal returns the original deque as the
`Err` payload. Rebind and settle whichever owner is returned. Neither
constructor requests an allocation.

| Operation | Ordinary result |
| --- | --- |
| `drain(take deq:Deque,first:Count,stop:Count)` | `Result[Drain,Deque]`; select `[first, stop)`, or return the unchanged deque if `first > stop` or `stop` exceeds the live length. |
| `drain_len(view drain:Drain)` | `Result[Count,Refused]`; report unread words in the selected range. |
| `drain_next(edit drain:Drain)` | `Result[Value,Empty]`; remove the first unread word. |
| `drain_next_back(edit drain:Drain)` | `Result[Value,Empty]`; remove the last unread word. |
| `drain_finish_empty(take drain:Drain)` | `Result[Deque,Drain]`; return the ordered survivors on the original backing when the selected range is exhausted, or return the drain unchanged while words remain. |
| `release_drain(take drain:Drain)` | `Result[Done,Done]`; consume the drain and destroy the backing, including survivors outside the selected range. |
| `into_iter(take deq:Deque)` | `Result[IntoIter,Deque]`; move the whole ring into the iterator. The current word provider packs it without an ordinary refusal path. |
| `into_len(edit iter:IntoIter)` | `Result[Count,Refused]`; report the remaining length. |
| `into_next(edit iter:IntoIter)` | `Result[Value,Empty]`; remove the first remaining word. |
| `into_next_back(edit iter:IntoIter)` | `Result[Value,Empty]`; remove the last remaining word. |
| `release_into(take iter:IntoIter)` | `Result[Done,Done]`; consume the iterator, discarding unread words and releasing the backing. |

Front and back share one unread interval. They return `Err(Empty(0))`
without advancing at exhaustion. Exhaustion does not settle either owner.
`release_drain` and `release_into` are the respective finalizers; neither
returns a deque. `drain_finish_empty` is the non-destructive path for the
surviving deque, not a finalizer.

The [range-drain replay](../tests/stdlib/deque-drain/QUALIFIED.md#maintained-native-replay-2026-11-23)
includes partial-finish refusal followed by release. The separate
[consuming-iterator replay](../tests/stdlib/deque-into/NATIVE.md) includes
early release and an inert allocation denial at the nonallocating
conversion. These are finite word-facade histories, not coverage of a
generic element disposer.

<a id="s-library-029"></a>
**S-LIBRARY-029 - Immutable queries over ordinary nominal resources.** S024/S026's
single-resource view adapter MAY also use a closed ordinary opaque Core named
carrier whose actual arguments are all word. Its catalog declaration MUST NOT be
host-owned, constructible, anchored or paired, and its actual arity MUST match.
The binder MUST revalidate this existing ordinary-owner classification against
the actual catalog, including when a physical carrier map was already supplied.
Merely accepting a reference-shaped name does not grant ordinary-owner authority.
The existing word-buffer path remains admitted.

The checked reference MUST have the exact physical referent, retain it on both
ordinary exits and carry no loan/alternate/paired-origin metadata. Exactly named
scalar value inputs and vacant word/singleton Result outputs retain S026's gates.
Original Source nominal, finalizer and live-duty identities MUST remain distinct:
two resources mapping to the same Core Deque<word> are not interchangeable.
Module ownership/visibility, readonly original-formal checks and both-exit drop
before payload guards/publication/cleanup remain mandatory. No Source field,
stored/returned reference, host-owner, asynchronous/pending or broader policy
permission is added.

Lowering reuses ref.local and drop with the exact checked reference type. Its
reference-shape check is not an unforgeable proof of ordinary classification;
the catalog-backed binder and complete emitted-Core check remain authoritative.
The [nominal-view cohort](../../surface/tests/resources/nominal-views/QUALIFIED.md) uses genuine existing opaque deque
construction/finalization and immutable length/capacity readers, with eight
separate literal histories. It does not change Core libraries/checker/IR or native
ABI, merge Source nominals, expose generic/escaping borrows or establish global
purity, callee-fault unwinding, performance/size/token or native refinement.

<a id="s-library-028"></a>
**S-LIBRARY-028 - Existing indexed word-vector mutations.** The ordinary
std.vector module adds explicit word-instance bindings over existing checked
Core procedures, retaining its exact Vector/Count/Value/Done/Refused/Empty nominals:

| Source operation | Checked binding and outcome |
| --- | --- |
| insert(edit vec:Vector,index:Count,item:Value) | vector_insert[word]; Result[Done,Refused] |
| remove(edit vec:Vector,index:Count) | vector_remove[word]; Result[Value,Empty] |
| swap_remove(edit vec:Vector,index:Count) | vector_swap_remove[word]; Result[Value,Empty] |

Insert accepts an index through the live end and preserves element order. An
index beyond the live end refuses before growth; refused growth preserves the
original live contents. Remove accepts only a live index, returns that word and
closes its gap in order. Swap_remove instead fills the selected position with
the previous last element and removes that last position. Empty or out-of-live-
range removals return ordinary Err(0). All calls retain the same edited owner;
no owned or borrowed element is published.

Source scalar arguments remain ordinary value snapshots. Insert's taking Core
word consumes only its private snapshot on success and retains that snapshot on
refusal; Source item remains reusable. Remove/swap_remove may edit their Core
index slot, but MUST NOT change the caller's Source index. Existing checked
formal/value-input metadata, scalar snapshot handling, exact owner map and vacant
success-word projection provide this boundary. Done/Refused remain declared
singleton payloads rather than publication of a live Core input word. View
resource formals gain no edit authority from these bindings.

The [mutation qualification](../../surface/tests/stdlib/vector-mutations/QUALIFIED.md) keeps twelve manual histories,
query masks, remaining-content order and scalar-reuse observations distinct from
earlier find/read/query evidence. This adds three Source aliases, not compiler,
Core, grammar, lowerer, ABI, provider or owner-count authority changes. Finite
MAX-index and denied-growth cases do not prove full extent or allocation
exhaustion. S-LIBRARY-031 separately adds concrete word replacement through a
fresh-output helper; general exchange, generic/owning elements, escaping borrows
and native owner entries remain separate work; no performance/size/token/native
proof claim follows.

<a id="s-library-027"></a>
**S-LIBRARY-027 - Ordinary Source vector search.** The std.vector module declares
`pub sum Search { Found(Count), Missing, ReadRefused }` and
`find(view vec:Vector,key:Value)->Search` using existing length/word observations
and statement matches. Its original while spelling is separate from S-ITER-004's counted form. It returns Found with the first zero-based live index whose
word equals key. Empty input or reaching the live end without equality returns
Missing. Ordinary refusal from length or the selected word read returns
ReadRefused, never Missing.
Search and its Count payload retain their exact declaring-module identities.

Find retains the caller's owner and readonly authority; no element reference
escapes, no contents/capacity change and no allocation is introduced by the
search. Each scalar query retains S024/S026's local/outer reference-drop rules.
The index starts at zero and increments only after an iteration admitted by
index<length. With length within Count, that bound ensures the increment fits;
this arithmetic argument is not a new compiler theorem. The ordinary while path
preserves existing loop custody checks. No count-loop resource gate is widened.

The [search qualification](../../surface/tests/stdlib/vector-find/QUALIFIED.md) keeps eight independently authored
finite histories and Source/library observations separate from
earlier query cohorts. A full-word key/value case does not qualify a MAX-sized
collection or allocation exhaustion. ReadRefused remains a specified branch
without normal-provider execution credit unless an actual admitted refusal
producer is separately tested. This is Source library composition: no Core,
compiler, grammar, ABI, provider or capability change is introduced. It adds no
escaping/generic/owning-element borrow, iterator permission, native owner entry,
performance/size/token or native theorem claim.

The separate [production resident-find study](../../surface/tests/stdlib/vector-find-resident/QUALIFIED.md) uses private
FindWord/find_word over vector_get[word] inside the while body under S-LOAN-003.
Its direct Ok arm copies the word and falls through; equality and Found return
occur only after resident/adapter closure. Public Search/find/get contracts and
get's vector_read_word mapping remain unchanged. All eight original find inputs
are reused, with zero new independent contexts; their earlier qualification keeps
its own pins. This is Source-only use of existing permission, not a new rule.
Production retains while. At that study's revision, imported count selected a
global one-owner budget constraining two-owner clients. S-MODULE-023 replaces that constraint with per-call custody.

The module additionally provides
`contains(view vec:Vector,key:Value)->Result[Bool,Refused]` and
`is_empty(view vec:Vector)->Result[Bool,Refused]` as ordinary Source wrappers.
Contains maps Found to Ok(true), Missing to Ok(false), and ReadRefused to Err(0).
Is_empty returns Ok(length==0) after successful len and preserves ordinary len
refusal. Refused is distinct from successful false or empty: Result tags remain
part of the value even when payload words are zero. Existing selected public
contracts and provider mappings remain unchanged; the full public inventory
intentionally adds exactly these two functions.

The [Boolean query qualification](../../surface/tests/stdlib/vector-bool-queries/QUALIFIED.md) separates eight reused original
find contexts (zero new normal inputs) from four NEW normal/refusal scenarios
using a genuine checked Core len-refusal fixture. The latter has Source/Core/
Reference scope only, with no native refusal observation claimed. No compiler,
Core, ABI, grammar or language permission change is introduced; this is additive
Source library API. Production still uses while; S-ITER-005 separately localizes
the former global count owner cap without removing lexical graph restrictions.

<a id="s-library-026"></a>
**S-LIBRARY-026 - Nonescaping indexed word reads.** The S024 checked resource-view
adapter MAY additionally accept scalar value inputs. It MUST still admit exactly
one ordinary finalized word-buffer resource in view mode (or S029's separately
validated ordinary nominal carrier) and exactly one matching incoming immutable
Core reference, retained on both ordinary exits. Every other
Source argument MUST be scalar in value mode and map by its exact name to one
incoming Core word, also retained on both exits. Every checked input MUST be
mapped exactly once. No input/output may carry loan or alternate/paired-origin
metadata. Existing vacant word outputs and exact scalar singleton reconstruction
remain unchanged; extra owners, composite/view inputs and owning/borrowed outputs
remain unsupported.

The checked ownerViews plan MUST contain ONLY the physical mapped reference index,
not the scalar input indices. Existing scalar snapshot/value-input handling and
Core formal order remain authoritative. The no-extra-scalar len/capacity mappings
are unchanged. S024's readonly original-formal guard and both-exit drop of the
outer temporary before guards/publication/cleanup remain mandatory.

The ordinary std.vector module adds
`get(view vec:Vector,index:Count)->Result[Value,Empty] = vector_read_word`.
Count/Value/Empty retain their exact existing nominals. The Core word-only helper
borrows one local immutable element reference, copies its word, and drops that
local before publishing the value. A missing index returns ordinary Err(0),
including an index inside spare capacity but outside live length. Failed element
borrow creates no live element loan. Neither outcome transfers the owner, changes
its contents or allocates. The returned word is a copy independent of subsequent
collection mutation; no Source element reference escapes.

The [dedicated qualification](../../surface/tests/stdlib/vector-get/QUALIFIED.md) records actual checked headers,
manual cases and emitted-Core/Reference/native observations. Earlier length and
capacity cohorts retain separate pins. This changes the bounded provider mapping
and ordinary library source, not Core operations/checker, lowerer or native ABI.
It adds no generic/owning-element copy, stored/escaping borrow, general iterator,
performance/size/token or native theorem guarantee.

<a id="s-library-025"></a>
**S-LIBRARY-025 - Checked word-vector capacity queries.** The ordinary std.vector
module adds `capacity(view vec:Vector)->Result[Count,Refused] = vector_capacity[word]`.
It reads the current backing capacity in element slots, not the live element
count, a byte length or an address. Count and Refused keep their existing exact
public nominal identities. The selected Core library accessor uses its existing
immutable capacity operation; this is a library definition and Source binding,
not a new compiler primitive or calling convention.

The binding MUST satisfy all S-LIBRARY-024 requirements: one ordinary finalized
word-buffer owner, one exact both-exit-retained immutable reference, no loans or
additional inputs, scalar word/singleton outputs, and drop of the temporary on
both ordinary continuations before guards/publication/cleanup. It preserves the
original owner's Source custody and readonly authority. No allocation or backing
write is introduced by reading capacity; surrounding reserve/shrink operations
retain their own explicit outcomes and contracts.

The [capacity qualification](../../surface/tests/stdlib/vector-capacity/QUALIFIED.md) keeps the new Core library source
pin separate from the unchanged compiler tools and earlier length/split/shrink
cohorts. Its finite empty/reserve/spare/shrink/refusal histories are not full-word
allocation/exhaustion coverage. No indexing, generic Source collection, stored or
escaping borrow, native owner ABI, performance/size/token or native theorem claim
is added.

<a id="s-library-024"></a>
**S-LIBRARY-024 - Call-scoped immutable resource queries.** An explicit checked
Core binding MAY accept exactly one ordinary finalized Source resource in view
mode and return Result with scalar arms. The exact nominal/finalizer-derived
carrier is a word buffer in S024's original profile; S-LIBRARY-029 separately
admits catalog-revalidated ordinary opaque named carriers. The checked frame
MUST have exactly one incoming
reference to that carrier, retained on both ordinary exits, and no loan, alternate
origin or paired-origin metadata. In S024's original no-extra-input cohort, all
other formals MUST be initially vacant word outputs; each exit MUST select
exactly one word or reconstruct its exact declared scalar singleton. S-LIBRARY-026
separately admits exactly named retained scalar value inputs beside the one
reference. Other additional inputs, owning/borrowed outputs, stored variants and
owner transitions remain outside this adapter. Checked provider-plan
queries expose ownerViews only when nonempty; empty plans retain their encoding.

Lowering MUST open one temporary immutable reference over the evaluated original
owner home, pass that reference to the checked callee, and preserve the parent's
Source custody. It MUST drop the reference on BOTH ordinary continuations,
before payload guards, publication, subsequent owner mutation or finalization.
The temporary cannot be named, stored, returned or captured by Source. Complete
emitted Core MUST admit: Source checking and exit masks alone do not establish
loan closure, global purity or callee-fault unwinding. Core reference access is
immutable; its existing checker, effects/grants and trusted host boundary remain
authoritative. No new Core operation, public native owner ABI or general lifetime
proof is introduced.

The original-token identity of an incoming Source view resource MUST NOT be
forwarded for edit or take. View-to-view forwarding remains permitted; ordinary
owned callers may query without surrendering their owner. This fixes an earlier
readonly enforcement gap. A helper that intentionally mutates MUST declare edit
and be called with actual edit authority; changing the spelling of its local
binding does not grant that authority.

The ordinary std.vector module adds
`len(view vec:Vector)->Result[Count,Refused] = vector_len[word]` using this adapter.
Count/Refused retain their existing exact public nominals. The binding is an
explicit call through the checked library, not an implicit property or a new
capacity, indexing, iterator, generic-element or escaping-borrow API by itself.
S-LIBRARY-025 separately adds capacity and S-LIBRARY-026 adds a copied word read.
Its resource
contract does not admit a standalone native owner entry. The earlier S023 split
and shrink cohorts retain their separate pins; only the
[resource-view qualification](../../surface/tests/stdlib/vector-views/QUALIFIED.md) credits the new query.

<a id="s-library-023"></a>
**S-LIBRARY-023 - The checked std.vector Source module.** The maintained
[std.vector](../std/vector.vive) module is ordinary Source over the existing
checked word-vector provider. Programs MUST include it in their explicit Source
module graph and supply its checked Core dependency; this adds no implicit stdlib
search path, compiler primitive or profile. Its Count and Value are distinct
public nominal domains0..18446744073709551615. Done, Refused and Empty are distinct
singleton0 domains. Public Vector is opaque and selects release as its exact
finalizer. Large API bounds retain S-TOOL-001 canonical decimal-string encoding.

| Public operation | Access and result |
| --- | --- |
| init(cap:Count) | Result[Vector,Refused]; creates an owner only on success |
| push(edit vec:Vector,item:Value) | Result[Done,Refused] |
| pop(edit vec:Vector) | Result[Value,Empty] |
| release(take vec:Vector) | Result[Done,Done]; consumes the owner on both exits |
| reserve(edit vec:Vector,additional:Count) | Result[Done,Refused] |
| reserve_exact(edit vec:Vector,additional:Count) | Result[Done,Refused] |
| shrink_to(edit vec:Vector,minimum:Count) | Result[Done,Refused] |
| shrink_to_fit(edit vec:Vector) | Result[Done,Refused] |
| split_off(edit vec:Vector,at:Count) | Result[Vector,Refused]; keeps original and creates suffix owner only on success |
| append(edit vec:Vector,edit donor:Vector) | Result[Done,Refused]; strict S022 wrapper over private checked append_impl |

These definitions retain their exact checked Core contracts, Source nominal/
finalizer origins, both-exit maps and existing acquisition/edit/take/error rules.
Private append_impl uses S021's two-buffer binding; public append uses S022's
strict Source forwarding exception. Other members use their existing explicit
word bindings. S-LIBRARY-024 separately adds len through one call-scoped resource
view; S023 alone adds no length/capacity, indexing, general Source borrow,
generic/owned-element or native owner-entry API. Source library owner contracts
do not become public native owner entries.

The [packet](../../surface/tests/stdlib/vector/README.md),
[ten independent histories](../../surface/tests/stdlib/vector/CASES.json) and
[qualification](../../surface/tests/stdlib/vector/QUALIFIED.md) distinguish full module/API binding admission
from the init/push/pop/release/split_off application runtime. Reserve, append and
shrink members receive only Source binding credit in this cohort; previous
append observations retain their own pins. The original observer asserts
nondecreasing realloc sizes and remains unchanged. The separate
[shrink qualification](../../surface/tests/stdlib/vector-shrink/QUALIFIED.md) adds
eight independent contraction/refusal/no-op/floor/growth/raw-trap histories,
using a contraction-aware observer rather than changing that callback. It credits
shrink_to/shrink_to_fit and their init/push/pop/release paths under both call
modes, O0/O2 and O1 AddressSanitizer/UndefinedBehaviorSanitizer. Actual raw words,
completed resize events and zero live blocks are finite observations, not new
Source capacity/length APIs or finalizer-order/backing-address proofs. The original
ten split histories and their pins remain separate. A UINT64_MAX index case does not prove
arbitrary full-word element roundtrips or allocator-size exhaustion. Repeated
Reference/native mode repetitions add no independent histories to either
cohort. No grammar, type shape, compiler, Model, lowerer, Core IR, ABI, schema,
provider-grant, performance, size, token or theorem change follows.

<a id="s-library-022"></a>
**S-LIBRARY-022 - Strict checked retained-pair Source forwarders.** An ordinary
Source wrapper MAY forward a checked S021 pair only when its typed body is exactly
one return of one direct procedure call. It MUST declare two explicit edit
ordinary finalizable resource formals and the identical singleton numeric-domain
Result contract of its target. Both declared and inferred SOURCE effect sets
MUST be empty; this does not imply read-only Core behavior or absence of edit
mutation. No binds, assignments, branches, constructors, arithmetic, acquisition,
cleanup, retries, scalar extras or other body statements enter this exception.

Certification MUST use the actual checked CallInfo procedure/type and origins:
arguments are the two distinct original formal tokens, each with the exact target
Source nominal type. Spellings, shared carriers and copied/shadowed names do not
supply authority. A formal permutation is allowed only when target types admit
that order. A seeded reverse work list admits wrapper chains reaching an actual
typed private S021 provider already prepared against its checked Core Catalog.
Each candidate edge is processed once (O(V+E) for this derivation); no compile-time
performance guarantee follows. Prototypes and unseeded cycles gain no authority;
existing call-cycle/depth checks also remain. The scalar/resource-free early
return remains unchanged.

Only a derived wrapper skips the ordinary two-owner Source-body cap. At its exact
immediate target AND source call site, the existing pair guard MAY use live
retained duties only when their identities equal the captured original formal
origins. At every external/other call site, both actuals still must be distinct
locally owned ordinary named duties, not Source retained formals or staged
operands. No duty is removed or reordered. These facts are trusted internal typed
route metadata, not an unforgeable capability or a caller-supplied bypass set;
raw compiler integrations must supply authentic checked data and provider order.

The existing imported export shorthand retains its meaning. The defining module
may expose a public explicit wrapper around its private provider, and a downstream
`pub append = bag.append();` expands through its immediate wrapper target with
distinct generated formal origins. Public contracts still require public resource/
domain closure. Provider authority remains in its defining module; public Source
owner wrappers are not native owner entries and retain S_ENTRY at that boundary.
No Provider/Pipeline/Model/lowerer/Core/ABI/grammar/schema or new grant changes.

The [packet](../../surface/tests/collections/retained-forwarders/PROPOSAL.md),
[exact reused cases](../../surface/tests/collections/retained-forwarders/CASE-REF.json),
[refusals](../../surface/tests/collections/retained-forwarders/FENCES.json) and
[qualification](../../surface/tests/collections/retained-forwarders/QUALIFIED.md) distinguish direct, wrapper and alias routes.
All ten literal histories are reused unchanged from S021, not new independent
behavioral cases. Existing single-owner/default and non-forwarding body gates
remain. No public owning ABI, arbitrary retained-borrow calls, owner-result/take
transition, foreign-disjointness proof, new scope/count/loan profile or native
theorem/performance/size/token result follows.

<a id="s-library-021"></a>
**S-LIBRARY-021 - Two retained word-collection calls.** A private explicit Core
provider prototype MAY declare exactly two edit parameters, each an ordinary
synchronous finalizable Source resource. Its result MUST be Result of two scalar
numeric domains each containing exactly one value, allowing existing singleton
reconstruction. Nonempty Source effects are not admitted. This is Source header
eligibility only; ordinary Source-body helpers retain their cap except for
S-LIBRARY-022's strict typed forwarding sites. All other one-owner mappings
retain their existing behavior.

Binding MUST use the actual checked Catalog procedure and explicit instantiation.
The physical frame MUST contain exactly two incoming word-buffer formals, both
present on success and refusal, with no loan dependencies, scalar extras,
additional outputs or other carriers. Each Source formal MUST map one-to-one by
exact checked name AND physical carrier; matching a carrier alone is ambiguous
here. Reversed Source formal order retains ordinary actual evaluation and maps
to the checked physical order. Existing unique-carrier single-owner binding is
unchanged. The checked `vector_append<word>` frame is the first collection use;
the operation name itself is not an unchecked compiler special case.

After normal checked provider binding, the ownership walk MUST resolve each bare
named actual through current bindings to a live distinct local Duty identity.
Both duties MUST have the exact Source nominal type and ordinary finalizer, be
locally owned rather than retained incoming Source duties, and have no staged
operand custody. Duplicate identities and rebinding aliases do not qualify.
Core both-exit retention is distinct from Source Duty.retained: borrowed incoming
edit/view formals are excluded as pair actuals except at S-LIBRARY-022's exact
certified forwarding site. Ordinary
local keep/replace policy remains as previously admitted. No duty is removed or
reordered by the edit call; content changes follow the actual checked operation,
not an implied read-only or rollback promise.

The eligibility/context marker is trusted internal pipeline data after successful
provider preparation, not a caller-supplied public permission or unforgeable
certificate. Each exact Source nominal/finalizer and actual producer mapping
remains authoritative. Distinct logical duties do not independently prove foreign
backing-memory disjointness, and shared physical carriers imply no Source nominal
equality. Existing cleanup links retain reverse acquisition order on ordinary
and raw trap paths. Existing take semantics and single-owner transitions remain.

The [proposal](../../surface/tests/collections/retained-pair/PROPOSAL.md),
[checked frames](../../surface/tests/collections/retained-pair/CHECKED-FRAMES.json),
[manual cases](../../surface/tests/collections/retained-pair/CASES.json),
[refusals](../../surface/tests/collections/retained-pair/FENCES.json) and
[qualification](../../surface/tests/collections/retained-pair/QUALIFIED.md) distinguish binding/query admission from
actual collection results and cleanup. S-LIBRARY-022 separately permits only
strict certified Source forwarders. No public owner ABI, arbitrary two-incoming-
owner Source body, owner result, take transition, general loan/anchored/host/pending
carrier, owned-element transport, new scope/count permission, lowerer, Core IR,
grammar, schema, ABI or provider grant is added. Finite collection observations
establish no native theorem, performance, size, token or database parity result.

<a id="s-library-020"></a>
**S-LIBRARY-020 - Direct checked byte stores.** The normal development profile
MAY assign `input[index] = value;` through an exact incoming builtin
`edit input:Bytes` binding. Existing whole-root/helper/window authority still
applies. Readonly Bytes, Words, nominal names, host carriers and raw/internal
profiles MUST NOT gain write authority. This implements only the indexed-byte
subset of the candidate indexed-place assignment grammar.

Evaluate the index exactly once, snapshot it and check its independently
determined numeric domain; then evaluate, snapshot and check the RHS exactly
once. Only after both evaluations attempt the store. A direct unsigned-word
position literal is contextual. A direct RHS integer has fixed byte destination
context and MUST lie in 0..255; neither literal establishes a nominal numeric
default. Other index/value expressions MUST have independently determined
numeric domains. A wider declared RHS domain is permitted: its actual value
must still fit a byte when the store executes. Bool and compound values reject.

Lower to existing `bytes.store`, directing failure to the modeled Source trap.
An out-of-bounds index or value above 255 writes no destination byte. Previously
completed index/RHS/helper writes remain visible; an earlier index-expression
trap prevents RHS execution. No truncation, clamping, rollback, output publication
on trap or descriptor escape is permitted. Explicit provider Result refusal
remains a separate recoverable policy. A prior scalar read remains a snapshot.

The [frozen store contract](../tests/libraries/byte-stores/CONTRACT.md) and
26 independent histories cover order, once-only effects, bounds, width, windows,
partial fills and output sentinels. Core source, grammar, ABI and reviewed lock
remain unchanged. General mutable traversal, native refinement and token/size
claims remain outside this bounded rule.

<a id="s-library-002"></a>
**S-LIBRARY-002 - Explicit private Core instances.** A private, explicitly typed
prototype MAY select a public procedure in the supplied checked provider:

```vive
resource Numbers using release;
acquire(cap:Count) -> Result[Numbers,Refused] = vector_init[word];
push(edit numbers:Numbers, item:Item) -> Result[Done,Refused] = vector_push[word];
pop(edit numbers:Numbers) -> Result[Item,Empty] = vector_pop[word];
release(take numbers:Numbers) -> Result[Done,Done] = vector_drop[word];
```

The domains in this excerpt must be declared; [the complete client](https://github.com/vive-code-lang/vive/blob/50d3a459cd11cf65a49d6e76bdda22db9c6a9303/surface/tests/collections/direct/candidate.surface.vive)
does so. The target is a Core procedure name, not a Surface call or static
forwarder. Every declared Core type parameter MUST receive an explicit `word`
argument; a nongeneric target omits brackets. Empty brackets, missing or extra
arguments, other types, inaccessible procedures, key/order constraints and the
reserved generated name `surface_export` reject. Public scalar-only prototypes
and inferred signatures remain unsupported. S-MODULE-005 separately permits
explicit resource-operation prototypes in their resource's defining module. This selects closed boundary instances, not
Surface polymorphism or a numeric default.

For an owning call, the selected resource finalizer MUST uniquely determine
`buffer<word>` or an opaque, unanchored ordinary nominal whose arguments are
all words. It MUST consume its sole live input owner on both ordinary exits.
Initially vacant scalar results retain S-LIBRARY-001's result-slot and singleton
rules. Exposed, borrowed, paired, slice-attached and host-owned representations
reject; opacity alone is insufficient. Declaration order MUST NOT affect this
mapping. Every operation on this resource MUST use an explicit target with that
same closed owner type and the declared acquisition/edit/take occupancy.
An absent or mismatched finalizer mapping rejects.

The declared Surface resource identity and defining-module finalizer remain
nominal. Two resources mapped to the same Core type MUST NOT substitute for
one another. Existing acquisition, custody-join, helper, loop, ordinary cleanup,
modeled-trap and module restrictions still apply; S-MODULE-005 admits its
bounded public resource signatures. No owner crosses a
public word ABI. Explicit owner transitions and mixing an explicitly mapped
resource with implicit operations remain unsupported.

Scalar inputs still match Core's live formal names and receive distinct,
left-to-right value snapshots. Explicit instance calls MAY consume those copies
on either exit; vacant temporaries are restored before payload guards. This
rule does not widen the old implicit owner/transition retention requirement.
Ordinary word-only explicit targets follow the same result and snapshot rules.
Core refusal, Core Fault and native failure retain their existing distinct
meanings. Query projection grants no construction or foreign authority. Every
emitted client still requires ordinary Core admission and export.

The [qualified collection corpus](../tests/collections/direct/README.md#surface-qualification)
retains vector allocation histories, FIFO behavior, source/module identity,
refusals and admitted mutation controls under both call strategies and native
compilers. It is finite connector evidence, not a native-refinement theorem or
an efficiency guarantee.

**S-LIBRARY-005 - Explicit synchronous host roots.** The normal development
profile admits `view input:host Record` against the selected checked Core
provider. `host` is contextual in a type expression; an ordinary Source domain
named `Record` and `host Record` remain distinct. Public functions and private
helpers with authored parameter lists MUST declare every host parameter and its
`view` access explicitly. S-CATALOG-001 separately permits private bodyless
signatures derived from selected checked provider declarations.
Call-site host-input inference, host construction, ordinary local storage, rebinding,
returns and host payloads in outcomes are unsupported. S-LIBRARY-006 through S-LIBRARY-008 separately
admit scalar and Bool field reads. S-LIBRARY-009 covers text comparison. S-LIBRARY-010 and S-LIBRARY-011 cover internal captures.

Each host input has an explicit contract and refers to its incoming binding. A call may also supply byte or word views and resources. The argument modes, aliasing rules and required public schema of the selected host declaration still apply.

Every root and transitive host-record schema MUST carry exact checked JSON
Boolean `hostView: true`, be nongeneric, and expose its complete available public
fields. Missing, false or malformed old-tool markers MUST NOT grant authority.
Ordinary or opaque nominals do not become host records through structural
matching. Supported fields are Core word, Bool, text, host records and read-only
slices of text or host records. Field and provider declaration order are kept.
Neither `constructible` nor the host marker alone grants Source packing or
field access; S-LIBRARY-006 requires an actual incoming binding and checked schema. Metadata validation does not authenticate an arbitrary forged reply.

A private exact-name provider prototype may return a named scalar `Ok`/`Err`
outcome with an ordered payload on each exit. Host input names and exact
Core host-record kinds MUST match its checked formals. Each host formal MUST
have `valueInput: true`, remain present on entry and both ordinary exits, and
have no loan or paired-origin annotation. Other
inputs and selected outputs remain ordinary words. Payload guards apply after
the selected output is preserved, even when the Source caller discards it.
Success code zero is an ordinary value; a retained error word is captured before
publishing a named `Err`. Named tags keep declaration order.

```vive
pub domain Code = 0..2;
pub sum Reply { Err(Code), Ok(Code) }
ordering_host(view order:host Order, view index:host Index)->Reply;
pub run(view order:host Order, view index:host Index)->Reply {
  return ordering_host(order, index);
}
```

API host parameters use `{"host":"Record"}` and explicit access metadata. The
`hosts` catalogue contains the complete public transitive schema of the returned
signatures and participates in the portable fingerprint. Selected structured
context retains its needed closure; a full-source context includes every host
schema advertised by those files. Absolute paths and private provider bodies
are excluded. Provider-bound edit revisions separately cover source closure
and provider identity, including interface-equivalent retargeting.

Both callable emission strategies preserve host roots in typed Core `val`
slots and forward them without scalar initialization, copying or destruction.
Even unused roots require the provider schema import. The first target handoff
is `emit-core-export` followed by actual Core checking and `nativeC bind-rust`.
Standalone emission/execution/build and grouped C export reject before product
publication. Core's independent C host profiles are unchanged. Core checking,
selected backend admission and real execution remain separate requirements;
Source checking does not establish getter purity, snapshot stability, native
correctness or a performance/token-efficiency result.

**S-LIBRARY-006 - Checked one-hop host scalar reads.** An explicit incoming
`view row:host Row` may project an immediate public Core word or Bool field from
its checked S-LIBRARY-005 schema. A word projection MUST be the immediate operand
of an explicit numeric domain conversion, as in `Count(row.value)`. The compiler
checks the complete domain interval at the read site. A raw host word supplies no
Source default, inferred range or length contract. A Bool projection, as in
`row.ready`, has exact Bool type and follows existing Bool conversion rules.

```vive
pub domain Count = 2..17;
pub domain Total = 0..63;
pub read(view row:host Row)->Total {
  value := Count(row.value);
  if row.ready { return Total(value) + 1; }
  return Total(value);
}
```

Resolution MUST use the actual incoming binding, nominal host identity and fresh
checked complete public schema. Source spelling or structural resemblance MUST
NOT grant authority. Bare numeric projections, arithmetic before conversion,
unknown/nonleaf terminal members, host aliases/storage,
mutation remains unsupported. S-LIBRARY-007 admits nested paths; S-LIBRARY-008 separately adds bounded indexed
paths. Ordinary
copyable Source records keep their separate rules.

Both callable strategies emit existing Core `field` reads. Numeric reads are
followed by explicit interval guards. Bool reads use a typed temporary,
`bool-word` and immediate temporary clearing; they are not scalar-initialized.
A skipped Source branch performs no field read. Repeated authored reads remain
separate checked reads; prior domain admission does not guard a later read.
Where the existing Rust Host mapping invokes callbacks, their order and effects
remain observable. Neither a checked schema nor a read-only view implies getter
purity or stable values. Callback counts are distinct from physical machine
loads. Whole-root lifetime, helper forwarding, API closure and target restrictions
remain those of S-LIBRARY-005.

The existing `nativeC bind-rust` host entry returns a by-value status/result
carrier. A failed entry has no Source result; the observed inactive zero word
is not a published payload. The independent
[host-field corpus](../tests/host-fields/README.md) separates static Reference
values, safe Rust results and actual raw carriers from native-only dynamic
callback histories. This adds no Core instruction/ABI, general host projection,
native-refinement proof or efficiency guarantee.

**S-LIBRARY-007 - Checked nested host scalar paths.** A finite path rooted in
an explicit incoming host binding may traverse checked host-record fields to a
word or Bool leaf: `Count(row.primary.value)` or `row.primary.ready`. Every
intermediate MUST have exact nominal host-record type in the complete checked
schema closure. A scalar in intermediate position is a type error. Word leaves
retain the immediate explicit-domain conversion and full interval guards from
S-LIBRARY-006; Bool leaves retain exact Bool. Host-record intermediates are not ordinary
Source values and MUST NOT be stored, returned, rebound, packed or passed as
helper actuals. S-LIBRARY-010 separately admits bounded internal capture bindings. The whole-root call rule remains unchanged.

```vive
pub domain Count = 2..17;
pub domain Wide = 0..63;
pub read(view row:host Root)->Wide {
  first := Count(row.primary.value);
  if row.primary.ready { return Wide(first) + 1; }
  return Wide(first);
}
```

Each occurrence evaluates its entire path root to leaf at that occurrence's
Source evaluation point. Repeated paths MUST NOT imply a cached child, stable
snapshot or pure getter. A completed first numeric guard precedes every callback
of the next Source expression. Skipped branches perform no path read. Scalar
locals keep ordinary snapshots even when a later Host callback returns a different
value or child reference.

Lowering uses a fresh, vacant Core local of the exact host-record type for each
intermediate. After reading the leaf, it clears a Bool temporary if present, then
clears all intermediate handles in reverse order BEFORE numeric guards can trap.
The incoming root remains live; clearing a local handle does not destroy host
backing. Existing Core admission and Rust call-scoped child-reference signatures
retain their distinct responsibilities and trust boundaries.

Check each projected field and the selected conversion. Count the finite spine before allocating its descriptor or temporary
slots. Complete recursive borrowed
schemas may authorize finite paths; do not impose by-value record acyclicity or
recursively expand a layout. Missing transitive authority still rejects. The
recursive-schema controls are Source-only and establish no cyclic native input.

S-LIBRARY-008 separately admits bounded slice lengths and indexed scalar leaves.
A selection cannot publish an intermediate host value, return an escaping child or grant mutation. No Core operation, ABI, general lifetime/native theorem,
physical-load or performance/token-efficiency guarantee is added. The
[independent path corpus](../tests/host-fields/paths/README.md) separates explicitly
reused one-hop histories, additive asymmetric/deep cases and native-only callback
traces; both lowering strategies pass actual Core/Reference/native checks.

<a id="s-library-008"></a>

**S-LIBRARY-008 - Checked host slice scalar paths.** An incoming-root path may
observe the length of a checked host slice or index successive slices of exact
host-record elements before ending at a word, Bool or slice-length leaf:

```vive
Length(order.conditions.len)
order.conditions[position(n)].desc
Length(order.conditions[position(n)].fields.len)
Item(store.rows[position(n)].value)
```

The pseudo-member `len` applies only to a checked host-slice kind, including a
slice of strings without reading its elements. On a host record, `len` remains
ordinary exact schema lookup. Every record edge and indexed element MUST retain
its exact public nominal schema authority. Intermediate elements/slices MUST NOT
become ordinary Source values/locals, results or helper actuals. S-LIBRARY-010
separately admits leading field-only internal capture bindings. A single host path may index several host-record slices. The borrowed descriptor cannot escape or grant mutation.
S-LIBRARY-009 separately admits terminal text reads only within direct equality
comparisons; ordinary scalar text-element extraction remains unsupported.

Word and length leaves MUST be immediately converted to an explicit numeric
domain and pass its full interval guards. Bool leaves retain exact Bool.
A nonliteral index MUST have a determined numeric domain; indexing MUST NOT
invent a default or infer an unannotated input's domain. Bool is a type error;
an unresolved index is an inference error. A plain unsigned literal (including
grouping) in `0..18446744073709551615` is a contextual physical position, matching
the existing normal Bytes operand policy. A larger literal rejects S_CONSTANT.
This is not a stored Source type, full-word arithmetic or permission for a
compound untyped expression. Existing Bytes half-open windows retain their
postfix boundary and admission rules.

Evaluation proceeds through receiver field callbacks to the selected slice,
then evaluates and snapshots the index exactly once, then performs checked get.
An index-expression trap MUST clear the live receiver prefix before continuing
to the enclosing trap. Get refusal MUST clear that prefix while leaving the
selected destination vacant, then take the modeled Source trap; it MUST NOT
publish an ordinary successful fallback. On success, all Bool/record/slice
handles clear in reverse order BEFORE a terminal domain guard can trap. Nested
expression cleanup retains its own obligations before enclosing prefix cleanup.
Skipped branches perform no path read. Separate occurrences reevaluate complete
paths; no cached receiver, getter purity or stable backing value is inferred.

 Core typed field/get/len/clear
operations, original-object Rust slice references and the public by-value host
entry retain their distinct admission and trust boundaries. A failed host entry
has no Source payload. Provider backing validity and native correspondence are
not established by Source metadata checking.

The [independent slice gate](../tests/host-fields/slices/README.md) separates
static Reference/native, reused callback controls and Source-only literal/loop
examples. Its handwritten Core control uses disclosed path accessors; it is not
a direct typed-host cost control. The existing-parser reserved-local correction,
initial import-layout failure and Root test header correction remain explicit.
No Core instruction/ABI, general traversal, native theorem, deployment/performance
win or minimum whole-agent token-efficiency claim follows.

**S-LIBRARY-009 - Direct checked host text comparison.** Existing `==` and
`!=` may compare two direct incoming-root paths ending in checked host text.
Each operand may contain several host-record slice indices and an optional
terminal text-element index. Ordinary scalar paths retain S-LIBRARY-008's
text-extraction rules.

```vive
pub domain N = 0..63;
pub same(view order:host Order,view index:host Index,i:N,j:N)->Bool {
  return order.conditions[i].fields[0] == index.fields[j].name;
}
```

Every root, field and element MUST retain exact checked public schema authority.
Both operands MUST be text paths; mixing text with a word or Bool is a type error.
This admits no public Text type, Source string literal, stored/returned text,
alias, helper actual, ordered comparison, mutation or escaping view. Existing literal and numeric index rules apply.

Comparison is exact byte equality of valid UTF-8, including empty strings and
embedded NUL. It performs no normalization, locale or case folding. Unequal text
is an ordinary Bool false (`0`); it MUST NOT become a modeled trap. `!=` inverts
the comparison result while retaining identical operand evaluation and failures.

Evaluate the entire left path before the right. Each path reads its receiver
before evaluating each index. Retain the complete left typed prefix/leaf while
evaluating the right; an index trap or failed get on the right MUST clear the
combined live prefix, excluding any still-vacant destination, before taking the
enclosing Source trap. Success and unequal branches choose a private bit, join,
and reverse-clear all text/record/slice handles BEFORE publishing the Bool.
Ordinary host failure has no Source result, distinct from returned false.

Shape selection MUST NOT speculatively evaluate or mutate index syntax. Validate
each authored index occurrence once after selecting text or ordinary scalar
rules. Identical path spelling supplies no purity, identity-fold or cache fact:
two calls may return different valid, stable backing strings. Existing Core
`field`, checked `get` and `str-eq` plus Rust call-scoped references provide the
boundary; provider backing validity and native correspondence remain trusted.

The [independent text gate](../tests/host-fields/text/README.md) separates static
UTF-8/Reference behavior from native callback histories, including same-path
alpha/beta reads. The [JSON transport counterexample](../tests/host-fields/text/JSON-TRANSPORT.md)
is a separate pinned-tool input-route issue; direct UTF-8 tapes preserve the
frozen bytes without a Core change. This rule changes no parser, Core source,
ABI, visibility or public numeric default and establishes no general text/native
proof, cached-slice/full ordering equivalence or minimum whole-agent cost result.

**S-LIBRARY-010 - Leading function-scoped host field capture.** A function's
outer block may start with declarations of the form `view name := field_path;`.
They MUST form a leading prefix before any ordinary statement. Each initializer
MUST start from an actual explicit incoming read-only host root and contain one
or more checked host-record field steps, ending in an exact host record or host
slice (including slice.str). Parentheses do not change that expression. These
field operations have no modeled refusal; native callback exceptions remain
outside this rule. S-LIBRARY-011 separately extends this field-only profile with checked record indices and partial-initialization cleanup. No annotation, bare-name copy,
call/computed initializer,
capture-from-capture or scalar/Bool/text capture is admitted in this profile.

```vive
pub domain Count = 0..63;
pub count(view store:host Store)->Count {
  view rows := store.rows;
  return Count(rows.len);
}
```

The internal captured-handle kind MUST remain distinct from incoming HostType and
ordinary copyable values. It retains exact record/slice shape and incoming-root
schema provenance, but grants no public type, construction, copying, assignment,
helper actual, return, packing or escape. Captures may only root the existing
checked field/length/index/scalar/direct-text paths. Their public signature stays
unchanged; internal context displays the descriptor without inventing public API.
Duplicate/shadow/unreachable-statement rules remain in force. Nested/interleaved
capture declarations, resources and builtin Bytes/Words mixtures remain excluded.

Evaluate initializers once in declaration order and retain each selected descriptor
until this function returns or traps. Clear intermediate initializer handles after
the final handle is selected. Capturing does not copy backing data, freeze leaf
getter results or make future Root callbacks pure: a later uncaptured getter may
select other valid backing while the capture retains its original selection.
UTF-8 validity, domain guards and path bounds still apply.

Captured slots MUST be typed host locals, initially vacant, without numeric
initialization. Expression cleanup MUST NOT clear its persistent capture root.
After the nonrefusing leading prefix, modeled traps clear all this function's
captures in reverse declaration order before the enclosing failure continuation.
Normal return evaluates/guards the scalar or copyable result first, then clears
its own captures LIFO before returning. A trap during that evaluation uses the
same cleanup. Root inputs and backing remain retained.

Outer captures survive loop zero/back/break/continue edges. Inline normal callee
return clears only callee captures and restores the caller continuation; a callee
trap settles its captures before caller cleanup. Shared procedures retain those
boundaries through existing checked frames. Clearing a local descriptor ends its
local use, not the host backing lifetime.

The [independent capture gate](../tests/host-fields/captures/README.md) separates
Core-manual capture/lifetime/trace controls from Source accessor stable-value-only
controls. Handle clearing is checked in Core/maps/admission, not a native disposer
counter. Grouped field-chain/slice.str examples are Source-only. This adds no Core
instruction/ABI, resource default, native theorem, general lexical/indexed capture,
full ordering parity or minimum whole-agent cost claim.

**S-LIBRARY-011 - Indexed leading capture and partial initialization.** The
function-leading capture prefix may additionally select successive host-record elements
in an initializer, with checked field steps before or after that selection:

```vive
view row := store.rows[position(n)];
view names := order.conditions[position(n)].fields;
```

The borrowed receiver MUST start at an actual explicit incoming HostType. Final
kind MUST be an exact host record or host slice, including slice.str. Text element capture, capture-rooted receiver, bare copy, nested or
interleaved declaration remains unsupported. An ordinary scalar index may read
an earlier capture through existing scalar paths; this grants no borrowed-root,
helper-actual or escape authority. Validate each index once after resolving exact
schema shapes. Literal range and index domain still apply.

Receiver field callbacks run before index evaluation, calls and guards. A failed
index expression, numeric guard or get traps without an ordinary error payload.
No later initializer runs. At initializer k, only captures 1..k-1 are already
published. Failure clears current live receiver temporaries, then those earlier
captures LIFO before the enclosing failure continuation. The failed get destination
remains vacant and MUST NOT be cleared. A field after successful get has no
modeled refusal; clear unused intermediate handles after selecting the final
capture. Publish the new capture only on success.

Subsequent body traps settle the completed prefix LIFO. Normal return checks its
result before settling this function's captures. Callee initialization failure
settles its live receiver/prefix before caller failure cleanup; normal callee
return retains caller captures. Loops retain function captures. Captured slots
remain exact typed locals without numeric initialization. Existing construction,
copy/rebind, actual/return/packing/escape, mutation and resource-mixing fences
continue to apply. Capturing is descriptor selection, not a deep snapshot or
getter-purity law; original backing must remain valid for the synchronous call.
Native callback unwind and invalid backing remain outside modeled cleanup.

The [independent indexed capture gate](../tests/host-fields/captures/indexed/README.md)
separates Core-manual exact partial-initialization traces from accessor stable
values. Typed Core admission/maps carry occupancy/cleanup facts, not a native
clear counter. Earlier-capture scalar indices and trailing string-slice examples
are Source/emission-only. The original indexed-refusal fixture remains frozen:
its initializer is promoted, while later Row-as-slice misuse now refuses S_TYPE.
This adds no parser production, Core instruction/ABI, source-review lock, general
lexical/indexed-from-captured view, native theorem or minimum whole-agent result.

<a id="s-catalog-001"></a>
**S-CATALOG-001 - Private checked host projection groups.** The bounded normal
Source trial admits a private group of exact provider procedure names and an
explicit Source result contract:

```vive
domain Count = 0..4294967295;
sum CountRead { Err, Ok(Count) }
core {host_order_count,host_index_count}->CountRead;
```

`core` is contextual only when followed by `{` at declaration position. Existing
functions or domains named `core` and explicit `= core` targets keep their
meaning. The list MUST be nonempty and contain bare names. Qualified members,
aliases, wildcards, generic selection and `pub` groups are unsupported. Each
member reserves its ordinary declaration name, including against later
declarations and other groups; the marker adds no declaration named `core`.

Each member MUST select exactly one nongeneric public procedure from the fresh
checked provider. Its complete formal list MUST contain exactly two distinct
names: one incoming host-record and one initially vacant ordinary word output.
The host formal MUST have `valueInput: true` and be live on entry and both
ordinary exits. The output MUST be live only on success and MUST NOT be a value
input. Neither formal may have a loan or paired origin. Incoming scalar words,
additional roots/results, owners, writable views and generic/family procedures
are outside this profile. The host parameter name MUST be a representable,
nonreserved Source name. Exact host identity, ordered formals and the complete
transitive public `hostView: true` schema retain S-LIBRARY-005's checks.

Expansion produces an ordinary private bodyless function with the exact Core
target, its checked host parameter name/type, explicit `view` mode and the
authored result annotation. Existing Source type resolution MUST establish a
closed scalar outcome with exactly `Err` and `Ok`, nullary `Err` and one numeric
domain or Bool payload on `Ok`. Alternative declaration order still determines
the Source tag. The spelling of a procedure, outcome or domain supplies no
meaning: a word does not infer Count, a length bound, purity or a stable host
snapshot. Every produced payload retains its explicit domain/Bool guard even
when discarded. Ordinary errors and Surface traps keep their existing distinct
control and publication rules.

Parsing records raw member/result syntax without querying Core. Every check
MUST expand afresh from the currently supplied checked provider before host
preflight, profile routing or signature inference. Graph checking expands every
parsed module before linking, including unused private groups in unreachable
imports; the direct/import-free preparation path performs the same expansion
after its own parse. No prior expansion or Core source-text reconstruction may
replace the current checked interface. Existing bounded declaration, graph and
compiler-work limits apply. Missing, duplicate or incompatible metadata MUST
refuse before a usable group binding is published.

Normal module linking preserves private visibility and exact Core targets while
resolving Source nominal identities. Public wrappers may call members; the group
does not publish or re-export them. Structured context identifies derived
signatures as Core bindings and preserves their member/group source origin,
without an editable synthetic body or an additional API hash. Existing public
API closure/fingerprint and provider-bound edit revisions remain authoritative;
the latter bind the complete Source graph and ordered provider source snapshot,
including private or comment-only changes.

This rule adds no Source host construction or field syntax, Core instruction,
runtime carrier, foreign grant or target support. Checked metadata is required
for binding; its shape alone does not authenticate a forged reply or prove
provider behavior. Existing call, guard and tag lowering still requires separate
Core admission and backend qualification. The [frozen packet](../tests/projection-catalog/CONTRACT.md)
at `9bdabd7ed6c9713dd8d4bb913df891afc35eacac` separates literal histories,
admission controls, synthetic malformed-metadata tests and freshness controls.
The [finite replay](../tests/projection-catalog/README.md) at matching source/Core
tools `7856338a35da40cf8fd55fe1b848b29c2759f520` passes the 13 frozen histories
in group and explicit-prototype forms: 52 Reference/104 native observations,
373 actors and 1,545 Git guards. All 56 Rust executable outputs were retired.
The two frozen public-tool histories separately pass 21 actors/125 guards at
Source `a329020d1` and actual Core build `e69828444`: provider-comment stale
edit refusal without Source changes, and unreachable imported-resource refusal.
A separate [fresh G/E/K trial](../tests/projection-catalog/accounting/README.md)
passes 115 Reference/230 native observations over 23 histories at Source
`eff5a75c2` / actual Core `22e66a487`. Qualified complete-file source counts
remain below the minimum 2× target. Broader editor/context, observed getter
traces and whole-agent gates stay open; these finite observations establish no
universal native theorem.

<a id="vc-013"></a>
### VC-013 - The selected host path must admit the values

Each segment of a host selection uses the exact public schema of its receiver. Nested indexed reads, comparisons and leading captures evaluate each receiver before its index. If a step fails, release acquired intermediate handles in reverse order. An index expression may already have transferred a duty. Unwind only the duties still live at failure. A captured host selection cannot escape. [Nested selection](../tests/host-fields/slices/two-index.vive)

**Foreign inputs.** A granted C provider can receive fixed scalars, inline arrays and public C products by value. Fresh outputs use staging pointers. Each exit publishes only its declared live values. A `noescape` provider can borrow initialized `ref<T>` and `slice<T>` inputs with C object representations as a const pointer or pointer and element count. Byte descriptors retain their pointer and byte count. The provider must respect the layout, refinements, writable extent, lifetime and non-unwinding contract. Concurrent calls additionally require `threadsafe`. A borrowed input remains live on both exits. [Object providers](../../core/tests/integration/object_providers/README.md)

**Synchronous C callbacks.** A `via` clause on a scoped foreign declaration binds a checked target. Its first argument is the receiver, a nominal value or shared reference retained on both ordinary exits. The driver must grant any editing authority the callback needs. The C ABI substitutes a typed boolean callback pointer and opaque context pointer for that first argument. The callback receives the same context first. Other arguments obey the scoped C ABI. Returning borrowed slots or transferring owned buffers through the callback is refused.

The provider can invoke a callback zero or more times synchronously on the calling thread. It must respect exclusive access and borrowed lifetimes and release the callback and context before returning. A fault prevents further calls on that context and propagates through the driver. The callback edge contributes method selections, provider grants and worker effects. There is no asynchronous lifetime or Reference model of the C provider. [Callback clients](../../core/tests/integration/foreign_callback/README.md)

In a logical declaration, `extern c threadsafe noescape` allows a concurrent worker to lend initialized bytes for the duration of the call. Both promises must be present. A callback declaration can take the form `extern c noescape walk<C>(edit state:C, data:bytes) -> sum:word = visit_lines via Visitor.line<C>`.

For Core exports, a relative provider-file argument is anchored to the process
working directory when the Source program loads. Changing the output directory
MUST preserve that target in the emitted import. This anchor retains lexical
symlink spelling and the requested Catalog identity. Absolute provider arguments
and programs without a provider keep their existing behavior.

#### Borrowing application records in framed procedures

A framed module can declare a `host` record or import its declaration. The fields describe what a procedure can read. For example, these declarations let a procedure inspect a group of rows and call a helper on a row's embedded detail.

```vive
host Detail amount:word ready:bool
host Row label:str detail:Detail visits:word
host Group rows:slice.Row

fn checked_amount(val detail:Detail) -> amount:word ! amount
  amount = detail.amount
  guard detail.ready
```

In an importing procedure, `row = group.rows[index]` infers a borrowed `Row`. An index outside `group.rows.len` takes the current refusal continuation. `row.label == needle` compares the full byte strings, including embedded zero bytes. `amount = checked_amount(row.detail)?` passes the borrowed detail to the helper. The helper publishes `amount` on both exits, with `ready` selecting the exit. Each member read, length and checked index lowers to its corresponding Core operation. [Declarations](../../core/tests/integration/checked_optimizer/member_fields.vive) · [Importing procedure](../../core/tests/integration/checked_optimizer/members.vive)

An application can supply the C member paths at export time. A root argument is borrowed for the call. If a provider might replace the rows, Core treats a previously projected `row` as expired on both exits. Read `group.rows[index]` again to observe the current rows and check their new length. A binding can explicitly promise that a particular provider preserves its mapped storage. The native interface report relates the checked source to the emitted workers and their C declarations. [C mappings and lifetime rules](../../core/spec/SPEC.md#mapped-c-records) · [Native export metadata](../../core/spec/SPEC.md#native-export-metadata)

#### Native wrapper and target admission

The C wrapper symbol selected after Surface emission follows Core's native
symbol-admission rules. Banked or copied-owner wrappers reject the runtime name
`vive_allocation_policy`; select another `vive_` C symbol when migrating.
This is separate from Surface's emitted Core procedure name and adds no provider
grant. Scalar word transport, checked resource custody and failure publication
remain unchanged. The bounded current connector does not gain a copied-owner
source syntax or a general owning-host ABI from this target rule.

A framed declaration such as
`private ambient scale f32.region_expr x0 * from_i32(x1)` permits the target
compiler to evaluate the arithmetic within a checked loop. The signed input
must fit its declared width. For an accumulation, write
`private ambient energy f64.region_expr ordered x0 + x1*x1` to request
iteration order for a recurrence through the expression, including one that
stores its accumulator in a byte view. The target compiler's policy determines
whether the multiplication and addition contract. Core checks the loop's
geometry before entering the native region. If it cannot establish the
required access bounds and input widths, it runs the ordinary checked worker.
[Core arithmetic policy](../../core/spec/SPEC.md#native-loop-arithmetic)

Core private native expressions additionally distinguish integer-valued
`lrint`/`llrint` results from floating values and predicates. They observe the
native rounding environment and target C integer widths; they are not checked
truncation operations. This adds no Surface scalar-0 floating family, implicit
numeric conversion, provider grant or new public word ABI.
[Core integer rounding](../../core/spec/SPEC.md#vc-013)

Core separately supports native module selection and private typed assembly
leaves under declaring-module authority. The Surface compiler supplies no
module substitutions, machine instructions or assembly trust grants. Its
ordinary Core interface and the byte-window connector keep their existing
target and provider admission obligations; Core's optional native capability
does not add Surface syntax or establish native refinement.
[Core native target and trust rules](../../core/spec/SPEC.md#vc-013)

<a id="s-export-002"></a>
**S-EXPORT-002 - Bounded pure export groups.** The development command
`emit-core-exports FILE --entry NAME ... --output-dir DIR` checks one complete
source graph and emits one to eight distinct public scalar/copyable entries,
optionally with exact normal builtin Bytes/view or Words/view inputs. It accepts
the existing inline/shared strategies and already admitted bounded modules.
Every view parameter in the graph, including unused helpers, MUST have normal
Source authority, exact builtin identity and explicit view access. Each selected entry must satisfy its host ABI.
Nominal domains named Bytes/Words stay scalar; raw/internal view experiments
grant no group authority. Existing mixed-family refusals remain in force.
By default each product uses the existing callable layout and `surface_export` Core entry;
the command does not itself run Core admission or the native compiler.

The optional `--bundle` flag emits the same callable layout under distinct Core
roots `bundle_entry_0`, `bundle_entry_1`, and so on in selection order. It adds
`exports.vive`, an ordinary Core module importing the indexed products, and the
relative `core_module` field to the manifest and success response. Named shared
helpers MUST remain private to their generated module under S-EXPORT-001. The
importing module is covered by the same freshness and completion rules. A
consumer may admit it and use existing Core `nativeC export-many` with explicit
root/C-symbol pairs to build one public library. Emission does not perform those
steps or grant new host capabilities. Omitting `--bundle` MUST preserve the
earlier per-entry products and manifest shape.

The destination MUST be absent, including when it is an empty directory or
symlink. Every selection and product MUST validate before reserving output.
Source bytes and logical import targets MUST still match the checked graph
before publication. Core/map files have distinct indexed names; `manifest.json`
records the entries, unchanged public APIs and opaque complete source-scope
revision. Its `core_admission` is `not-run`. A complete manifest appears only
after all products are written and the final source/retarget check succeeds.
Validation refusal MUST NOT publish a valid prefix or replace existing contents.
An abrupt process exit may leave an incomplete directory without a completed
manifest; that directory is not success and a later request refuses to overwrite
it. These rules preserve the existing Core grammar/ABI and shared host contracts.
See the [independent corpus and frozen gates](../tests/export-groups/PLAN.md).
The [readonly extension](../tests/export-groups/views/CONTRACT.md) preserves exact
ordinary per-entry Core/API/maps and existing scalar-only products. Its top-level
`profile` remains the scalar-0 artifact protocol; each `api.profile` retains the
entry's exact ABI profile. Core packaging, constant sharing and complete library
size require separate admission and measurements; this command guarantees none.

<a id="s-export-001"></a>
**S-EXPORT-001 - Named callable modules.** `emit-core-export --export-name NAME`
selects the public Core entry emitted for the selected Surface function. `NAME`
MUST match `[A-Za-z_][A-Za-z_0-9]*` and MUST NOT name a public procedure in the
supplied Core provider. Invalid names, provider collisions and use of this option
with another command reject without writing the requested output or source map.
Omitting the option preserves the existing `surface_export` source and map
bytes. An explicit name changes neither the Surface declaration nor its public
API fingerprint, argument order, result layout, guards or trap behavior.

In explicitly named shared emission, every generated non-entry helper MUST be
private to its emitted Core module. Generated helper names MUST avoid the chosen
public name and public procedures from providers imported into that emitted
unit. A supplied but unused provider does not reserve private helper names;
its public names still restrict the selected export name above. A public name
such as `surface_fn_1`
is valid; its helper receives a different name. Independently emitted modules
can therefore share private helper spellings. Core's ordinary import checker
still rejects duplicate public entries and outside access to private helpers.
The default unnamed emission retains its existing helper visibility.

```sh
./surface/vive emit-core-export surface/tests/named-exports/left.vive \
  --entry left --export-name left_entry --calls shared --output /tmp/left.vive
./surface/vive emit-core-export surface/tests/named-exports/right.vive \
  --entry right --export-name right_entry --calls shared --output /tmp/right.vive
```

An ordinary Core client may import both files and call their named entries.
`nativeC export FILE NAME C_SYMBOL` still performs the selected host admission;
the emitted Core name and C wrapper symbol are separate choices. No runtime
loader, inferred name, foreign grant or richer host ABI is introduced. Existing
provider prototype restrictions, including reserved `surface_export`, remain.
The [independent composition corpus](../tests/named-exports/README.md) covers
both lowering strategies, their mixed combinations and unchanged defaults.

A specifically granted Core foreign leaf can transfer a whole word buffer on its successful exit and preserve entry custody on refusal. Surface scalar-0 has no direct source rule for these provider imports. Its public exports keep the existing word ABI. [Core foreign-leaf rules](../../core/spec/SPEC.md#vc-013)

Core borrows word and byte slices for a synchronous native call. The Rust binding decodes the declared payload on either ordinary exit. [Core host bindings](../../core/spec/SPEC.md#vc-013)

Foreign boundaries specify scalar/layout transport, invalid representations, ownership, aliasing, retention, callback reentry, thread/suspension restrictions and unwind/trap policy. Wire codecs are separate from memory layout. There is no assumed stable Rust layout ABI and no unchecked conversion of a bit pattern into a valid resource.

A direct export uses the ABI appropriate to its selected value or logical contract. It must preserve the incoming types, borrowed backing, outcomes and validity guards. Caller separation and lifetime remain host obligations. Publishing a package does not authorize a private implementation or its foreign declarations. The package compiler can place several workers in one object while keeping public entries and grants unchanged. [Checked packages](../../core/design/packages.md)

Core exposes call-scoped records, slices and strings to Rust through the same checked native worker. Rust accessors define field projections and preserve the lifetime of each borrow. [Core host bindings](../../core/spec/SPEC.md#vc-013)

Core also offers an explicitly selected C11 struct carrier for its checked word results. Its call status is separate from any Surface Result tag and payload. A provider choosing that carrier must preserve both levels of status; scalar-0's scalar and Result exports retain their documented pointer conventions. The carrier adds no Surface spelling for borrowed host views or arbitrary aggregate results. [Core host results](../../core/bench/host-results/README.md)

In the default pointer form, a status-only Core C export returns `bool` without result pointers and spells an empty parameter list `(void)`. It keeps the same view preflight and visible-write/refusal rules. Surface direct exports retain their scalar or tag/payload words. S-LIBRARY-001 reconstructs an absent scalar Result payload only from an explicit singleton domain. Every declared named-sum field requires a real Core output word; an empty alternative has none. This adds no Unit type or host ABI elision.

A frontend can pass one incoming immutable Core `bytes` value to both joined
workers, or to two read parameters of one worker. Each read has a separate
logical capture. A writable view or an owning argument requires exclusive
access. [Checked worker example](../../core/spec/examples/worker-shared-bytes.vive)

A host adapter targeting Core can receive a fresh nominal record of words from
an authorized ordinary C provider. Its fields become available together on
success. A named external export batch checks provider signatures and public
names before emitting any C files. The Surface pure export command has its
own scalar admission rules.
[Core host interface](../../core/spec/SPEC.md#foreign-word-record-results)

The experimental `nativeOwn` tool packages the checked Core graph for explicitly granted opaque Rust values inside ordinary checked owners, receiver-rooted resident loans and synchronous incoming `&[u8]`. Its raw no-transfer status is distinct from the worker's two declared outcomes, including partial consumption on refusal. Nominal grants, target geometry, live-object validity, borrowed payload lifetimes and non-unwinding providers remain explicit obligations. A thread-neutral provider assertion and transitive Rust bounds govern thread transfer; the compiler profile alone grants none. This capability does not implement a Surface resource/owning-host connector, change scalar-0 emission or authorize mixing value universes. Its hidden typed mutable receiver may receive a bounded C access qualifier after whole-graph classification; complete inline footprints, distinct outputs, disjoint live backing and correct pointer-origin attribution remain premises. Raw entry checks and the Surface connector boundary stay unchanged. See [Core VC-013](../../core/spec/SPEC.md#vc-013) for admission and [the bounded component evidence](../../docs/spec/results/core-owning-host.json).

That owning path refuses a freestanding anchored or paired record even when its representation is disposable: the required live Core view has no owning-host representation in this profile. Query metadata and disposability do not grant export authority. The view dependencies occupy no runtime fields and change no existing word/view ABI or foreign grant. Surface must retain this dependency or reject the unavailable connector.

Rust bindings borrow shared or exclusive byte inputs. A typed slice and its attached Core position stay inside the checked worker. A borrowed word-facing binding can use internal floating arithmetic subject to Core's entry check; it does not expose a floating formal or grant an owning-host connector. [Core host admission](../../core/spec/SPEC.md#vc-013)

Core rejects C11 keywords as both foreign C symbols and granted host destructor symbols. Native emission reserves both `vv_slots_find` and `vv_slots_mask` as sparse-storage helper names, not the entire prefix. Other spellings still need ordinary foreign admission, declaring-module authority and a matching provider ABI. These checks add no Surface foreign or owning-host grant and preserve existing valid symbols and transport. [Core VC-013](../../core/spec/SPEC.md#vc-013)

That Core target adds checked Rust `Slot<T>` companions with explicit live/vacant states and both-exit occupancy recovery, alongside the existing by-value API. Invalid occupancy performs no C call or transfer; ordinary refusal may consume an input. Its private typed storage placement retains separate analysis, aliasing and address-observer/provider limits. These are host capabilities described in [Core's owning boundary](../../core/spec/SPEC.md#vc-013), not generated Surface cleanup or a proof that arbitrary Rust-value traces are preserved.

## Traversal and parallel work

<a id="vc-014"></a>
### VC-014 - Structured traversal preserves access and indices

An [ordinary serial composition](../tests/libraries/scoped-byte-traversal/source.vive)
uses a count loop and a private edit helper. Each iteration computes the
original buffer index, checks it against the input extent, and passes a
call-scoped one-byte window plus that index. A bounds refusal before the call
does not run the helper. It leaves earlier writes intact. If the helper writes
and then refuses, that write is visible; when the call returns, the window
closes and the caller can use the parent again. These are ordinary loop, call
and loan rules, not whole-range preflight or rollback.

The [eight-history replay](../tests/libraries/scoped-byte-traversal/QUALIFIED.json)
checks outcomes, retained writes and native canaries. The separate
[debugger receiver](../tests/libraries/scoped-byte-traversal/README.md#observe-callback-entries-and-returns)
observes entry and return events on retained O0 builds; final bytes alone do
not prove how many times the helper ran.

#### Candidate: structured parallel traversal

`parallel for edit item, index in values { ... }` is a candidate, not an
admitted Surface spelling. A connector would have to preserve original
logical indices and exact visitation under the selected Plan's
normal-completion conditions. Each child would get disjoint edit access;
captures would have to meet access and mobility requirements and the parent
could not use conflicting authority while the children run.

A serial threshold or refused spawn must not skip or duplicate completed
work. Allocation, cancellation and host panic retain their separate
boundaries. The [Core Plan API](../../core/spec/SPEC.md#vc-014) is the target,
not a frontend connector. The first proposed selector is tracked in
[#75](https://github.com/vive-code-lang/vive/issues/75).

```vive
module spec.traversal;
import std.slices;
domain Value = 0..1000;

pub zero(edit values: slices.Span[Value]) -> Unit !{spawn, alloc} {
    parallel for edit item, index in values {
        item = 0;
    }
}
```

Each `item` is an exclusive single-element loan, not a copied scalar. The parent regains its full span authority after traversal completion. A callback that retains `item` beyond its admitted lifetime or captures conflicting parent access must be rejected. This is a source contract for the pending Plan connector.

Core separately supports serial packed-byte maps with optional reverse source-element visitation and forward destination writes. Each element retains its declared byte order, and reverse maps require separate disjoint views. This Core form adds no Surface syntax or parallel traversal connector.

Core libraries can name a finite set of byte layouts and generate a concrete map for each selected combination. Surface scalar-0 has no byte-map declaration or automatic lowering for this family. [Core layout-family example](../../core/spec/examples/storage-layout-family.vive)

## Elaboration and admission

<a id="vc-015"></a>
### VC-015 - Surface must justify its translation

The [Lean specification](../../proofs/lean/README.md) shows how to certify a Surface module and prove a property of its selected Core entry. Each theorem identifies the source form it interprets and the assumptions on inputs and providers.

A conforming implementation performs source/lexical validation, name resolution, contract inference, ownership/effect/dependency checking, and lowering into an explicitly selected Core profile. It retains source spans and required evidence. The exact generated graph and host entry then undergo Core admission. A Core acceptance result is not by itself a proof of the meaning of the originating Surface program.

![A small token of intent crosses elaboration and admission before execution](../../assets/spec/lowering.gif)

Each advertised connector needs accepted and rejected source examples, retained generated Core, independent outputs/errors, resource outcomes and a declared proof/native boundary. A source feature with no valid implementation in the chosen target is rejected as unsupported. Hand-authored lowering fixtures are useful acceptance witnesses, not an implemented translator.

## Optimization and observable behavior

The Core typed-storage target can materialize a quoted byte string as entries of an immutable `u8` table. Each entry uses the same checked lookup as a numeric initializer. A host adapter can consume these bytes at build time. [Core literal tables](../../core/spec/SPEC.md#vc-016)

<a id="vc-016"></a>
### VC-016 - Profiles preserve semantics

Framed loops can group field stores across records when Core establishes
the required byte ranges and dependencies. The extent of a borrowed
window at a call site and the order of observable effects are part of
the check. If the source refuses partway through a record, its preceding
writes must be visible. [Core loop rules](../../core/spec/SPEC.md#vc-016)

Core byte maps can lend a read-only byte view to each synchronous mapper call. The Core boundary specifies the admitted aliasing and the written prefix on refusal. Surface S0 has no source connector for these maps. Its source, host transport and asynchronous custody rules are unchanged. [Core map semantics](../../core/spec/SPEC.md#vc-016)

Core can lower a complete checked equality loop to Rust slice equality when its bounds and continuations qualify. Partial spans keep the original read and refusal behavior. The certificate establishes the Core execution result under its premises. [Core proof and native boundary](../../core/spec/SPEC.md#vc-016)

Development, size and speed profiles must agree on values, effects, ordering obligations, failure behavior and terminal duties. Required safety evidence is established or compilation fails. Optional optimization evidence may time out; the fallback retains the relevant operation/check.

Core's returned-loan origin and local-join proofs establish modeled parent retention and coverage under their slot-table premises. They do not establish complete checker/native refinement or implement a Surface reference connector. The dependency union adds no runtime origin tag or host ABI. [Core proof boundary](../../core/spec/SPEC.md#vc-016)

Core can separately discharge a packed-store value-width test from a closed unsigned compared-word bound. This leaves address/extent admission, prior visible writes and ordinary refusal behavior intact. The reachable-reference certificate keeps its readable-operand premises and native trust limits. It changes no Surface range rule, lowering contract or host ABI. See [Core VC-016](../../core/spec/SPEC.md#vc-016).

Range/index facts, no-alias claims, initialization, storage bounds and native attributes apply to the exact subject justified by their evidence. Invalidation removes stale facts. Static ownership/scope evidence may erase when unobservable; cleanup discriminators, genuine synchronization and observable protocol state cannot be erased on that basis.

Core may represent selected private word locals by their low 32 bits and select guarded read-only counted loops on speed-optimized x86-64 GCC. These are backend choices over existing full-word source operations. Aliased read-only views remain permitted, and guard failure retains the scalar loop's completed prefix and refusal behavior. Per-step representation and iteration-order proofs remain separate from native/toolchain correctness. This adds no Surface syntax, narrow value type, host ABI, target support or connector. [Core VC-016](../../core/spec/SPEC.md#vc-016)

Core may also select a guarded bulk copy for a directional byte-scan loop when complete extents and safe overlap are established. It preserves the final loaded byte and cursor/count results; failed guards keep the scalar propagation and partial-refusal path. The local memory results and native trust boundary remain distinct. This adds no Surface syntax or connector. [Core VC-016](../../core/spec/SPEC.md#vc-016)

Core's typed-storage backend can copy proved-unchanged word inputs into a private checked fallback. Its reference-machine slot theorem does not establish native-renderer correctness or add a Surface optimization, value mode or calling convention. Surface source behavior and the current scalar connector remain unchanged.

Core proves that a certified read-only scalar input retains its complete value and occupancy at every finite reachable reference-machine visit. Its native renderer copies repeated values into separate C objects before calling internal `restrict` parameters. The slot and restoration lemmas do not prove termination or emitted-C refinement. The Surface callable ABI and source syntax stay the same. [Core VC-016](../../core/spec/SPEC.md#vc-016)

For borrowed comparisons, a separate local lemma covers result initialization and call restoration outside the two operand slots and result on either ordinary return. It does not prove the full key-lowering pass or foreign-provider behavior, nor provide a restored caller after a fault. Existing native scalar selection and Surface lowering obligations remain unchanged.

Core's fixed-byte certificate may remove a literal access's extent check after measured-length comparisons and copies establish a sufficient minimum on every incoming path. Oversized values still refuse, and earlier writes remain visible on later refusal. Unknown or invalidated facts keep the ordinary check. Its reachable-reference theorems and finite native controls remain separate from native-renderer refinement, performance claims and Surface lowering. [Core VC-016](../../core/spec/SPEC.md#vc-016)

That backend can also select a private merge/weave worker after proving clamped endpoints, owner extents and the selected stores along interpreter prefixes. Unproved sites retain checked execution, and byte-window calls clear the tracked capacity facts. This adds no Surface source construct or connector; model proofs and native differential checks remain distinct.

Core's reverse packed-byte maps check complete input elements and full destination capacity before invoking the mapper or writing. A later mapper refusal, fault or out-of-range value preserves the completed destination prefix and leaves the current element untouched. The mirrored-index theorem is an arithmetic result with explicit bounds premises; reference/native replay remains separate evidence. Surface's source forms and scalar connector are unchanged.

## Deployment and implementation limits

<a id="vc-017"></a>
### VC-017 - Runtime roots are explicit

A host can build a package's `[exports]` from C sources with
`vive package emit PACKAGE -o DIR`. The [Core export report](../../core/spec/SPEC.md#native-export-metadata)
lists the generated units and required runtime sources. C and C++ callers
include `package.h` and use the same C ABI and provider grants.

**Native projects.** A root `vive.toml` can select programs in `[bin]` and tests in `[test]`. Each entry takes no inputs. Success with no result exits zero. A single result word supplies an exit code from 0 to 255. Refusal and larger values exit 1. The host supplies arguments as bytes. A `std` dependency selects installed modules. Foreign authority still comes from the final host. [Project commands](../../core/design/packages.md) · [Formatting and serialization](../../core/std/serialization.md)

The [OS library](../../core/std/os.md) uses mobile resources for files, TCP streams and child processes. Close consumes a stream on either exit. Wait consumes a child. Refusal outputs carry platform errno. Full transfers can fail after a visible prefix. The provider and OS implement the system calls. The scheduler certificate supplies no guarantee of disk durability or network completion.

Pure kernels require no scheduler, dynamic type registry, garbage collector or networking runtime merely to use Surface syntax. Features with genuine runtime work declare their dependencies and costs. Deployment accounting includes required libraries, metadata, host runtimes and sidecars. A source-level token saving does not establish smaller or faster native artifacts.

Each target advertises supported numeric families, layouts, foreign capabilities and resource/async features. A Wasm numeric control does not imply Wasm support for all Core profiles. Unsupported target features are diagnosed before native emission. Implementation limits are documented, deterministic and distinct from language arithmetic semantics.

## Diagnostics and tooling

<a id="vc-018"></a>
### VC-018 - Errors retain the source cause

Native [debug information](../../core/design/debugging.md) maps selected instructions to their authored file and line through specialization. `--debug` retains worker frames except for explicit tail transfers. `--debug-info` permits inlining. Combined instructions can share a source site, eliminated instructions may have no address, and columns and variable types can refer to generated C. Public export names and ABI remain unchanged.

The [language server](../../editors/vive/README.md) resolves visible symbols through checked declarations. With `--project DIR` it uses the package's modules, features, selected implementations and archived contracts. Unsaved editor contents take precedence over disk. A versioned edit proposal does not write the file or buffer. An archive can supply a signature without a navigable definition.

Diagnostics identify an originating source span, rule/contract ID, relevant prior declaration/transition and a stable error category. Generated Core errors are mapped back to the Surface operation and preserved as diagnostic detail. A suggestion is not an automatic semantic change. Structured edits must preserve comments, names, visibility and the canonical source meaning.

The eventual CLI must distinguish syntax/type/admission errors, unsupported capabilities, reference limits, runtime outcomes and host failures. This edition does not assign new commands to root `./vive`; edition/CLI routing remains an implementation decision.

Use `surface/vive signature FILE` to list visible calls, or add
`--entry NAME` to inspect one. A scalar module query uses its checked
module. A framed query resolves the declaration headers and reports both
logical results and the physical frame. For a private imported name,
the diagnostic can identify the declaring file and its visibility. A
mode mismatch identifies the formal and the required argument form.
[Signature query](../README.md)

## Compilation budgets and agent cost

<a id="vc-019"></a>
### VC-019 - Checking is bounded and reproducible

Source checking is independent of cache hits and worker scheduling. Sharing decisions limit expansion during planning. They impose no source-size, import-depth or frame-width refusal. Host resources, Reference execution fuel and optional optimizer budgets remain finite.

Surface targets at least 2x token efficiency versus idiomatic direct Core authoring: matched-source and whole-task token ratios at most 0.50 are the minimum gate, with continued improvement beyond it. Both ratios remain unmeasured. [TOKENS.md](../TOKENS.md) requires matched semantics, independent success, setup/API/schema/tool/repair/failure accounting, failure-inclusive cost per accepted task and compiler/runtime guardrails. Character count and expanded generated Core are not substitutes for that study.

## Compatibility and editions

<a id="vc-020"></a>
### VC-020 - Both layers evolve under one contract

Follow the [CPU compatibility policy](../../docs/spec/CPU.md) for source upgrades, native headers, archives and persistent data. Source edition, build target and native ABI are separate compatibility choices.

This specification, its Core companion and the shared compatibility manifest form one reviewed edition. A change to meaning, outcomes, access, custody, ABI, admission or supported lowering updates both sides in the same logical change. A change affecting one side only records why the companion contract remains compatible. No implementation may claim an unavailable connector on the strength of matching document versions.

Stable rule IDs are retained or explicitly superseded. Breaking changes require an edition/contract revision, migration notes and updated positive/rejection fixtures. Generated HTML is rebuilt from Markdown; it is not edited independently. Relevant Core interface source changes require review of the source lock. See the [maintenance commands and change policy](../../docs/spec/README.md).

<!-- compatibility:start -->
| Contract | Surface | Core target / current boundary | Connector |
| --- | --- | --- | --- |
| [VC-001](../../core/spec/SPEC.md#vc-001) - Meaning and representation | Integers, domains, floats and packed lanes | Typed scalar operations preserve signedness, bounds and the selected overflow policy. | checked procedures |
| [VC-002](../../core/spec/SPEC.md#vc-002) - Evaluation and control | Branches, loops and recursive calls | Each edge must satisfy its destination frame. Recursion need not terminate. | checked procedures |
| [VC-003](../../core/spec/SPEC.md#vc-003) - Every outcome has a contract | Products, alternatives and refusal | Calls and matches track the type and live places on each exit. | checked procedures |
| [VC-004](../../core/spec/SPEC.md#vc-004) - Custody survives every path | Explicit transfers and marked cleanup | Mandatory duties must be returned, transferred or settled on every path. | checked procedures |
| [VC-005](../../core/spec/SPEC.md#vc-005) - Loans refer to actual backing | Projected places, anchored records and variants, and single-use destinations | Borrowing follows the actual storage. Mutable access requires separation. | checked procedures |
| [VC-006](../../core/spec/SPEC.md#vc-006) - Liveness is not validity | Typed places and host projections | Live storage can still hold an invalidated host view. Host preservation promises are trusted. | checked procedures |
| [VC-007](../../core/spec/SPEC.md#vc-007) - Values compose their duties | Generic records, variants, arrays and containers | Fields determine storage, copying, disposal and mobility permissions. An initialized cell owns its resident. Sparse field exchange preserves occupancy. | checked procedures |
| [VC-008](../../core/spec/SPEC.md#vc-008) - Scopes own child work | Joined workers, linear task results, resource policies and opt-in progress | Workers split custody, retain shared loans and rejoin. Restricted calls bound effects. Opt-in wait analysis checks modeled lock and channel progress. | checked procedures |
| [VC-009](../../core/spec/SPEC.md#vc-009) - Cancellation is a protocol | Cooperative cancellation and shared owners | A request does not imply completion. The C11 and pthread provider is trusted. | selected native adapters |
| [VC-010](../../core/spec/SPEC.md#vc-010) - Protocol safety and progress are distinct | Channels and synchronization | Ownership and endpoint protocols do not guarantee scheduling progress or freedom from deadlock. | checked procedures |
| [VC-011](../../core/spec/SPEC.md#vc-011) - Libraries declare the protocol once | Provider and resource contracts | Nominal operations belong to their declaring module. Protocol grants remain explicit. | checked procedures |
| [VC-012](../../core/spec/SPEC.md#vc-012) - Public contracts are closed | Modules, interfaces, closures and checked export promises | Specialization checks the selected implementation. Dynamic dispatch selects a closed alternative or calls through a trusted borrowed table. | checked procedures |
| [VC-013](../../core/spec/SPEC.md#vc-013) - The selected host path must admit the values | Native values, layouts and borrowed views | Each selected ABI admits its own layouts, exits and grants. Foreign code and native compilers remain trusted. | selected native adapters |
| [VC-014](../../core/spec/SPEC.md#vc-014) - Structured traversal preserves access and indices | Ordinary serial byte loops and call-scoped windows; structured parallel syntax is a candidate. | The formal traversal Plan remains a separate API. Ordinary loops do not inherit its theorem. | ordinary serial lowering; public Plan connector pending |
| [VC-015](../../core/spec/SPEC.md#vc-015) - Surface must justify its translation | Source mapping and Core admission | A lowered procedure undergoes Core checking. Native agreement is tested for specific inputs. | checked procedures |
| [VC-016](../../core/spec/SPEC.md#vc-016) - Profiles preserve semantics | Call planning and native optimization | Optimizations must preserve the checked behavior. The scheduler certificate covers only its modeled projection. | checked procedures |
| [VC-017](../../core/spec/SPEC.md#vc-017) - Runtime roots are explicit | Libraries, programs and tests | The final host selects exports, providers and runtime dependencies. | selected native adapters |
| [VC-018](../../core/spec/SPEC.md#vc-018) - Errors retain the source cause | Checked queries, editor and debug information | An authored location can correspond to several optimized instructions or none. | selected native adapters |
| [VC-019](../../core/spec/SPEC.md#vc-019) - Checking is bounded and reproducible | Specialization and incremental builds | Sharing thresholds guide code generation. Host resources and Reference fuel remain finite. | checked procedures |
| [VC-020](../../core/spec/SPEC.md#vc-020) - Both layers evolve under one contract | Paired editions and release review | Stable rule IDs, source review and conformance evidence have separate roles. | review process |

### CPU conformance

The [release checks](../../docs/spec/CPU.md#release-checks) run these clients. The report for a particular target records the observed outcomes.

| Executable client | Shared contracts |
| --- | --- |
| [value-composition](../tests/component/test_composable_modules.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-011](#vc-011), [VC-012](#vc-012), [VC-015](#vc-015) |
| [mixed-packages](../../core/tests/integration/packages/mixed_check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-012](#vc-012), [VC-015](#vc-015) |
| [private-duty-units](../tests/component/test_operation_units.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-011](#vc-011), [VC-012](#vc-012) |
| [owned-records](../tests/component/test_owned_records.py) | [VC-003](#vc-003), [VC-004](#vc-004), [VC-007](#vc-007), [VC-012](#vc-012) |
| [private-recursive-inputs](../tests/component/test_private_call_graph.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-012](#vc-012), [VC-015](#vc-015) |
| [allocators](../../core/tests/integration/allocators/check.py) | [VC-004](#vc-004), [VC-007](#vc-007), [VC-013](#vc-013) |
| [integers](../../core/tests/integration/integers/check.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-013](#vc-013) |
| [objects](../../core/tests/integration/objects/check.py) | [VC-001](#vc-001), [VC-005](#vc-005), [VC-007](#vc-007), [VC-013](#vc-013) |
| [object-views](../../core/tests/integration/object_views/check.py) | [VC-001](#vc-001), [VC-005](#vc-005), [VC-006](#vc-006), [VC-007](#vc-007), [VC-013](#vc-013) |
| [foreign-callbacks](../../core/tests/integration/foreign_callback/check.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012), [VC-013](#vc-013) |
| [differential](../../core/tests/integration/differential/check.py) | [VC-001](#vc-001), [VC-013](#vc-013), [VC-015](#vc-015), [VC-016](#vc-016) |
| [object-providers](../../core/tests/integration/object_providers/check.py) | [VC-005](#vc-005), [VC-006](#vc-006), [VC-007](#vc-007), [VC-013](#vc-013) |
| [bfloat16](../../core/tests/integration/bfloat16/check.py) | [VC-001](#vc-001) |
| [packed-words](../../core/tests/integration/typed_lanes/check.py) | [VC-001](#vc-001), [VC-015](#vc-015), [VC-016](#vc-016) |
| [octet-loans](../../core/std/tests/byte_buffer/check.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-006](#vc-006) |
| [typed-modules](../../core/tests/integration/typed_modules/check.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012) |
| [typed-packages](../../core/tests/integration/typed_modules/packages.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012), [VC-015](#vc-015) |
| [open-interfaces](../../core/tests/integration/open_interface/check.py) | [VC-005](#vc-005), [VC-012](#vc-012), [VC-013](#vc-013) |
| [callables](../../core/tests/integration/callable/check.py) | [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012) |
| [callable-packages](../../core/tests/integration/callable/packages.py) | [VC-012](#vc-012), [VC-013](#vc-013) |
| [synchronization](../../core/std/tests/sync/check.py) | [VC-004](#vc-004), [VC-008](#vc-008), [VC-009](#vc-009), [VC-010](#vc-010), [VC-011](#vc-011) |
| [native-projects](../../core/tests/integration/packages/check.py) | [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015), [VC-016](#vc-016), [VC-017](#vc-017), [VC-019](#vc-019) |
| [editor](../../core/tests/integration/tooling/project_lsp.py) | [VC-012](#vc-012), [VC-018](#vc-018), [VC-019](#vc-019) |
| [native-debug](../../core/tests/integration/tooling/package_debug.py) | [VC-013](#vc-013), [VC-016](#vc-016), [VC-018](#vc-018) |
| [resident-helpers](../tests/component/test_anchored_iterator_gates.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012) |
| [scoped-groups](../tests/component/test_scoped_tasks.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-008](#vc-008), [VC-009](#vc-009) |
| [edit-groups](../../core/tests/integration/tooling/edits.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-012](#vc-012) |
| [proof-coverage](../../core/tests/integration/tooling/inspection.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012) |
| [package-interop](../../core/tests/integration/packages/mixed_oracle.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012) |
| [durable-receipts](../tests/component/test_durable_kv.py) | [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012), [VC-013](#vc-013) |
| [export-promises](../../core/tests/integration/packages/scoped_imports.py) | [VC-005](#vc-005), [VC-012](#vc-012) |
| [return-bounds](../../core/tests/integration/packages/returned_indices.py) | [VC-005](#vc-005), [VC-012](#vc-012) |
| [typed-holes](../../core/tests/integration/tooling/holes.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012) |
<!-- compatibility:end -->

## Resource coverage appendix

These profiles are acceptance obligations for an extensible resource system. They are not 24 implemented adapters. The catalogue is generated from the maintained [resource design](../RESOURCES.md); SSH remains included.

<!-- resources:start -->
| ID / family | Obligations and common mistakes to catch | Driver or external boundary |
| --- | --- | --- |
| RP-01 — files and buffered writers | Close each handle; distinguish flush/sync from close; handle partial writes; prevent use after close and lost dirty-state errors | Filesystem durability and exact close-failure semantics are platform/driver contracts |
| RP-02 — sockets and duplex streams | Own both directions and the descriptor; distinguish EOF, half-close and full close; preserve short-transfer state | Peer response, delivery and connection termination require observations |
| RP-03 — SSH/TLS sessions and child channels | Enforce authentication state; close channels before parent sessions; prevent copied owners and escaping leases | Real authentication, crypto and remote closure need a concrete validated adapter |
| RP-04 — HTTP requests and response bodies | Finish, consume or abort a body under the client's policy; retain upload backing until done; return connections safely | Reuse, cancellation and protocol-version behavior belong to the client adapter |
| RP-05 — database connections and pool leases | Return a lease once; prevent use after return and outstanding work escaping into a reused connection | Server disconnect/recovery and pool health checks remain runtime concerns |
| RP-06 — transactions and savepoints | Commit, rollback or transfer pending responsibility; distinguish refused from unknown commit; discharge nested scopes correctly | Durability and exactly-once outcomes require authoritative storage/reconciliation assumptions |
| RP-07 — cursors, iterators and row views | Close the cursor; reject a row view after invalidating advance/reset; preserve transaction/snapshot dependencies | Real snapshot, isolation and storage guarantees need the engine contract |
| RP-08 — mutex/RW guards and critical sections | Release ownership; enforce read/edit exclusion, thread affinity and the guard's suspension policy | General deadlock freedom and scheduler fairness need separate arguments |
| RP-09 — semaphores, quotas and reservations | Return or consume each permit once; preserve accounting on refusal, timeout and cancellation | Admission policy, fairness and external quota authority are not automatic type results |
| RP-10 — scoped tasks and result observations | Scope owns child work; join/recover linear results; reject escaping borrows and premature parent cleanup | Blocking foreign work and panic/kill behavior require explicit support |
| RP-11 — channels and actor endpoints | Check payload/custody and protocol state; close valid ends; preserve pending messages and bounded backpressure | Network delivery/supervision and general distributed liveness are separate capabilities |
| RP-12 — subprocesses and pipes | Account for process handles and pipe ends; wait/reap or transfer a supervised child; order cancel/terminate/join | Signals, descendants and uninterruptible OS work need adapter policy |
| RP-13 — callbacks, subscriptions, watchers and timers | Unregister and establish the declared callback-drain condition before releasing captured data | Queued/reentrant callbacks need accurate runtime dispatch and quiescence semantics |
| RP-14 — GPU buffers, streams and events | Keep buffers/parents live through device work; respect stream/event ordering; reject early reuse or free | Device completion, context loss and SDK behavior need target-specific validation |
| RP-15 — completion I/O, DMA and pinned buffers | Track target completion, cancellation acknowledgement, operation tag and write grant separately; reject overlapping writes | Accurate backing identity, stable addresses and correctly attributed completions are assumptions |
| RP-16 — memory mappings and shared backing | Unmap only after loans end; distinguish mapping identity from shared physical backing; preserve device/file dependencies | Foreign aliases and concurrent external mutation cannot be inferred away |
| RP-17 — arenas, pools, keys and witnesses | Reject stale generations, invalidated indices and reset with live loans; handle finite-generation exhaustion | No promise of endless finite-key reuse plus permanent stale-key rejection |
| RP-18 — temporary files/directories and staged output | Delete, publish or transfer ownership on the right outcomes; retain partially completed output policy | Crash cleanup, atomic publication and persistence require filesystem/runtime support |
| RP-19 — resource-bearing records, sums and containers | Preserve field duties, selected-arm ownership and initialized prefixes; failed growth returns custody | User-defined terminal policies and concurrent mixing need explicit admitted support |
| RP-20 — foreign handles, plugins and exported loans | Pair with the correct allocator/releaser; validate representations; reject callback/borrow escape and invalid thread/unwind use | FFI wrappers and foreign implementations remain part of the trust boundary |
| RP-21 — remote leases and distributed lock tokens | Keep lease identity/epoch, renewal and release duties; reject stale local authority where modeled; expose uncertainty | Clock/expiry, fencing and authority behavior need an external protocol contract |
| RP-22 — secret-bearing contexts and key handles | Restrict copying/export and allowed use states; apply the declared disposal/zeroization policy | Erasure across copies, hardware, OS and side channels requires separate evidence |
| RP-23 — async streams, generators and pipelines | Finish or cancel/drain the producer; retain yielded-view dependencies; return outstanding buffers/results | Non-cooperating producers and external transport require explicit termination policy |
| RP-24 — thread-affine UI/media/device contexts | Dispose on an admitted thread/context after dependents; reject invalid transfer or suspension | Framework callbacks, device shutdown and platform lifetime rules need adapters |
<!-- resources:end -->

## Recovered-feature coverage appendix

The following map preserves all 42 entries of the [feature ledger](../FEATURES.md), including its evidence and limits. A mapping into this spec does not change an item's implementation status.

<!-- features:start -->
| Preserved feature | Shared rules | Evidence/status reference |
| --- | --- | --- |
| SF-001 - Independent ownership and terminal-duty facts | [VC-004](#vc-004) | [core-model-and-subset-tests](../FEATURES.md) |
| SF-002 - Dependencies and shared-read/exclusive-edit footprints | [VC-005](#vc-005) | [core-model-and-subset-tests](../FEATURES.md) |
| SF-003 - Validity distinct from liveness | [VC-006](#vc-006) | [separate-model-proofs](../FEATURES.md) |
| SF-004 - Representation, relocation, pinning and ABI facts | [VC-001](#vc-001), [VC-013](#vc-013) | [recovered-design-and-partial-evidence](../FEATURES.md) |
| SF-005 - Transfer, sharing and suspension are separate mobility permissions | [VC-005](#vc-005), [VC-008](#vc-008), [VC-009](#vc-009) | [recovered-design-and-partial-evidence](../FEATURES.md) |
| SF-006 - Values, owners and effects on every outcome | [VC-003](#vc-003) | [core-model-and-subset-tests](../FEATURES.md) |
| SF-007 - Compositional products, selected sum arms and generic wrappers | [VC-007](#vc-007), [VC-002](#vc-002), [VC-012](#vc-012), [VC-013](#vc-013), [VC-018](#vc-018), [VC-019](#vc-019) | [recovered-design-and-partial-evidence](../FEATURES.md) |
| SF-008 - Unique ownership with explicit sharing; resource completion separate from reclamation | [VC-004](#vc-004) | [recovered-design-and-partial-evidence](../FEATURES.md) |
| SF-009 - Applied, refused and unknown results carry different responsibility | [VC-003](#vc-003) | [core-model-and-subset-tests](../FEATURES.md) |
| SF-010 - Numeric domains and arithmetic policy separate from representation | [VC-001](#vc-001) | [numeric-prototype](../FEATURES.md) |
| SF-011 - Scoped child authority and disjoint editable captures | [VC-005](#vc-005), [VC-008](#vc-008) | [core-model-and-subset-tests](../FEATURES.md) |
| SF-012 - Scope owns jobs; observations can live in ordinary scoped collections | [VC-008](#vc-008) | [lexical-groups-and-recovered-design](../FEATURES.md) |
| SF-013 - Linear task results require explicit join or recovery | [VC-008](#vc-008) | [typed-jobs-and-core-model](../FEATURES.md) |
| SF-014 - Cancellation request, acknowledgement and target quiescence are distinct | [VC-009](#vc-009) | [separate-model-proofs](../FEATURES.md) |
| SF-015 - Publication needs matching release/acquire and valid generations | [VC-010](#vc-010) | [core-and-separate-model-proofs](../FEATURES.md) |
| SF-016 - Actual backing identity differs from pointer or close-token identity | [VC-005](#vc-005) | [recovered-design-and-model-evidence](../FEATURES.md) |
| SF-017 - Prefix safety plus explicit bounded session/network progress | [VC-010](#vc-010), [VC-015](#vc-015) | [typed-waits-and-core-model](../FEATURES.md) |
| SF-018 - Admitted mutable-slice traversal with exact logical indices | [VC-014](#vc-014) | [core-model-proofs-and-subset-tests](../FEATURES.md) |
| SF-019 - Scoped Rust traversal and safe serial spawn-refusal recovery | [VC-014](#vc-014) | [experimental-emitter-and-subset-tests](../FEATURES.md) |
| SF-020 - Finite split-view source and proved serial lowering | [VC-014](#vc-014) | [core-model-and-source-evidence](../FEATURES.md) |
| SF-021 - Idle-fork elision preserves sibling work and error outcomes | [VC-016](#vc-016) | [implemented-lowering](../FEATURES.md) |
| SF-022 - Resolved procedures, explicit outcomes, frames, laws and source maps | [VC-012](#vc-012), [VC-015](#vc-015) | [core-model-and-interface-evidence](../FEATURES.md) |
| SF-023 - Required admission facts versus optional optimization evidence | [VC-016](#vc-016) | [recovered-design-and-partial-evidence](../FEATURES.md) |
| SF-024 - Dense typed IR, index evidence, replayed lowering and bounded passes | [VC-019](#vc-019) | [recovered-ancestry](../FEATURES.md) |
| SF-025 - Erase static brands/facts while retaining observable work | [VC-016](#vc-016), [VC-017](#vc-017) | [recovered-design-and-model-evidence](../FEATURES.md) |
| SF-026 - Share generic bodies only under semantic/representation compatibility | [VC-007](#vc-007), [VC-016](#vc-016) | [model-and-controlled-experiment](../FEATURES.md) |
| SF-027 - Matched useful-work, deployment and compiler-cost comparisons | [VC-017](#vc-017) | [evaluation-target](../FEATURES.md) |
| SF-028 - First Defra slices: ordering and K-means traversal | [VC-013](#vc-013), [VC-014](#vc-014) | [prototype-and-integration-evidence](../FEATURES.md) |
| SF-029 - Recursive index eligibility, scoring and order facts | [VC-013](#vc-013) | [proposed-migration](../FEATURES.md) |
| SF-030 - Host-owned pure probe controller | [VC-011](#vc-011), [VC-015](#vc-015) | [proposed-migration](../FEATURES.md) |
| SF-031 - Scan normalization, bounds and residual construction | [VC-011](#vc-011), [VC-013](#vc-013) | [proposed-migration](../FEATURES.md) |
| SF-032 - Resource-bearing pull operators and worker/transaction handoffs | [VC-011](#vc-011), [VC-017](#vc-017) | [proposed-migration-with-model-controls](../FEATURES.md) |
| SF-033 - Feature-equivalent product deployment gate | [VC-017](#vc-017) | [acceptance-target](../FEATURES.md) |
| SF-034 - Public Rust-host export for direct ordering views | [VC-013](#vc-013) | [experimental-implementation-and-integration](../FEATURES.md) |
| SF-035 - Surface connector to the admitted traversal Plan | [VC-014](#vc-014) | [joint-implementation-target](../FEATURES.md) |
| SF-036 - Source-to-Core positive and rejection examples at real call sites | [VC-015](#vc-015), [VC-018](#vc-018) | [joint-acceptance-target](../FEATURES.md) |
| SF-037 - Closed summaries contain every fact imported callers use | [VC-012](#vc-012) | [design-constraint-and-interface-controls](../FEATURES.md) |
| SF-038 - Preserve ancestry, source pins and separate proof boundaries | [VC-015](#vc-015), [VC-020](#vc-020) | [source-and-record-audit](../FEATURES.md) |
| SF-039 - Generic owned records, vectors and indexed/keyed collections | [VC-007](#vc-007) | [separate-model-and-source-native-tests](../FEATURES.md) |
| SF-040 - Parallel deterministic type/effect/resource checking | [VC-019](#vc-019) | [planned-with-synthetic-control](../FEATURES.md) |
| SF-041 - General extensible resource protocols with SSH retained | [VC-011](#vc-011) | [owner-requirement-and-partial-core-evidence](../FEATURES.md) |
| SF-042 - At least 2x token efficiency versus matched direct Core | [VC-019](#vc-019) | [owner-target-unrun](../FEATURES.md) |
<!-- features:end -->

## Conformance and open boundaries

The [release checks](../../docs/spec/CPU.md#release-checks) run the current value and typed-procedure clients. The grammar probe checks syntax independently. Reference, generated C, provider cases and application recovery are separate observations. The scalar-0 controls and the [root numeric frontend](../../docs/vive/18-domain-frontend.md) keep their own evidence.

The general traversal Plan, device and external completion models have separate entry points and assumptions. The held-out whole-agent cost comparison remains open. A CPU application run cannot establish a general native correctness theorem or complete database parity.

## Qualification notes

These observations belong to the revisions and input profiles named with each result. Historical limits and expected refusals describe those runs. Use the [typed CPU profile](#typed-cpu-programs) and the individual VC rules for this edition.

The [captured-root ordering composition](../tests/host-ordering/captured/README.md) additionally replays those
same36 stable histories using explicit leading captures:180 Reference/360 safe
native observations. Public API is unchanged; eager root selection differs from
uncaptured callbacks, and the Source adds nine tokens. This adds no rule, Core/ABI
change, whole-agent efficiency result or edition increment.

The additive [direct-field ordering composition](../tests/host-ordering/fields/README.md) replays all36
original stable histories with the existing public Reply API. It changes no
language rule or contract revision. Repeated callbacks, trap/ordinary-error and
full-word limits remain distinct; this is not full ordering/native parity or a
minimum whole-agent cost result.

Fresh matching `d5955dc88` tools/source repeat the unchanged 36 Source histories
through 72 Reference/144 native observations and qualify the independently
authored Core accessor policy on 36 original and 14 controlled histories through
50 Reference/100 native observations. [Core receipt](../../docs/research/results/host-core-comparison/summary.json) ·
[Source receipt](../../docs/research/results/host-post-scalar-source/summary.json)
Private getter tuples/callers omit scalar copy-back values; public ABI and
emitted Source Core remain unchanged. This repeats earlier Source cases rather
than adds new distinct histories. Fresh Source-controlled replay at `80275e67a` also passes its fourteen
histories through 28 Reference/56 native observations; exact source-file
accounting reports a negative Surface component diagnosis. Complete agent and
performance costs and the independent typed-host baseline remain open.

The integrated compound-input replay at `1f4112d80` uses a recorded local
incremental Core build and the reviewed 162-module import closure. Its twelve
reused histories pass 24 Reference, 48 pointer and 48 generated-value observations;
all 84 expected statuses and runner/supervisor exits match. The earlier
161-module, unknown-build-provenance pass remains a separate history. This
extends no grammar, ABI or authority beyond the already stated pure copyable
boundary. [Qualification](../tests/records/native-outcome-inputs/QUALIFIED.json).
A dangling-symlink export publication regression was separately retained and
fixed; no native-refinement or general performance claim follows.

Core now routes private resource headers through its existing declaration parser.
Its defining module may construct/open the type; importers retain opaque transfer
without private field access. Public resource behavior and word ABI remain.
This is a Core target correction, not Source owner-field syntax or a working
owned-wrapper connector. The internal product generator remains experimental;
[the SF-007 plan](../design/owned-wrappers.md) separates representation, custody
and the child's declared terminal policy.
