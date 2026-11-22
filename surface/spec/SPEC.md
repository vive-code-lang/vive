# Vive Surface specification

The source language for expressing intent, values and responsibility.

<!-- edition:start -->
> **Paired edition 0.1-draft.340 / contract 352.** Surface S0 is a candidate; scalar-0 implements a bounded subset through Core. Core C0 describes the recorded profiles. Interface source reviewed at `d0ec409937ffc2cfe3e7e001c408c73b30db6770`; broader Surface connectors remain pending.
<!-- edition:end -->

Surface raises the level of expression while preserving the work and guarantees of Core. Agents should write the algorithm and reusable boundary contracts. The compiler should reconstruct instruction labels, local slots, ordinary custody bookkeeping and supported cleanup paths.

![Surface, admission and Core execution, with separate native trust boundaries](../../assets/spec/layers.svg)

Start with [reading this specification](#reading-this-specification), the [implemented scalar profile](#implemented-scalar-development-profile) and the [complete source example](#a-complete-source-example). The remaining sections define the broader S0 candidate. Shared `VC-` rules connect it to Core; `S-` rules describe Surface details. The [qualification notes](#qualification-notes) record bounded studies and do not expand the implemented profile.

## Reading this specification

**MUST**, **MUST NOT**, **SHOULD** and **MAY** describe requirements for an implementation claiming this edition. A rule marked **candidate** has no implemented Surface conformance claim. An **implemented Core target** supplies part of a future lowering; it is not an implemented connector. Examples explain rules unless the conformance manifest separately identifies an executable test.

Stable `VC-` identifiers are shared with Core. Layer-specific `S-` identifiers name source rules. A reference links to the rule, rather than relying on its section number. Grammar defines well-formed source; typing and admission impose additional conditions. A syntactically valid program can therefore be rejected.

The language reference describes observable behavior and accepted contracts. Optimization techniques, implementation plans, research rationale and performance results live in their own documents. The [maintenance guide](../../docs/spec/README.md) defines how this pair is changed and checked.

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

The participating component MUST include eligible fully typed private headers
connected to a hole, in either direction. An explicit intermediate header can
anchor the whole chain without a physical caller; it MUST NOT hide a conflicting
caller. Formal identities are per declaration and parameter, never shared by
spelling alone. The directed component MUST be acyclic and selected names
unambiguous. Candidate edges are discovered lexically and their actual supported
statements are parsed by the existing expression parser; discovery itself is
not resolved-call proof. Adjacency reachability and cycle worklists take
O(V + E) after discovery for V captured declarations and E candidate call
occurrences. No independent hard graph cap or measured compile-speed gain is
introduced.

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

A logical module binds a C provider with an ordinary logical signature. The binding is private by default. Prefix it with `pub extern c` to let direct importers call the bound procedure. For example, `extern c parse(job) -> width size ! failure = ff_parse` takes one live word and publishes width and size on success or failure on refusal when the module declares `places: word`. An explicitly positioned vacant argument keeps its ABI position among live inputs. A failure-only result can use a named place type or the module default. The C provider must return normally. The optional `noescape`, `threadsafe`, and `transfer` contracts select the corresponding Core foreign calling convention. A host grants the declaring module authority to use these symbols. Direct calls and provider aliases use the same argument order and success and refusal places as the Core declaration.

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

A logical call in an expression can forward any one contiguous run of matching input names. In `next = read(.., width)?`, lookup binds the prefix to the caller's places in the callee's input order. The receiving logical signature supplies each forwarded place's edit or move mode. Explicit operands retain their own modes and evaluation order. The call still publishes its result and refusal payload through the enclosing expression. A standalone call with an explicit edit, move or borrow operand can use this input convention. Standalone `invoke`, `try` and explicit branch continuations forward the whole physical frame, including result places.

In an indented logical procedure, a standalone operation can separate its places by whitespace. For example, `select.eq tag mode 0 cold hot` has the same operands as `select.eq(tag, mode, 0, cold, hot)`. The same rule applies to `invoke send header .. written ?`. A selector or byte window stays attached to its place. An explicit successor stays after the last operand. Parentheses group expression arguments and empty argument lists. Static rows apply this syntax to the authored operands before substituting their values.

When an ordinary procedure signature is visible in the current module or a direct import, a statement can omit `invoke` if its operands contain a forwarded range or it names the success or refusal continuation. For example, `insert(..) else retained` uses the physical frame, and `if try insert(..)` branches on the actual call outcome. A range inside a borrowed view argument remains part of that expression. An ordinary value call uses its declared input modes and results. The explicit `invoke` form also reaches Core providers whose signatures are unavailable to the logical frontend. A bare name in a vacant formal position can introduce a local at that call. Its type comes from the visible frame, including explicitly substituted type arguments. When a generic result type is still undetermined, supply a place type or the type arguments. An anchored result names its caller’s actual root. An anonymous `_` still discards one eligible scalar result. Repeated discards each have their own storage. Core checks which results are live on success and refusal. For example, after `invoke split(input, first, second) else short`, the `short` handler can read `first` only if the callee’s refusal frame includes it. A statement such as `split(x, high, low)?` also selects its physical frame when every formal is present and at least one is a vacant destination. Its physical operands bind in declaration order, including places published on refusal. A call supplying only live inputs keeps the expression convention. Grouped or hidden physical frames can use `invoke` explicitly.

A borrow can be bound or returned as a value. In `needle = &key`, the frontend infers the reference type from the local place. In `return &visit.key`, the declared result supplies the reference type and the Core checker verifies its loan origin. A field read such as `tag = bucket.hash` reads the scalar value. Field visibility and the right to duplicate the value come from the record declaration. An explicit local reference type can supply the field type when the declaration lives in an imported module. A private record anchored to an immutable view can own several positions on that exact view alongside ordinary stored state. The checker validates each field’s origin on both construction and destructuring.

For a mutable byte view, `dst.write(at, src)?` copies bytes in ascending source order and returns the first unwritten offset. An offset past the end refuses before writing. A short destination retains the prefix that fit and takes the ordinary refusal edge. An empty source succeeds at any offset through the end of the view. Byte literals use their exact decoded bytes, including embedded zeroes.

A field sequence reads or writes consecutive packed words beginning at a byte offset. For example, `read src[at] u16le(channels) u32le(rate, average)` reads two, four and four bytes into those places. `write dst[at] u16le(channels) u32le(rate, average)` writes the same layout. The frontend evaluates the starting offset once, even when a read later replaces that place. Each field is checked before publication. A short buffer takes the current refusal continuation and retains all earlier complete fields. A read destination must be a writable word place. An unannotated local destination acquires the word type from the layout. An editable word offset, as in `read src[edit pos] u8(tag) u16be(size)`, advances by the width of each field immediately after that access succeeds. If the second field is short, the caller sees the first field and its updated cursor. A write value observes the cursor at its own field. A read destination must be distinct from the edited cursor.

An operation can supply the condition of an `if`, `while` or `until` with `try`. For example, `while try invoke map_drain_next(..)` enters the body with the returned key and value. On refusal it exits the loop with the drain in its declared state. `if try slots.has(cells, pos)` takes the occupied branch on success and the vacant branch on refusal. Each condition executes its operation once. The Core checker validates both continuations and their live places. An explicit fault keeps its ordinary unwind behavior.

A logical match over a named byte view accepts exact quoted byte strings and a final default arm. Matching includes the length and every byte, including embedded zeroes. The first equal arm executes. Empty views match `""`. The view may be mutable. A guard can test several predicates in order, as in `guard start <= end, end <= src.len else short`. The first false predicate takes the named refusal edge. Effects from earlier predicates remain observable. A failure while evaluating a predicate follows its own continuation. Word and byte matches can give several literals the same arm. For example, `2 | 5 | 6 => 1` selects one result for three color-space identifiers, and `"Blob" | "Boolean" => 1` classifies either type name. The subject is evaluated once, the first matching arm runs once, and the default occupies its own arm.

Logical procedures use checked word arithmetic by default. A file can select `arithmetic wrapping` or `arithmetic checked` for subsequent logical procedure bodies. The setting applies to unary minus, addition, subtraction, multiplication and shifts, including compound assignments. Wrapping operations use unsigned 64-bit results modulo 2⁶⁴ and take the shift count modulo 64. The explicit wrapping operator forms retain their meaning in either setting. Division by zero, byte bounds, call outcomes and ownership keep their existing checking rules. An imported procedure follows the setting in its own source file.

A frame guard tests a word predicate. `guard i < limit;` takes the procedure’s error exit when the test fails. `guard i < limit else exhausted;` sends failure to a local label. `guard i < limit -> inside, exhausted;` names both successors. In all three forms the operands are evaluated once. Checked assignment publishes its destination after the right-hand side succeeds, including when the destination occurs in the expression.

Ordinary value modules may include a physical `proc` with live word or view inputs and one fresh word on success. It uses the ordinary expression call convention. Use a frame module for all other physical signatures. A frame module may import another physical file, including a file containing ordinary Surface source. A package can bind a frame module's definitions to its shared logical interface and checks the physical entry and exit sets against that interface.

Physical declarations use Core's existing carrier types, ownership and requirement inference. Word expressions and structured control in a physical body lower to ordinary Core operations. The declared frame can carry several borrowed inputs, multiple results, or no value result. The caller still has to satisfy Core's aliasing, liveness and capability rules at each operation. Target-specific instructions and foreign calls retain their existing provider, target and trust boundaries. [VC-001](#vc-001) · [VC-006](#vc-006) · [VC-013](#vc-013)

## Implemented scalar development profile

**scalar-0** uses `./surface/vive` from the repository root. It supports declared modules, bounded value imports in S-MODULE-001/S-MODULE-002 and private resource modules in S-MODULE-003, static forwarding in S-MODULE-004 and opaque resource interfaces in S-MODULE-005, nonnegative nominal integer domains within `0..18446744073709551615`, `Bool`, explicit public contracts, monomorphic private-parameter inference, explicit bounded numeric templates and Source-only public numeric schemes under S-INFER-003, domain-directed local inference, lexical bindings/shadowing, assignment, `if`/`else`, `while`, checked serial count iteration under S-ITER-001, `break`/`continue`, returns, acyclic calls, explicit domain conversion, `+`, `-`, `*`, `/`, `%`, numeric `&`, `|`, `^`, checked `<<`/`>>`, comparisons and short-circuit boolean operations. Checked arithmetic preserves intermediate failures. Possible physical carry and nonzero high products trap before the declared result guard; proven narrow operand bounds omit only these additional checks. Numeric operation literals beyond the admitted unsigned transport are unsupported. S-NUMERIC-005 separately admits a bounded pure-scalar signed slice. S-NUMERIC-001 and S-TOOL-001 define the unsigned range and exact public tool JSON.

Calls use bounded inlining by default; recursion is unsupported. A standalone generated Core `main` binds the supplied inputs, checks domain contracts and uses Core's public executable admission. A private terminal `err` path transports a scalar trap; Surface has no recovery handler for it. The native development executable reports Core observation JSON, including `status: err` for a trap, and exits zero after a completed observation. The Surface `run` command maps this to `status: trap` and exit 1. Host transport errors, tool failures and timeouts are distinct from language traps.

Package callable discovery uses the admitted source/artifact route in
[S-TOOL-002](#s-tool-002); it projects logical contracts without native symbols
or required definition bodies.

`check` performs Surface semantic checks; with `--core-library` it also queries and checks that Core dependency, without admitting the generated client; `emit-core` emits inspectable source and optional source maps. `run` and `build` require actual Core checking/admission. Native `build` uses the existing C renderer/runtime with observation support at `-O0` or `-O2`. These artifacts include diagnostic/runtime costs and are not production footprint measurements. The development frontend is compiled with the Lean toolchain in `core/lean-toolchain`. Native programs execute the generated Core workers.

For scalar-only signatures, `emit-core-export` emits a typed-storage procedure named `surface_export` by default with runtime word parameters and one result. Copyable outcome boundaries use S-OUTCOME-006 and the result transport below. Core's `nativeC export` checks and emits the callable C entry. Its arguments follow Surface parameter order, followed by a valid, aligned, writable `uint64_t *result`. Success returns true and writes the scalar value; a trap returns false without changing the caller's result. A successful Bool false is true with result zero. The entry retains domain guards and uses no copied input buffer or result sentinel. It needs the Core runtime headers but no `runtime.c` linkage. This command emits source; native build automation and a generated Rust wrapper are not part of the command.

S-LIBRARY-003 adds one synchronous incoming read-only `Bytes` root, optional
checked Core bindings and call-local half-open windows to callable emission.
The normal Source/API/context/editor routes select the same profile; raw controls
remain separate. Its finite normal qualification passes the
[tool, host, runtime and declaration gates](../tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md). Mutable,
stored or escaping views, resource mixtures and standalone byte execution are
outside this bounded connector.

S-EXPORT-001 permits an explicit emitted entry name without changing the source API or transport. S-OWNER-007 separately admits `emit-core-unit` for a private incoming view/duty pair. S-OWNER-008 forwards a complete closed operation contract with local literal bindings. S-OWNER-009 adds bounded private continuations, S-OWNER-010 nested calls, and S-OWNER-011 checked additional incoming roles with terminal handler forwarding. None grants native owning transport.

`emit-core-export --calls shared` optionally emits each reachable function once through typed Core calls. Arguments are copied left to right into distinct slots. Helper failure propagates without publishing a result; the callable contract is unchanged. This mode bounds reachability to 128 procedures, each to 256 generated slots, and the whole program to 8,192 emitted lines. Source/expression/call-depth limits still apply. Other commands reject this option. Native compilers may inline these procedures; see the [experiment and evidence](../CALL_SHARING.md).

The bounded Result extension admits `Result[A,B]` results when both payloads are scalar contracts. `check`, `api` and `emit-core-export` support it; standalone `emit-core`, `run` and `build` reject Result entries, but scalar entries may match a Result helper. Both call strategies support scalar helpers inside payloads, direct forwarding with `return helper(args);` for identical Result contracts, exhaustive matching under S-RESULT-003, copyable Result locals under S-RESULT-004, and exact-error postfix propagation under S-RESULT-005. The callable signature has two distinct, valid, aligned, writable result pointers, in **tag, payload** order: true publishes `0,value` for `Ok(value)` or `1,error` for `Err(error)`. Both are ordinary returns. False transports a trap and leaves both caller outputs untouched. Single-scalar exports keep their existing ABI. The [independent corpora](../tests/results/README.md) exercise the actual Surface-to-Core-to-native route; this representation remains a development choice.

The named-outcome extension implements closed nominal `sum` declarations whose alternatives carry zero to three scalar payloads. It supports contextual construction, exact-contract forwarding, independent local copies, whole-value assignment and exhaustive matching under S-OUTCOME-001 through S-OUTCOME-004. Both callable strategies publish a declaration-order tag followed by enough words for the largest alternative; inactive words are zero. Scalar standalone clients may consume an outcome helper, while standalone entries with outcome inputs or results remain unsupported. Explicit public copyable inputs follow S-OUTCOME-006. Private copyable outcome parameters follow S-OUTCOME-005, with exact inference under S-INFER-002. A helper MUST NOT share an alternative name of its own outcome return type, including `Ok` or `Err` for a Result; rename such a helper. Existing scalar helper names and domain conversions keep their contextual meaning.

Signed/wider domains, general generics, inferred or unit results, recursion, general resource/concurrency constructs, general host views, traversal, Wasm and general module linking are unsupported in this profile. S-MODULE-001 and S-MODULE-002 admit bounded domain/scalar/copyable-outcome imports; S-MODULE-003 adds private resource bindings through one explicit checked Core provider, with public resource interfaces separately admitted by S-MODULE-005; imported owner transitions remain excluded. S-LIBRARY-001 separately admits an experimental explicit Core word-library binding for callable emission. S-OWNER-001 extends that path with one opaque synchronous owner, explicit ordinary finalization and generated modeled-trap cleanup. S-OWNER-002 adds immediately matched private calls that consume an owner and return one on both exits; S-OWNER-003 additionally supports a retained input on refusal. S-OWNER-004 permits one explicit retained or consumed owner in private Surface helper bodies; S-OWNER-005 permits loops whose continuing edges retain entry custody. S-OWNER-012 permits bounded failure bindings with explicit error precedence in private resource modules. S-LIBRARY-002
adds explicit private word instances with finalizer-derived buffer or opaque
nominal storage; general Surface generics remain unsupported. A checked scalar subset does not claim all S0 contracts. Bounds are implementation limits, not new source types: 64 KiB source, 8,192 lexical tokens, 32 nested blocks, 48 recursive expression-parser levels, 64 semantic expression levels, 64 private-outcome discovery passes, 12 call levels, 128 inline expansions, 256 generated slots and 8,192 generated body lines. Oversized literals also reject. The Core reference step budget and external process timeouts remain separate limits.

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
(* Surface S0: a reviewable source candidate, not a frozen production grammar. *)
program = value-program | frame-module | logical-program ;
logical-program = logical-declaration, { logical-declaration } ;
logical-declaration = "import", "proc", CORE-NAME, NEWLINE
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
import-decl = "import", path, [ "as", IDENT ], ";" ;
declaration = projection-group | [ "pub" ], ( domain-decl | alias-decl | record-decl | sum-decl | resource-decl | function | forwarding-decl | operation-body-decl | lexical-operation-decl | constant | interface-decl | implementation ) ;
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
argument = [ mode ], IDENT, [ ":", type ] ;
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
frame-declaration = [ "private" | "policy" ], ( frame-procedure | frame-import | frame-directive ) ;
frame-import = "import", ( STRING | frame-word ), [ "as", CORE-NAME ], ";" ;
frame-procedure = "proc", frame-word, [ "cold" ], "(", [ frame-formal, { ",", frame-formal } ], ")",
                  "ok", frame-arguments, "err", frame-arguments, frame-block ;
frame-formal = [ "val" ], frame-word ;
frame-directive = frame-word, frame-arguments, ( ";" | "{", { frame-word, frame-arguments, ";" }, "}" ) ;
frame-arguments = "(", [ frame-argument, { ",", frame-argument } ], ")" ;
frame-argument = frame-word | ".." | "group", frame-arguments ;
frame-word = frame-part, { frame-part } ;
frame-part = CORE-NAME | INT | STRING | FLOAT | ":" | "." | "?" | "=" | "@" | "%" | "|" | "-"
           | "->" | "+" | "*" | "/" | ".."
           | "<", frame-word, { ",", frame-word }, ">"
           | "[", frame-word, { ",", frame-word }, "]" ;
frame-block = "{", { frame-statement }, "}" ;
frame-statement = frame-local | frame-exit | frame-conditional | frame-guard | "while", expression, frame-block
                | "goto", CORE-NAME, ";" | CORE-NAME, ":" | frame-block | assignment
                | CORE-NAME, ":=", expression, ";" | frame-operation ;
frame-guard = "guard", expression-list, [ "else", CORE-NAME | "->", CORE-NAME, ",", CORE-NAME ], ";" ;
logical-procedure = [ "private" | "policy" ], "fn", frame-word, [ "cold" ],
                    ( logical-signature | logical-frame-states | ":", CORE-NAME ),
                    ( "=", logical-value, NEWLINE | NEWLINE, INDENT, logical-statements, DEDENT ) ;
logical-provider = "extern", "c", [ "noescape" | "threadsafe" | "transfer" ], frame-word,
                   ( logical-signature | ":", CORE-NAME ), "=", CORE-NAME, NEWLINE ;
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
logical-condition = expression | "try", [ "invoke" ], frame-word, frame-arguments ;
logical-line = ( [ "invoke" ], frame-word, frame-word, { frame-word }, [ frame-successors ]
                 | "expand", CORE-NAME, "(", [ family-constant, { ",", family-constant } ], ")"
                 | ( "read" | "write" ), CORE-NAME, "[", logical-field-offset, "]", logical-field-group, { logical-field-group }
                 | place, { ",", place }, "=", ( expression-list | logical-value ), [ "or", "return", [ expression-list ] ]
                 | CORE-NAME, "=", CORE-NAME, "=", { CORE-NAME, "=" }, expression
                 | place, binary-op, "=", expression
                 | [ "invoke" ], frame-word, frame-arguments, [ frame-successors | "either" | "or", "retry" ]
                 | "guard", expression-list, [ frame-successors ]
                 | "if", logical-condition, ( "return" | "fail" ), [ expression-list ]
                 | "return", [ expression-list ] | "fail", [ expression-list ]
                 | "on", "fail", ( "return", [ expression-list ] | "goto", CORE-NAME )
                 | ( "drop" | "clear" ), CORE-NAME, { ",", CORE-NAME }
                 | "until", logical-condition | "goto", CORE-NAME | CORE-NAME, ":" | logical-value ), NEWLINE ;
logical-control = ( "with", ( "edit" | "move" ), CORE-NAME, [ "as", logical-field-bindings ]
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
frame-conditional = "if", expression, frame-block, [ "else", ( frame-block | frame-conditional ) ] ;
frame-exit = "return", ( "ok" | "err" ), [ "(", [ frame-output, { ",", frame-output } ], ")" ], ";" ;
frame-output = [ CORE-NAME, "=" ], ( expression | "move", "(", CORE-NAME, ")" ) ;
frame-operation = [ "invoke" ], frame-word, frame-arguments, [ frame-successors ], ";" ;
frame-successors = "?" | "else", CORE-NAME | "->", CORE-NAME, { ",", CORE-NAME } ;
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

A domain spanning the entire unsigned 64-bit word admits `+%`, `-%` and `*%`. Each returns the mathematical result modulo 2⁶⁴. These operators have the precedence of their checked counterparts. Other numeric domains retain their own overflow and range rules.

A normal readonly `Bytes` parameter exposes unsigned packed readings at a byte offset. For example, `Word(data.u32be[at])` reads four bytes in big-endian order. The other widths are 16, 24, 48 and 64 bits, each with `le` or `be` byte order. `Word(data[at])` reads one byte. Both the access and the conversion to the named domain are checked.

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

This bounded connector admits pure scalar Source procedures, Bool, acyclic calls,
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

If any negative-bearing domain is declared, the initial whole graph MUST remain
pure copyable values under S-NUMERIC-010/011: resources,
providers/prototypes, host/view inputs
and count iteration outside S-NUMERIC-012 refuse S_UNSUPPORTED, even for unused
signed declarations.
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
**S-NUMERIC-006 - Checked signed products.** Within S-NUMERIC-005's existing pure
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
**S-NUMERIC-007 - Checked signed division and remainder.** The pure scalar signed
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
**S-NUMERIC-008 - Signed numeric bitwise operations.** The existing pure signed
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
**S-NUMERIC-009 - Checked signed shifts.** The pure scalar signed profile admits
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
**S-NUMERIC-010 - Signed leaves in copyable records.** The bounded signed Source
profile MAY contain the existing plain copyable scalar-leaf and nested records.
Each leaf retains its nominal numeric domain or Bool contract. Negative-bearing
leaves use S-NUMERIC-005 through 009; their unsigned siblings retain the full
unsigned range. Record identity remains nominal even when leaf layouts match.

Construction, input admission, helper arguments, arithmetic intermediates and
result publication MUST retain every leaf's domain guard. Copies and whole-value
assignment preserve independent snapshots. Nested leaves follow recursive field
declaration order, with no record tag. Private monomorphic inference may determine
an exact record argument as in existing S-RECORD-001; no structural conversion or
polymorphism is introduced.

Callable plain-record entries use S-RECORD-006's existing factored word-leaf plan.
Negative leaves travel modulo 2^64 through uint64 formals. The API retains exact
signed endpoints and each logical field type; physical words do not replace that
contract. This adds no C application-record struct or signed C ABI. Failed pointer
calls publish no result words; generated value-root failure fields are zero.
Standalone record JSON, resources, providers and host/view roots remain
excluded from this signed composition. S-NUMERIC-013 separately admits
copyable record/outcome count loops. S-NUMERIC-011 separately admits
copyable outcomes; S-NUMERIC-012 separately admits scalar count loops. Opt-in auto
planning for these already admitted graphs requires S-BUILD-007.

[Twelve independent histories](../tests/numeric/signed/records/CASES.json) and
[contract](../tests/numeric/signed/records/CONTRACT.md) were frozen at `beab91a89`
before admission. Four [boundary forecasts](../tests/numeric/signed/records/NEGATIVES.json)
were independently written during implementation, before target refusal execution.
The [adoption record](../tests/numeric/signed/records/ADOPTION.json) preserves an
earlier resource-provider refusal diagnosis and the historical Source-only record
promotion. Focused Source checks and 16 actual Core admissions pass; full native
qualification passes at `f8602f72f`: 24 Reference/48 pointer/48 value observations
over the original 12 histories. Four refusals and the admitted nested-route fault
remain separate. All 107 expected statuses match; runner/supervisor exit 0, 165
compiled imports unchanged after the standard declaration pre-refresh.
[Receipt](../tests/numeric/signed/records/QUALIFICATION.json). Existing Core
operations, ABI, source lock and trust boundary remain unchanged; no native
theorem or cost improvement is asserted.

<a id="s-numeric-011"></a>
**S-NUMERIC-011 - Signed copyable outcomes.** Existing copyable `Result` and named
outcomes MAY contain signed numeric leaves in the pure signed Source graph.
Keep exact nominal payload contracts, declaration-order tags, snapshots, private
monomorphic inference, exhaustive matching and exact-error propagation. An ordinary
`Err(0)` remains a successful language outcome; its tag distinguishes it from
`Ok(0)`. Neither is a modeled trap or native transport refusal.

Guard each active payload against its own domain before publication and at a
native input boundary. Require all inactive payload words to be zero, without
checking them against an inactive alternative's domain. For example, a nullary
alternative's zero padding remains valid even when another alternative contains
only negative values. Copying or matching never reinterprets signed words as
unsigned mathematical values. Existing arithmetic intermediate guards remain.

Use the existing tag/payload word transport and generated native value headers.
A private record-bearing outcome may flow through Source helpers and a scalar
wrapper. S-RECORD-007 admits pure scalar-input public producers; S-RECORD-008 adds pure
copyable input/composition boundaries. Mixed-authority boundaries retain S_ENTRY.
Signed resource/provider/host/view profiles remain excluded. S-NUMERIC-013
separately admits copyable outcome/count mixtures. S-BUILD-007 separately admits
opt-in auto for existing outcome graphs. No standalone outcome JSON protocol, application C layout,
new ABI/default or general linearity policy is introduced.

[Ten independent output/wrapper histories](../tests/numeric/signed/outcomes/CASES.json)
were frozen at `95857cf9b`; [four separate native-input histories](../tests/numeric/signed/outcomes/inputs/CASES.json)
at `aa322e766` exercise active signed bounds and inactive padding. Both precede
production. [Four static controls](../tests/numeric/signed/outcomes/NEGATIVES.json)
retain nominal identity, record-bearing native refusal, count exclusion and the
earlier resource-provider prerequisite. The [contract](../tests/numeric/signed/outcomes/CONTRACT.md)
and [Source-only historical adoption](../tests/numeric/signed/outcomes/ADOPTION.json)
keep these cohorts distinct.58 focused methods pass normally and under optimized
Python; 12 actual Core admissions pass. Fixed `815b66bf4` runtime qualification
passes original20 Reference/40 pointer/40 value and separate input8/16/16
observations. Four static actors (five commands) and admitted payload-sign fault
remain separate;132expected statuses,runner/supervisor0,161imports unchanged.
[Receipt](../tests/numeric/signed/outcomes/QUALIFICATION.json).
Existing Core source, ABI, review lock and native trust boundary remain unchanged.

<a id="s-numeric-012"></a>
**S-NUMERIC-012 - Signed scalar data in count loops.** A pure signed scalar graph
MAY use existing `for index in 0..endpoint` loops. Keep S-ITER-001's captured
endpoint, immutable nominal index, serial body order and dedicated continue latch.
All signed data, accumulator, helper and arithmetic-intermediate guards remain.
A later operation cannot repair an earlier failed iteration or intermediate.

The endpoint/index domain MUST retain lower bound zero and upper bound within
0..18446744073709551615. This is the existing full-word endpoint contract, not a
new u32 ceiling. A negative-bearing endpoint domain is ineligible even when one
runtime value is positive; explicit checked conversion to a zero-based domain may
supply the endpoint. Index arithmetic in a distinct signed data domain likewise
requires ordinary nominal conversion, with its existing bounds.

The initial signed/count slice contains only scalar numeric/Bool values;
S-NUMERIC-013 extends it to existing copyable record/outcome values.
Without that extension, records, named outcomes and RecordType/OutcomeType
signatures remain excluded, including unused declarations. Other signed resource,
provider, host/view and private-operation exclusions remain. Unsigned-only graphs
keep their existing broader count profiles. Opt-in auto for these already checked
graphs requires S-BUILD-007; explicit inline/shared routes remain available.

[Eight independent finite histories](../tests/numeric/signed/counts/CASES.json)
and [three static controls](../tests/numeric/signed/counts/NEGATIVES.json) were
frozen at `0d4b9c7df` before admission. The [contract](../tests/numeric/signed/counts/CONTRACT.md)
preserves the earlier signed-sum/count refusal and distinguishes inherited
full-word endpoint evidence from this new Count0..4 cohort.35 focused methods
pass normal/-O and 12 actual Core admissions pass. Full runtime qualification
passes at `8c8fa6fc1`:8CLI/16Reference/32pointer/32value observations. Three
Source controls and admitted accumulator-sign fault stay separate;96expected
statuses,runner/supervisor0,161imports unchanged.
[Receipt](../tests/numeric/signed/counts/QUALIFICATION.json). Core operations,
source, ABI, review lock and native trust remain unchanged. No huge-loop execution,
native loop theorem or cost gain is asserted.

<a id="s-numeric-013"></a>
**S-NUMERIC-013 - Copyable state in signed count loops.** Existing plain records,
copyable Result and named outcomes MAY occur in signed count graphs. Preserve
all ordinary construction, assignment, snapshot, matching, helper and propagation
contracts. Stored copies remain independent across loop iterations and complete
value reassignment; matching a saved outcome observes the saved alternative.
Each active signed leaf retains its guard, and every inactive outcome word must
be zero. Ordinary Err0 is a Source outcome, not a native refusal or trap.

All count endpoint, index, capture, continue and intermediate-failure rules remain.
A later lap cannot repair an earlier failed arithmetic intermediate or constructor.
Record/scalar-outcome native entries use their existing word layouts. Record-bearing
outcome producers require S-RECORD-007; pure copyable input/composition boundaries
use S-RECORD-008. Other native profiles stay Source-only; scalar wrappers may project them. This adds no standalone compound JSON protocol, resource/provider/host/view
permission, Core operation, ABI, numeric default or cleanup authority.

[Eight independent histories](../tests/numeric/signed/copyable-counts/CASES.json)
and [three static controls](../tests/numeric/signed/copyable-counts/NEGATIVES.json)
were frozen at `3ff1552e8` before admission. The [contract](../tests/numeric/signed/copyable-counts/CONTRACT.md)
and [Source-only adoptions](../tests/numeric/signed/copyable-counts/ADOPTION.json)
preserve original scalar-only refusal receipts without rewriting them.28 focused
methods pass normal/-O and eight actual Core admissions pass. Full native
qualification remains pending. Existing auto planning also reuses exact inline
Core/maps for these roots; no performance or whole-agent gain follows.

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
contracts and normal readonly Bytes/Words retain their existing checks. Explicit Core providers require S-BUILD-003; opaque owners, host roots, mutable
views remain excluded. Pure native record signatures require S-RECORD-006. Existing standalone `build`, `run` and callable emissions keep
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
root's emitted code. Continuing staleness refuses completed publication. The same
ordinary word/scalar-outcome and exact retained readonly Bytes/Words boundary
applies to the entire graph, including unselected declarations. No owner, host,
mutable, private-operation, stored-Core-variant, native-record or foreign/assembly
trust grant is added. Unsupported imports still refuse; public Source export
groups remain Source-only. Single-entry and provider-free paths remain compatible.

The [independent group packet](../tests/build/library-provider-group/CONTRACT.md)
retains heterogeneous scalar/Result APIs, reused UTF-8 histories and explicit
[adoption](../tests/build/library-provider-group/ADOPTION.json) of the earlier
provider-group refusal. Earlier frozen negative receipts remain historical.
No code-sharing, native theorem, speed, deployment-size or whole-agent gain follows.

<a id="s-build-006"></a>
**S-BUILD-006 - Opt-in bounded call planning.** Callable exports and pure single/
group native-library builds MAY select `--calls auto`. The default remains
`inline`; explicit `inline`/`shared` behavior, emitted bytes and existing profile
capabilities MUST remain unchanged. Auto initially requires a closed whole-program
scalar Source graph: numeric/Bool signatures, no records, outcomes, resources,
providers/foreign calls, host/view roots, private operation profiles or count syntax.
S-BUILD-007 extends this initial eligibility to already checked copyable graphs.
Unused excluded declarations still exclude the graph. Normal checking and
inference MUST finish before selection; unsupported auto profiles refuse explicitly.

For each reachable procedure f, count authored call occurrences using
`E(f)=1+sum(E(callee))`. Memoize the acyclic graph and saturate each count at129;
do not construct an expanded call tree or unbounded integers. Above128, choose
existing shared emission directly. Otherwise attempt inline emission. Only a
Diagnostic S_LIMIT raised inside that emission with the existing slot, instruction
or call-expansion budget cause may retry fresh shared emission. Never retry normal
checking/inference/admission failures, unrelated limits, Core refusal, IO/link
failure or runtime traps. Keep all original budgets. Discard partial inline text
and mappings; if both emitters refuse for budget reasons, retain both causes.

Selection is per root; unused deep helpers do not force a shallow root to share.
The planner changes no public language API/fingerprint, native ABI, domain guards,
argument snapshots or evaluation contract. It is a bounded strategy, not a runtime
or binary-size optimum. The shared lowering retains its separate checked/trusted
boundaries. Current scalar-0 standalone run/build are not auto commands.

Only auto adds `call_selection` metadata: selected mode (`inline`/`shared`), reason
(`within-budget`, `expansion-limit`, `inline-limit`) and `expansions_capped` (at129).
An emit-core-export source-map file carries it at top level; export/native group
manifests carry it per entry; a single native-library manifest carries it at top
level. Explicit modes omit it. The Core text is exactly the selected emitter's
output; source-map line positions MUST remain accurate. Existing no-overwrite,
complete-graph freshness and manifest-last publication remain unchanged.

[Six independent histories](../tests/build/call-planning/CASES.json) precede
implementation: repeated helpers, two deep DAGs, intermediate failure before zero,
argument positions/snapshots and private Bool inference. Pure values do not prove
temporal callback order or actual call counts.52 focused normal/-O methods and12
Core admissions pass; a development deep8 library/generated-header consumer passes.
Fixed `3255c1246` qualification passes12 Reference/24 grouped native observations,
one reused single call, four no-output inline refusals and an unchanged-oracle
argument-swap fault.82 expected statuses, runner/supervisor0; six actual internal
CC commands exit0. First harness filename-collision failure is retained separately.
Libraries match shared controls (15,408 O2/15,648 Os bytes); recorded auto bundles
are789 metadata bytes larger. This is not a deployment or binary-size win.
[Receipt](../tests/build/call-planning/QUALIFICATION.json).
The [contract](../tests/build/call-planning/CONTRACT.md) distinguishes Jeff's pinned
compiler-scaling audit from separate development probes. Emitted line counts
establish neither native speed/size nor token/whole-agent savings.


<a id="s-build-007"></a>
**S-BUILD-007 - Automatic planning for pure copyable graphs.** S-BUILD-006's opt-in
planner MAY accept already checked scalar, plain-record and copyable-outcome
signatures and ordinary count syntax. Complete normal checking, inference,
visibility and profile admission first. Resources, Core libraries/providers,
foreign prototypes, host/view roots and private operation profiles remain excluded
throughout the graph, including unused declarations. The planner grants no native
entry authority: record-bearing outcome boundaries require S-RECORD-007 or
S-RECORD-008. Existing profile/custody/count
restrictions remain authoritative.

The occurrence algorithm, saturation threshold, budget-only fallback, source-map
rules and metadata locations are unchanged. Count procedure calls in constructors'
arguments normally, but do not count record/outcome constructors, casts or matches
as procedure callees. A call authored once inside a loop contributes once to the
static occurrence count, independently of runtime trips. Unreachable deep helpers
must not change a shallow root's selection. Keep default/explicit modes and every
selected API, generated header, guard, snapshot and outcome-publication rule.

[Six selected control rows](../tests/build/auto-copyable/CASES.json),
[independent occurrence plans](../tests/build/auto-copyable/SOURCES.json) and
[contract](../tests/build/auto-copyable/CONTRACT.md) were frozen at `99b04e109`
before admission. Two new record Source variants reuse the frozen418 numerical
oracle; four unchanged outcome-input/output and count rows reuse their original
histories. There are no new numerical oracles. Expected capped counts are
2/129/3/1/2/1: shallow inline, deep shared before expansion, the others inline.
24 focused methods pass normal/-O; six selected Core/map outputs exactly match
existing chosen emitters and twelve actual Core admissions pass. The planned
compact runtime matrix uses auto/strong-shared controls and existing generated
value headers; it does not replay all prior pointer/O0/Os/history qualifications.
[Adoption](../tests/build/auto-copyable/ADOPTION.json) preserves the original414
exclusions. Compact qualification passes at `8f7cc2d0f`:12Reference/12nativevalue
observations across8O2bundles,106expected statuses,runner/supervisor0,actual8CC0
and161compiled imports unchanged. Exact selected Core/maps/default controls,
headers/APIs and two deep inline refusals pass.
[Receipt](../tests/build/auto-copyable/QUALIFICATION.json).

No emitter, Core source, ABI, default or automatic budget is changed. Preserve the
prior414 result that auto bundles added789 metadata bytes despite equal library
sizes. This extension asserts no optimal strategy, speed/size or whole-agent gain.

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

**S-ITER-001 - Checked serial count iteration.** The development statement
`for i in 0..endpoint { body }` uses exactly the decimal start token `0` and a
half-open interval. It has no trailing semicolon. The endpoint MUST be evaluated
once in the environment preceding the index binding, with its ordinary guards,
and copied into fresh hidden storage before testing the first iteration. Body
assignments to the original endpoint variable MUST NOT change the captured count.

Endpoint and index share one exact nominal numeric domain. Ordinary body, call,
return and delayed-conversion constraints resolve that domain before emission;
it MUST have lower bound zero and upper bound at most `18446744073709551615`,
the existing unsigned-word numeric transport maximum. No anonymous
literal domain or machine-integer default is inferred. Unresolved contracts
reject with `S_INFERENCE`; Bool, outcomes, host roots and nonzero-based domains
reject with `S_TYPE`. Equal bounds do not equate distinct nominal domains. The
singleton domain `0..0` is valid.

For example, the [bounded sum](examples/count-iteration.vive) adds the indices
strictly before `n`; `sum_before(4)` returns six. Its explicit conversion keeps
the Count and Total contracts distinct.

The index occupies the body's lexical frame and is immutable by binding
identity. Redeclaring it in that frame rejects; a nested scope may introduce a
distinct mutable binding of the same name. Assigning through a lookup that
still resolves the index rejects with `S_CONTROL`. Its name is unavailable
after the loop. Ordinary scalar copies, helper arguments and returns remain
permitted; immutability is not a borrowed-value lifetime.

Execution visits zero through captured endpoint minus one in order.
Fallthrough and `continue` advance exactly once through a dedicated latch;
`break` and return bypass the latch. Nested control addresses the innermost
loop. The internal increment uses a Core word literal, rather than requiring
the Source domain to contain one. On a reached latch, `i < bound <= max`
implies `i + 1 <= bound <= max < 2^64`. The development emitter omits only
that unit latch's post-increment domain guard. It MUST retain the captured-bound
guard, fresh distinct homes, isolated scalar call arguments, the strict header
and dedicated latch route, and pre-loop trap restoration. Every other entry,
endpoint, expression, conversion and selected provider/finalizer guard remains.
This rule does not apply to copied or shadowed values, arbitrary arithmetic or
while loops. The [arithmetic lemmas](../tests/count-iteration/latch/Bounds.lean)
check the numeric implication; the frontend construction and native translation
remain separate trusted obligations. Full-word count domains use this same
quantified latch bound; they introduce no wider numeric transport or default.

The [full-word count extension](../tests/count-iteration/full-word/CONTRACT.md)
separately qualifies high-bound finite early exits and actual endpoint/body
failures. Its seven Core last-word arithmetic probes are not Source iterations;
no execution of 2^64 iterations or termination guarantee is claimed. Legacy raw,
provider, allocation and capacity domains retain their separate limits. Existing
32-bit entry domains still reject larger runtime arguments at their own guards.

The [independent latch corpus](../tests/count-iteration/latch/CONTRACT.md) freezes
24 scalar and one real Core writeback history plus four Source refusals before
this optimization. Its guarded baseline passes 50 Reference and 150 native
observations. Candidate execution and exact artifact-restriction checks are
recorded separately; baseline success does not qualify changed output. Removing
an instruction can change fixed Reference-fuel exhaustion; bounded value/effect
checks do not establish identical fuel outcomes for arbitrary large loops.

The entire body MUST typecheck even for a constant zero endpoint. Existing
recursion, source, call, slot and instruction limits apply. The compiler MUST
NOT unroll proportional to the endpoint. Return analysis conservatively treats
every count loop as nonterminal, including a known positive endpoint.

The normal scalar and existing read-only-host Source profiles admit this
statement; S-ITER-002 separately composes it with bounded synchronous custody.
The complete source graph, including unused imports/functions, is checked before
special-profile dispatch or projection expansion. Failure scopes require the
bounded standalone resource composition in S-ITER-002 and S-OWNER-012; a graph
without a declared resource family rejects with `S_SCOPE`. Builtin Words
compose only under S-ITER-003. Builtin Bytes MAY compose with this statement
only in one standalone, completely parsed, owner-free Source module under
S-LIBRARY-003. Its complete public/import/projection authority MUST be present;
Source imports, resources, host roots and projection groups reject. Every
function, sum and typed local is checked, including unused declarations. Bytes
MUST occur only as a bare incoming parameter annotation, with the ordinary
one-root/view restrictions; returned, nested or stored carriers reject. This
intersection does not select the owner/count resource profile. Legacy groups
with missing parsed authority MUST NOT grant it. Nominal
declarations named Bytes or Words retain their lexical identity. Raw CONTROL
admission rejects with `S_UNSUPPORTED`. No element view, parallelism or iterator
protocol is added. In particular, `i < bound` establishes no host-storage bound,
stability or purity fact; accessor refusal and selected payload guards remain.
The [independent contract packet](../tests/count-iteration/CONTRACT.md) and
[explicit fixture correction](../tests/count-iteration/CORRECTION.md) precede
implementation. The [finite full-flow qualification](../tests/count-iteration/README.md)
records 60 distinct histories, 240 Reference and 480 native observations, and
37 refusals at Source `9c49a7393` / actual Core build `0e10d74fa`. Rust compilation
uses the explicitly recorded 16 MiB compiler-thread stack setting; default-stack
compilation remains unqualified. Earlier receipts and failures retain their own
pins. That historical receipt does not qualify the later owner/count extension.
No token, speed, deployment-size or native-theorem claim follows.

<a id="s-iter-005"></a>
**S-ITER-005 - Count owner caps belong to counted functions.** Global lexical
count admission remains unchanged. After that admission, a restrictive count
owner cap C applies only to a function whose own actual statement body contains
count syntax, including nested bodies. Its effective ordinary limit MUST be
min(G,C), where G is the explicit global ordinary limit; a non-count function
retains G. With no restrictive C, the existing G applies. A call to a counted
helper does not itself make the caller counted. Original declarations and checked
closed numeric instances MUST derive this fact from their actual bodies; names,
reachability guesses or cached count flags cannot waive the cap.

The normal Frontend uses its existing ordinary base G=4 and separately carries
the old admitted profile limit as restrictive C when applicable. The existing
single-count-owner failure-scope route deliberately keeps global G=1. Raw explicit
Pipeline/Ownership limits remain maxima: optional C can only narrow G, including
when C>G. There is no new CLI/provider override. Existing additional restrictive
function limits remain in force. The count cap is profile-relative, not always
one: the standalone implicit four-owner count profile keeps its existing budget;
opaque/imported counted helpers retain their one-owner cap.

A non-count two-owner caller may therefore call a valid readonly counted helper
without inheriting that helper's one-owner cap. A counted function cannot gain a
second live owner where its C=1, even before the loop or on zero-trip paths.
Canonical families, complete module/unused-body admission, explicit finalizers,
pending/mode/scope/acquisition rules, stored sums, loop custody and compiler budgets
are unchanged. This does not solve function-local or reachable lexical profile
selection; it localizes only the existing owner-budget projection.

The [independent cap qualification](../../surface/tests/iteration/function-count-owner-limit/QUALIFIED.md) separates real counted-function
and raw-global-cap refusal fixtures from ten exact reused retained-forwarder
runtime histories (zero new runtime contexts). Source count syntax, immutable
cursor/bound, provider retention, readonly/resident rules, lowering and Core/native
ABI remain unchanged. No wider counted-owner, native theorem, performance/size/
token or full-range claim follows.

<a id="s-iter-004"></a>
**S-ITER-004 - Bounded count helpers retain readonly resource formals.** The
opaque-module count composition of S-ITER-002 MAY use one ordinary explicit view
resource formal instead of edit. The helper MUST have an actual Source body and
retain the same incoming duty on every ordinary return and continuing loop edge.
Canonical resource family/module authority, explicit checked finalizer, exact
signatures, complete parsed/linked partitions, scope exclusions, one-live-owner
limit and existing source/compiler budgets remain mandatory. The edit route is
unchanged. This exception adds no acquisition, take, stored-owning-sum/transition,
pending/operation, failure-scope, extra-owner or task permission.

S-ITER-001 still evaluates/snapshots the endpoint once and gives the immutable
index its exact endpoint nominal, with a zero-based unsigned-word domain and the
existing dedicated latch. A std.vector.Count endpoint therefore gives get its
exact index type without conversion; equal ranges never merge other nominals.
No endpoint-to-collection-length relationship is inferred. A reached out-of-live-
range get yields its ordinary Err and may produce ReadRefused in a prefix search;
an earlier return can avoid that later read even with a MAX endpoint. Finite
prefix/early-return cases do not execute a MAX extent or prove termination.

Original-formal readonly checks still forbid edit/take forwarding. Query-local
references end before Source continuation; active-loop acquisition, inherited
scope/custody and ordinary cleanup guards remain unchanged. The checked
std.vector.find MAY use this count spelling with its existing Search semantics;
its earlier while cohort and frozen bytes retain separate history. The
[readonly-count qualification](../../surface/tests/iteration/readonly-count-helpers/QUALIFIED.md) records ten independent matched
histories, including genuine checked get refusal. No Core, grammar, lowerer, ABI,
provider or borrowing representation changes, global purity, native refinement,
performance/size/token or whole-agent claim follows.

<a id="s-iter-003"></a>
**S-ITER-003 - Counted readonly word spans.** The normal Source profile MAY
combine S-ITER-001 with one explicit readonly builtin Words root per function,
in a standalone module, the complete all-Source graph of S-MODULE-011, or a
graph admitted through the S-MODULE-011 provider-leaf extension (S-LIBRARY-044).
Every function MUST have an actual Source body, except the authorized private
leaf signatures of the provider-leaf extension. Original parsed authority and
reconstructed Linked partitions MUST cover every declaration, including unused
functions and type-only dependencies. Missing authority or cached approval flags
MUST NOT grant admission. Forwarding, Core prototypes/targets, operation units,
records, resources, host roots, Bytes mixtures and projection groups remain
outside this intersection. Words MAY occur only as a bare incoming readonly
parameter; returned, nested or stored carriers remain excluded.

Count endpoints retain their exact zero-based nominal domain, captured value,
immutable induction binding and dedicated latch. The body is checked even at
zero. Reads retain explicit numeric conversion and checked index guards; no
relationship between endpoint and span length is inferred. A too-large endpoint
can trap on a reached read, while an earlier return or break can exit safely.
Source helper windows retain checked half-open geometry, relative indices and
parent restoration. No mutation, rollback, provider grant, automatic vectorization
or endpoint-proportional unrolling is introduced.

The [independent contract](../tests/count-iteration/words/CONTRACT.md) freezes
literal success/failure histories before implementation. Its finite execution
and earlier count/word-window qualifications remain distinct. Existing Core
span operations, frame checks and word ABI suffice; the companion requires no
Core source or reviewed-lock change. No full-range execution, termination,
native-correctness theorem or whole-agent token gain follows.

<a id="s-iter-002"></a>
**S-ITER-002 - Count loops preserve synchronous owner custody.** The first
composition profile permits one standalone module with at most one ordinary
private Source resource family and a checked consuming terminal. Implicit binding
uses an opaque nongeneric unanchored Core nominal. The R3 development extension
also admits S-LIBRARY-002's closed explicit word-buffer or ordinary nominal
instances; it does not add general Source generics or new owner transport.
Among actual counted functions, up to four Source owners may be live only in
the standalone implicit ordinary one-family profile. Explicit-instance and opaque-module counted functions
retain their one-live-owner cap; S-ITER-005 projects that restrictive cap to actual
counted bodies while preserving explicit global/failure limits. All acquisitions remain outside active
loops; count/failure-scope composition follows S-OWNER-012: its all-marked count
exception admits two to four markers; other scope graphs keep narrower limits. Private `edit` helpers retain their exact
input on either ordinary outcome. The standalone profile keeps public boundaries
scalar/copyable; the following opaque-module composition is a separate exception.

The [counted four-file packet](../tests/resources/count-four/CONTRACT.md) freezes
12 independent histories before the admission change:empty/full prefixes,
continue/break, modeled traps, error zero and exact finalization events. It uses
existing explicit matches and scalar error joins; no implicit policy or provider
ABI changes. Seven misuse neighbors preserve loop custody, LIFO and the explicit
instance cap. Two historical ordinary cap-one refusal actors have explicit
Source-only adoptions; their original packets and runtime receipts remain.
The separate receiver at `330b8ab8a` passes 24 Reference/48 native observations
over both emitters and C optimization levels, 159 expected statuses and actual
runner/supervisor exit0. The separate admitted read-route mutation retains sum 55
and custody but fails exact events. No native theorem or whole-agent gain follows.
A derived budget is included in checked
metadata snapshots; it is not an optimizer hint or authority from a cached flag.

The bounded opaque-module composition additionally permits canonical public
resource families under S-MODULE-005 and one checked provider. Every count-bearing
function MUST be an ordinary retained-`edit` helper with exactly one explicit
owner input of one family, or satisfy S-ITER-004's separate retained-view exception. It MAY belong to the defining module or an importer;
an importer may call only operations visible through the ordinary module rules.
Public acquisition and consuming terminal declarations retain their existing module rules; resource-bearing
helpers remain `surface_only`, never native owning entries. Aliases of the same
module do not create a second resource family. Distinct canonical families MAY
be used sequentially. Under S-ITER-005 the one-owner cap remains mandatory inside
actual counted functions; non-count callers retain their ordinary global budget
under the unchanged lexical family/module checks. A counted helper must settle
its previous owner before another acquisition where that cap applies. Equal Core
layout MUST NOT unify Source nominals or grant another module's operations.

Complete original and linked module declaration partitions MUST be revalidated;
a cached approval flag, missing group or omitted unused body cannot grant this
profile. Defining-module-only bindings, closed nominal identity and ordinary
whole-graph checking remain mandatory. This exception does not admit failure
scopes, private operation units, host/span/projection mixtures, owning sums or
transitions or count-bearing functions without that explicit retained-edit
contract or S-ITER-004's ordinary retained-view contract. The existing module/source budgets still bound declaration graphs.

Continuing endpoint evaluation, fallthrough, backedges, break and continue MUST
preserve the exact ordered tuple of entry Binding identities. Function returns
obey their function custody contract: an owning caller may consume then return,
while an edit helper (or S-ITER-004 view helper) MUST retain its input. A terminal body path MUST NOT erase
the separate zero-trip path's custody or modeled-trap cleanup. Count capture,
nominal inference, immutable indices and latch behavior remain S-ITER-001.

Source-visible acquisition, including transitive acquiring helpers, is excluded
inside an active R1 loop even when no owner is currently live or a body already
consumed its earlier owner. A while condition is active repeated loop context.
A count endpoint runs once in its inherited enclosing context, before its own
loop; a balanced acquiring helper may therefore run in an owner-free top-level
preheader, but not inside an outer loop. This analysis neither establishes
provider purity nor constrains all provider-internal allocation.

Complete parsed authority MUST establish the profile before specialized dispatch.
Pending/no-terminal duties, view duties outside S-ITER-004's ordinary retained-
formal exception, and actual private operation units reject with `S_OPERATION`; owner/host, builtin span and currently
host-only projection-group mixtures reject with `S_VIEW`. Imported/public-owner count shapes outside the bounded opaque-helper exception,
resource declarations outside that exception and owning stored sums/transitions
reject with `S_RESOURCE`. A family with explicit owner targets MUST satisfy the
unchanged S-LIBRARY-002 binding rules: its terminal determines the exact closed
Core owner type, every bodyless owner operation selects a matching public target,
and both-exit occupancy and scalar snapshots remain checked. Private `edit`
bodies are not missing-target prototypes. Unused declarations undergo the same
validation; a resource declaration need not acquire an owner to be eligible.
A raw failure-scope marker combined with an explicit owner family rejects with
`S_SCOPE` before expansion, including through the internal normal-profile probe.
Ordinary private acquisition Result prototypes and scalar-only explicit
CoreTargets retain their existing roles, including the existing R2 scope profile.
An imported scalar forwarder, including an alias named `core`, is not a
provider-operation declaration after linking.

The [R3 contract](../tests/collections/counted/CONTRACT.md), frozen at `07353f6a4`,
preserves the original 32 vector allocator/value/trap histories and adds seven
separate behavior cases and nine refusals. Its separate migration map adopts the
original X1/X3/X4 representation witnesses without changing their historical R1
answers; X2 remains checked. The [finite qualification](../../docs/research/results/surface-count-instances/summary.json)
passes in normal and optimized Python: 142 Reference / 426 native observations
per mode, covering the 32 original histories on the separate while and counted
clients, and seven additive histories, plus eight admitted wrong-Core controls. Real-provider admission passes
22 actors, normal tools pass 62, and an exact edited client separately passes
two Reference / six native observations on one existing literal. The original
failed receiver inventory and its correction remain retained. Standard release
restore verifies every byte/mode; the offline reader catches 14 corruptions per
mode. These are finite tests, not a native theorem or new cost result. Existing
direct/opaque collection qualifications and source-cost losses remain separate.

The existing selected finalizer handles modeled Surface traps. A consuming call
removes custody on both ordinary exits before guarding its payloads; a malformed
selected payload MUST NOT finalize again. Modeled trap cleanup keeps its existing
payload-discard policy. Ordinary error zero remains data. These rules add no
cleanup after Core Fault, OS faults, process termination or foreign unwind.

The [independent packet](../tests/resources/count-iteration/README.md) precedes
implementation: 75 intended runtime histories and 45 refusals, plus a separate
representation admission control. Existing while/provider/API prerequisites
pass. The [committed finite replay](../../docs/research/results/surface-count-resource/runtime-summary.json)
passes at Source `df1622d50` / actual Core `a60355743`: 300 client Reference
observations, three adapter controls, 900 real-file native observations at both
call styles and O0/O2/fatal sanitizers, 108 builds/retirements and 45 refusals.
Reference uses reversible import-only projections of 36 fresh Source emissions;
its scripted words do not establish native file identity. Independent audits
agree in normal/optimized Python and reject 23 receipt corruptions per mode.

Separately informed [high-bit and immediate-guard checks](../../docs/research/results/surface-count-resource/supplement-summary.json),
[admitted wrong-program controls](../../docs/research/results/surface-count-resource/counterfeit-summary.json)
and [normal editor/context/freshness checks](../../docs/research/results/surface-count-resource/normal-tools-summary.json)
pass at their own recorded pins. They preserve the original 75/45 corpus. The
normal-tool replay includes the intentionally edited Ok7 helper, exact stale/
unsafe refusals and restored Source/provider workspace. These are finite checks,
not a proof of arbitrary lowering, physical lifecycle or concurrent publication.
The bounded R2 development extension also composes these count graphs with
existing `keep`/`replace` failure scopes. It requires one standalone ordinary
private resource family, at most one live Source owner, and a loop-bearing
marked function's single acquisition outside every loop. Retained workers may
contain count loops without acquiring settlement authority over their inputs.
This marked-scope extension admits no acquisition or marker inside an active
loop, including zero-trip and unused bodies. S-OWNER-013 separately admits only
its bounded ordinary full-match body acquisition. No unexpanded marker may survive planning. Complete ordinary
rechecking follows expansion. Count-tail sharing is not required or implemented
by this extension. No-count scopes retain their previous profile selection.

The [R2 semantic packet](../tests/resources/count-iteration/scopes/README.md)
freezes 31 Reader and three conditional Lease histories, with five separate
additions. The closed baseline passes 226 admission/API/emission actors at
Source `26c395be6` / actual Core build `b9856e35b`; typed Result transport and
raw-leaf controls have separate prerequisites. The
[candidate admission](../../docs/research/results/surface-count-scopes/admission-summary.json)
passes 322 actors at Source `b6e01ce1d`. The separate
[runtime gate](../../docs/research/results/surface-count-scopes/runtime-summary.json)
passes 1,358 actors at Source `43280c3cd`, including 156 Reference and 468 native
observations over the 39 histories, with exact physical identity, publication
and declaring-provider grants. Its saved audit and 13 corruption groups pass
normally and under optimized Python. The
[source-tool gate](../../docs/research/results/surface-count-scopes/tools-summary.json)
passes 90 actors at Source `8d9a7d886`; the separate informed Ok7 edit passes
44 actors at `da740f611`, including two Reference and six native observations.
All these qualification runs retain actual Core build `b9856e35b`; they are not
relabelled as runs on a later backend. The
[explicit adoption record](../tests/resources/count-iteration/scopes/adoption.json)
preserves three original refusal offers and their historical answers while
preregistering the new admission/binding outcomes. These fixtures are not new
blind members of the earlier R1 corpus.

Broader resource families, SSH, imported scopes, pending operations,
async/concurrency and native refinement retain their separate contracts.

**Candidate sequence iteration.** `for item in values` visits a sequence in
order. `view` requests read access; `edit` requests exclusive element access;
`take` consumes elements under the sequence's contract. An optional second
binding is the original logical index. Mutation cannot invalidate a live
iteration witness unless its contract admits it. This broader sequence form
remains outside the count-iteration development subset.

## Functions, outcomes and failure

<a id="vc-003"></a>
### VC-003 - Every outcome has a contract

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
S-MODULE-012 separately admits private module-local consuming variants behind
a closed value API. S-MODULE-013 admits bounded public Source-only contracts
with same-module public owner payloads and explicit provider targets.
S-MODULE-015 separately admits private consumers of an exact stored named owning
sum; S-MODULE-016 publishes that bounded policy through a closed Source-only
contract. S-MODULE-017 separately extends these consumers to optional-owner arms.
All use the existing selected-arm ownership machinery.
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
**S-RECORD-001 - Closed private scalar products.** The scalar-0 development
slice admits private monomorphic declarations such as
`record Pair { left:Count; ready:Bool; }`. Each field MUST name a numeric domain,
Bool or another closed private record in the same module; field names are unique
and declaration order is fixed. Record dependencies MUST be acyclic, including
unused declarations. Direct or mutual cycles reject S_TYPE before layout
expansion. Acyclic forward declarations have the same meaning as ordered ones. Records are
nominal: equal fields/layout do not make distinct declarations interchangeable.
The development constructor `Pair(n,true)` supplies exactly one argument per
field in declaration order. This positional convention is not a production
syntax freeze. Empty, outcome-valued, generic, owner, loan and host fields are excluded
from this copyable profile; S-RECORD-012 separately classifies bounded owned products.
Existing source/node/slot budgets apply, without a permanent three-field or
two-level nesting ceiling. Layout expansion MUST remain bounded; a product wider
than the current 256-slot producer budget rejects S_LIMIT before materialization.

Constructor expressions evaluate once, left to right, with field guards before
later evaluation. A replacement evaluates/guards all new values before replacing
any field. Locals, whole assignment, explicit private helper parameters and
returns are independent copyable snapshots, recursively through nested fields.
`pair.left` reads a scalar or child-record snapshot; projections compose, as in
`bundle.item.ready`. Reassigning the original leaf or enclosing value MUST NOT
change a previously projected child. Field assignment, record arithmetic and
implicit structural/scalar conversion are unsupported. Private record results MUST be explicit. Inputs MAY omit an
annotation only under S-INFER-002's exact private constraints.

Private records MAY belong to imported libraries behind closed public scalar
wrappers. Record identity and field-domain names are qualified by the defining
module; identical local spellings in different modules MUST remain distinct.
An importer MUST NOT name a private record type or constructor, or call its
private helpers. Public record declarations and record-valued public signatures
remain rejected. Public entries retain the scalar word ABI. Context retrieval
MUST include each selected nominal record, its ordered fields, transitive child
records and domain dependencies. Complete linked declaration partitions and whole-module source
revisions MUST retain private records even when selected context omits them. Private products lower to
word slots/private calls with no sum tag or implicit heap allocation; this does
not select a public native record representation or permit owner/loan transport.

The [independent record corpus](../tests/records/README.md) exercises local and
helper snapshots, assignment, projection, guards, nominal/arity/refusal controls
and four-field transport in Core/Reference/native output. Native failure and
unchanged sentinels do not independently establish the first failing guard site;
that trace qualification remains separate from these finite behavior checks.
The [module corpus](../tests/records/modules/README.md) separately checks private
library composition, qualified nominal collisions, privacy and unused-declaration
freshness behind unchanged public scalar interfaces. The
[nested corpus](../tests/records/nested/README.md) checks recursive snapshots,
forward declarations, cycles and transitive context. Its four-level and bounded
layout controls are separate informed additions.

<a id="s-record-002"></a>
**S-RECORD-002 - Public copyable Source contracts.** `pub record` exposes a
closed nominal product contract. Every field MUST name Bool, a public numeric
domain or a public acyclic record declared in the same module. Imported public
numeric domains retain their canonical identities; foreign record-valued fields
remain excluded. Private domain/child exposure MUST reject S_VISIBILITY, even
for unused public declarations. Private records, constructors and helpers retain
their module boundary. Equal public layouts MUST NOT equate nominal types.

A Source importer MAY name and construct a public record, project its fields,
and pass snapshots through explicitly typed public helper parameters/results.
Direct projections of imported helper results and grouped record expressions
have the same read-only semantics, for example `sh.copy(value).left`,
`sh.wrap(value).item.left` and `(value).left`. No method call, host access or
mutable field authority is implied. Nonrecord projections still reject; previously
invalid call/group projections may now reach S_TYPE instead of a syntax refusal.

Pure callable plain-record signatures MAY use S-RECORD-006's explicit word-leaf
entry carrier. S-RECORD-007 separately admits scalar-input record-bearing outcome
producers; S-RECORD-008 adds pure copyable outcome inputs/composition. Other
record-bearing signatures remain Source-only and expose
`surface_only: true`; selecting those as native entries rejects S_ENTRY.
The existing scalar wrapper ABI remains unchanged. No Core-record prototype or
C application-record representation is selected.
Results and public inputs remain explicit; private input inference does not
supply public signature facts.

Selected Source record APIs MUST serialize nominal type strings plus an ordered
`records` field table and transitive public record/domain dependencies. Default
module APIs retain exported record contracts; a selected scalar API MUST NOT
acquire record dependencies merely from private body use. Standalone public-record
modules use the same canonical module identities as imported ones. Context and
whole-source revision rules retain complete declarations and selected dependencies.

The [public record corpus](../tests/records/public/README.md) retains the
independent privacy/nominality/API cases and reused scalar wrapper histories.
The earlier private-Pair public signature remains refused; its historical
S_UNSUPPORTED profile diagnostic is explicitly adopted as S_VISIBILITY under
this visibility contract. S-RECORD-009 separately admits bounded copyable field
replacement. Owner/outcome/loan/host/generic fields,
foreign nested record fields and native record ABI remain outside the slice.

<a id="s-record-006"></a>
**S-RECORD-006 - Native plain-record word entries.** In a pure Source graph,
a public callable boundary MAY contain ordinary scalar and public closed
copyable record parameters and a scalar or plain-record result. At least one
boundary position MUST be a record for this profile. Recursively flatten fields
in declaration order, depth first; parameters retain declaration order. Every
numeric or Bool leaf occupies one uint64 word, including singleton domains.
There is no logical record tag or native application-record C struct.

All record input leaves MUST be guarded before the body, including unused fields.
Bool accepts only0/1. Domain conversion/arithmetic and output guards retain their
existing semantics. Parameter reassignment/copying preserves snapshots. Equal
physical leaf layouts MUST NOT unify nominal types or expose private contracts.
Record-bearing outcomes require the separate S-RECORD-007 producer profile.
Providers/externals, resources, host/view/mutable roots and private operation
units remain outside this native boundary. Source helpers
retain their separately admitted capabilities. Standalone `emit-core`, `run` and
`build` MUST refuse record boundaries as S_UNSUPPORTED; this rule defines neither
nested record JSON inputs nor a standalone record observation decoder.

For admitted record entries, selected APIs replace the old `surface_only` flag
with `native_words`: carrier `word-leaves-v1`, logical parameter name/start/width
triples, result word count and physical input/output Core formal names. The
shared `record_words` table maps each canonical record's declared field to its
relative offset/width. Combine those offsets with the existing ordered logical
`records` schemas to recover any leaf path/type/word position. Factor shared
schemas rather than repeat every expanded path. Both emitters MUST agree with
this one layout plan. Scalar-only selected API bytes and emission remain unchanged;
stored plain-record API fingerprints must be refreshed for this new capability.

`build-lib` and its provider-free groups use existing Core-generated value-root
headers. The generated C result carrier contains a Core success flag plus words;
that flag is not a Source record tag. On false, value-root payload words are zero.
Bare pointer-root exports may have no generated header: their test-only reviewed
caller declarations MUST be force-checked against emitted C and must not be
labelled generated product headers. On false, pointer result places retain their
initial values; null/overlapping places retain Core's existing host checks.

The [independent packet](../tests/records/native/CONTRACT.md) freezes17 histories,
eight entry layouts and caller intent before implementation. Separately informed
nonalphabetic/nonzero-minimum controls and a mixed scalar/record group remain
labelled apart. Historical public plain-record S_ENTRY/API and build-lib refusals
have explicit adoptions, preserving their original Source and receipts. Source,
both Core paths and generated-header C consumers pass. Full fixed-revision
qualification at `948344a7d` passes34 Reference/68 pointer/68 value observations
for the original17 histories; informed4 give8/16/16. Misuse/reuse/mutation remain
separate. [Raw retention](../../docs/research/results/native-record-linux.json)
verifies299 members and exact restore. Core rendering/C/platform ABI stay trusted;
no native theorem, optimal storage, performance or whole-agent gain follows.

<a id="s-record-007"></a>
**S-RECORD-007 - Native record-bearing outcome producers.** A pure Source public
function with only explicit scalar/Bool parameters MAY return a closed copyable
record-bearing `Result` or named outcome through callable exports. Both Result
success and error arms may contain records. Preserve public dependency closure,
nominal identity, snapshot semantics and existing logical/flattened layout bounds.
This producer profile excludes record or outcome parameters; S-RECORD-008
separately admits pure copyable input/composition boundaries. Providers/externals,
resources, host/view/mutable roots and private operation units remain excluded.

Use the existing fixed-width word transport: tag first (Result Ok0/Err1; named
alternatives in declaration order), then active payloads in logical field order,
recursively flattening records in declaration order. Width is one plus the maximum
flattened arm width. Every inactive word MUST be zero; an inactive zero MUST NOT
be checked against another arm's domain. Preserve all active leaf guards and
ordinary Err0 separately from a Source trap or outer native false.

Both emitters MUST use S-RECORD-006's single `native_words` plan with scalar input
widths and the normalized outcome result width. `record_words` MUST close through
records in every result arm, including an error arm. Eligible selected APIs lose
`surface_only` and gain those bounded layout fields; refresh their fingerprints
and cached declarations. Existing scalar-only outcome and plain-record APIs and
emitted Core remain unchanged. There is no application C record/union layout.

Core-generated value-root headers and existing pointer publication rules apply.
Check outer status even for all-zero successful payloads. Standalone compound
JSON/run/build remain excluded. The [independent producer packet](../tests/records/native-outcomes/CONTRACT.md)
freezes eight raw tag/leaf/padding histories plus static/fault actors at
`3980264dd`; 75 focused Source methods pass normal/-O. The [finite native gate](../tests/records/native-outcomes/QUALIFIED.json)
at `c471d2e11` passes16 Reference/32pointer/32value observations, with refusal and
same-API field-route fault actors separate; old4API/8Core controls remain exact.
Core word
semantics/ABI/source lock are unchanged. No native theorem, new storage default,
performance, deployment-size or whole-agent claim follows from this admission.

<a id="s-record-008"></a>
**S-RECORD-008 - Pure copyable native input composition.** A public Source
callable signature containing at least one plain record or record-bearing outcome
MAY compose scalar/Bool, closed plain records and copyable Result/named outcomes
as inputs and result. Preserve public dependency closure, canonical nominal
identity, normal copy/assignment snapshots and existing layout/admission budgets.
Nested outcomes in records, owners/resources/providers/foreign bindings, host/view/
mutable roots and private operation units remain excluded. This grants no
standalone compound JSON/run/build protocol or application-record C layout.

Each logical parameter occupies its full normalized word width. The shared
`native_words` plan records declaration-ordered parameter start/width triples,
the result width and exact input/output Core formals. Close factored `record_words`
through every arm of every incoming and outgoing outcome and nested plain record.
For example, widths4/1/3 start at0/4/5 and occupy eight input words; they are not
three unit-width parameters. Both emitters MUST use this one plan. Existing scalar,
scalar-only outcome, plain-record and producer-only selected API/Core bytes remain
unchanged where their capability is unchanged. Newly admitted selected APIs lose
`surface_only`, gain the layout metadata and require fingerprint/cache refresh.

Validate every complete incoming contract before body work, including unused
arguments. A Result tag is0/1; a named tag selects a declared alternative. Guard
only that arm's active recursively flattened scalar leaves, with exact Bool0/1
and signed/unsigned domain meaning. Require every inactive padding word to be0
without checking it against an inactive nominal domain. Invalid tag, active leaf
or padding MUST take the existing checked failure path with unpublished pointer
outputs or zero value-root payloads. Ordinary Err0 and all-zero Empty remain
successful values with outer native true. Scalar and plain-record input checks
also remain mandatory. This rule adds no foreign purity or call-order assumption.

The [independent input packet](../tests/records/native-outcome-inputs/CONTRACT.md)
freezes twelve literal valid/malformed histories, three static actors and a separate
snapshot-route fault at `84caea52e`. Initial Source checking/API retrieval passed;
all ten native exports rejected under the older producer-only profile. Implementation
and finite native qualification are in progress. Existing Core word/entry guards,
ABI and historical source lock remain unchanged; no native theorem, storage
optimum, performance, deployment or whole-agent guarantee follows.

<a id="s-record-009"></a>
**S-RECORD-009 - Copyable field replacement.** In a pure copyable Source graph
(or an ordinary resource graph admitted by S-RECORD-010),
`value.field = expression;` MAY replace one declared field of an ordinary local
or parameter record. The root MUST already have an exact nominal record contract;
the assignment MUST NOT infer its type from a field name or replacement. The
selected field MAY be a numeric/Bool leaf or an entire nested copyable record.
The replacement MUST have that exact field type. Unknown fields and nonrecord
roots reject S_TYPE; an unresolved root rejects S_INFERENCE. Deeper target paths
such as `value.inner.left = x;` remain unsupported. Nested projection reads remain
ordinary copied values.

Evaluate the complete RHS under ordinary eager intermediate guards before
publishing any destination leaf. A record replacement MUST snapshot all its
words and check their declared leaf domains before copying its contiguous field
interval. Preserve all other fields, independent saved values and caller values;
a parameter update changes its callee-local copy. Existing branches, matches,
count loops and ordinary trap/Err0 behavior remain. A failed native observation
retains unpublished pointer outputs or zero value-root payloads under existing
entry rules; it does not expose a partially updated record.

The pure connector excludes Core providers and resource/owner bindings;
S-RECORD-010 separately admits ordinary checked resource composition. Host
schemas, incoming views/mutable roots and private operation profiles still reject
S_UNSUPPORTED. It adds no field reference, heap alias, custody/context fact,
implicit whole-object write-back or standalone compound JSON authority. Existing
public API schemas, nominal identities, budgets and Core word ABI are unchanged.
The graph capability check is invocation-local; no cross-compilation cache grants
authority. [Independent ten-history packet](../tests/records/field-replacement/CONTRACT.md)
precedes implementation; later static/fault forecasts have separate chronology.
Affected89Source methods pass normal/-O; the finite native gate at`62ba2527f`
passes20Reference/40pointer/40generated-value observations and four static refusals.
One admitted wrong-field fault is caught by the unchanged oracle in both emitters.
[Qualification](../tests/records/field-replacement/QUALIFIED.json).

<a id="s-record-010"></a>
**S-RECORD-010 - Ordinary resource composition.** A copyable field RHS MAY call
an ordinary checked Core-word provider or Source helper that explicitly retains
or consumes a resource under the existing owner rules. The field remains an exact
copyable value; it MUST NOT acquire ownership, a loan or a dependency on the owner.
Check the entire RHS with ordinary custody traversal exactly once. A consumed
owner is unavailable afterward, including inside another field RHS; retained
owners preserve their exact identity and existing access obligations.

Evaluate ordinary RHS effects and domain guards in order. Complete copied field
publication still follows S-RECORD-009; existing active-owner trap cleanup remains
required on failures before or after a provider effect. Existing ordinary owner
limits/finalizers, provider admission and callable scalar boundaries remain.
This adds no native record/resource ABI or automatic lifecycle guarantee for an
unchecked driver. Pending/provider-variant and private-operation profiles,
host/views/mutable roots and owning record fields remain excluded.

S-RECORD-011 separately admits copied field updates under existing normal
`using` cleanup scopes. The earlier blanket S_SCOPE refusal remains historical.
Other scope/profile restrictions and the absence of public custody/context facts
remain; an enclosing non-Result function still rejects S_SCOPE before expansion.

[Six independently frozen composition histories](../tests/records/field-resources/CONTRACT.md)
cover effects, snapshots, traps and explicit take-on-RHS, with separate static
custody/scope refusals and an admitted duplicate-effect fault. Real provider Source
and four emitted Core admissions pass. The finite gate at`e0890caff` passes
12Reference/24pointer/24value observations, both static refusals and two products
of one admitted duplicate-effect fault. All64 expected statuses and runner/
supervisor0; twelve Reference observations retain no held elements.
[Qualification](../tests/records/field-resources/QUALIFIED.json).
Reference heap-empty and native result/trap observations remain distinct from
allocation counts, native free instrumentation and universal cleanup proofs.

<a id="s-record-011"></a>
**S-RECORD-011 - Field propagation through cleanup scopes.** Existing normal
`using keep` and `using replace` MAY contain one-hop copied field updates under
S-RECORD-009/010. A complete field RHS MAY be postfix `?`. Its enclosing function
MUST have the exact applicable Result error contract, including finalizer errors.
Nested-expression propagation remains unsupported and rejects S_SCOPE. Existing
scope policy, marker/loop/module limits and pending/operation/host/view exclusions
remain; this grants no owning field, field loan or public authored/custody facts.

Evaluate the propagated call exactly once. Err follows the existing reversed-owner
cleanup and Result-return policy; ordinary Err0 MUST remain distinct from native
failure. Only the selected Ok continuation MAY replace the field and execute the
lexical suffix. Preserve the original target root and field tokens; a fresh Ok
payload name MUST NOT become the assignment target. Recheck its exact field type,
interval, snapshots and ordinary custody after expansion. Restore checked record
constructors to raw call syntax before this final check; do not preserve private
Binding, Type or field-layout metadata as an admission shortcut.

A successful record RHS still stages all words and guards all leaves before field
publication. Existing domain traps remain separate from Result cleanup handling.
Keep preserves the original error, including0; replace overwrites it only on a
finalizer Err. The six-history vector fixture does not exercise finalizer errors
and therefore does not establish new keep/replace-precedence or native-free claims.
[Independent packet](../tests/records/field-scopes/CONTRACT.md). Source134methods
pass normal/-O and four real Core admissions pass. The gate at`3f82b0fd6`
passes12Reference/24pointer/24value observations, three static refusals and one
duplicate-pop fault across both emitters;65expectedstatusesrunner/supervisor0.
[Qualification](../tests/records/field-scopes/QUALIFIED.json).

<a id="s-record-012"></a>
**S-RECORD-012 - Local private one-owner products.** A private monomorphic
`record Bundle { data:Numbers; stamp:Meta; ready:Bool; }` MAY name one existing
ordinary synchronous resource as its first field, followed by zero to four
numeric-domain/Bool fields, or the bounded copyable-record metadata in S-RECORD-023.
It is a distinct owned product, not a copyable
`RecordType` or a word-leaf ABI. The child MUST have an admitted explicit checked
word-buffer instance terminal consuming that owner on both exits. Preserve its
Source nominal and terminal identity independently of physical Core storage.
Only same-module private declarations and local construction/unpack are admitted.

`bundle := Bundle(owner,Meta(n),flag);` MUST evaluate and guard metadata once in
order before committing the named innermost owner's transfer. A metadata trap
MUST retain the original child's cleanup obligation. Successful construction
replaces that exact live duty with the wrapper duty. Ordinary wrapper assignment,
copying, field projection, implicit discard and use of the former owner reject.

`(child,stamp,ready) := bundle;` destructively consumes the innermost wrapper and
binds its child duty plus independent metadata snapshots. The child MUST be bound;
metadata MAY use `_`. Unpack twice and stale wrapper use reject. Install child
cleanup before checking extracted metadata. Traps while the wrapper is live MUST
open it and delegate to the child's declared terminal; generic wrapper drop is
not its lifecycle policy. Ordinary returns still require explicit settlement.

Construction/unpack in loops, nested owned fields, wrapper results/parameters beyond S-RECORD-013/014, public declarations/signatures, owning sums/generics, imported wrapper graphs,
using-scope synthesis, stored loans, host-owned and pending/operation profiles
remain excluded. Existing copyable record snapshots and scalar/outcome host ABI
are unchanged. No implicit instance/request association follows from this type.

The [independent Source candidate](../tests/records/owned-wrappers/source-candidate/README.md)
freezes four behavior and six misuse forecasts at `41527984b` before connector
implementation. Fixed-revision qualification at `f4d13eec2` passes eight Reference,
sixteen pointer-native and sixteen value-native observations through both normal
CLI emitters at O0/O2. Six static actors reject; two admitted same-API metadata
fault products fail unchanged oracles while preserving the unaffected zero case.
Reference heap-empty, pointer sentinels and value-root zeros remain distinct.
The fresh full Source suite passes 2,082 methods, exit 0; the earlier 2,081-method
failure and optional-registry compatibility fix remain separately recorded.
[Qualification](../tests/records/owned-wrappers/source-candidate/QUALIFIED.json).
The separate [Source terminal-error gate](../tests/records/owned-wrappers/source-terminal-errors/STATUS.md)
at `79dbedc84` reuses the checked conditional terminal: explicit consumed Err0
publishes Source Err0 with outer success; caller-wrapper and callee-child traps
remain outer failure through either terminal outcome. Six contexts pass twelve
Reference and twenty-four observations per native form. This evidence adds no
admission rule or native terminal-call count.
Internal representation/terminal cohorts keep their own histories. No native
theorem, allocation/free count, minimum token gain or general resource support
is implied.

<a id="s-record-013"></a>
**S-RECORD-013 - Private consuming product inputs.** A private Source body MAY
accept exactly one S-RECORD-012 product through an explicitly typed `take` input,
for example `consume(take bundle:Bundle,flow:Flow)->Result[Wide,Code]`. Remaining
inputs MUST resolve to scalar domains or Bool; existing monomorphic inference
MAY determine those scalar inputs. The wrapper nominal and access mode MUST NOT
be inferred. Results MUST be scalar/Bool, a scalar-payload Result, or the direct
private product selected by S-RECORD-014. Other wrapper results, edit/view/public
wrapper inputs, multiple owners and compound extra
inputs remain excluded.

An actual wrapper argument MUST name the exact available innermost binding.
Evaluate and guard other arguments before transferring its duty. Pre-entry
failure retains caller cleanup; once entered, the callee MUST settle the wrapper
on every ordinary return. Before unpack, modeled traps delegate wrapper cleanup;
after unpack, they settle the extracted child. A later call cannot reuse the
consumed caller binding, including after ordinary Err0. Err0 MUST remain outer
native success with Source words `[1,0]`, distinct from modeled trap failure.

Both emitters MUST use typed owner slots and consuming Core formals, without
word-copying the wrapper. A shared procedure's terminal failure label MUST remain
separate from its current lexical cleanup label; destructive unpack can change
that cleanup target. Existing copyable scalar/record calls and public host ABI
retain their behavior. This adds no scope/host/pending or wrapper-result grant.

The [qualification](../tests/records/owned-wrappers/take-helpers/QUALIFIED.json)
at `ea8771b75` covers normal CLI admission, both emitters, twelve Reference and
twenty-four observations for each native return carrier. Four static actors and
two informed fault products remain separate. Frozen cases, first failures, reused
controls and limits are retained with that record; no native theorem follows.

<a id="s-record-014"></a>
**S-RECORD-014 - Direct private product returns.** A private helper with one
explicit `take bundle:Bundle` input MAY declare the same exact product as its
direct result. Existing scalar-extra inference remains available. A wrapper
factory without that input is selected separately by S-RECORD-015. A different
wrapper return nominal requires S-RECORD-016; public results and wrappers inside
Result/sum remain excluded. Equal physical fields do not erase nominal
identity.

`return named;` MUST transfer the available innermost wrapper into the function's
result and leave every other required duty settled. Named wrapper return is selected here; direct private call returns are selected
separately by S-RECORD-017. Direct constructor returns remain excluded. The
returned binding becomes unavailable in the callee. A caller MUST bind a returned
wrapper call into a fresh local; `next := forward(bundle,flow);` consumes the old
input and installs exactly one duty for `next` after success. Ordinary name
assignment/copying still does not imply a wrapper move.

The internal Core result slot MUST be typed and vacant on entry and failure,
becoming occupied only on success. No word initialization, copying or generic
drop may substitute for ownership transfer. Argument traps retain caller custody;
callee failure settles its current wrapper or extracted child and publishes no
result duty. Forwarding through multiple private helpers MUST preserve metadata
snapshots and the declared child terminal. Public scalar/Result ABI is unchanged.

The [qualification](../tests/records/owned-wrappers/returns/QUALIFIED.json) at
`5617725a0` covers six return-composition clients, both normal CLI emitters,
twelve Reference and twenty-four observations per native return carrier. Four
static actors and two informed fault products remain separate; earlier take
clients replay as compatibility evidence. Provider/numeric reasoning and the
carried constructor guard are reused. No native theorem or production freeze
follows from these finite results.

<a id="s-record-015"></a>
**S-RECORD-015 - Private child-owner factories.** A private helper MAY take one
explicit ordinary raw resource and return a direct owned product whose first
field has that exact resource nominal. For example,
`wrap(take child:Numbers,stamp:Wide)->Bundle` may construct a fresh local product
and explicitly return its name. The product descriptor MUST retain the child's
declared terminal. Scalar/Bool extras retain monomorphic inference; the child
nominal and `take` mode MUST be explicit.

Argument evaluation precedes transfer into the factory. Inside it, the raw child
remains the cleanup duty during metadata evaluation and guards. Successful
construction replaces that duty with the product; named return then transfers
the product through the existing typed, initially vacant result slot. A caller
binds the returned product into a fresh local only on success. Failure before or
after construction MUST settle the current child or product and leave the result
vacant. A changed scalar input cannot alter a copied metadata snapshot.

This selection excludes pure-acquisition factories, a different child nominal,
wrapper-to-different-wrapper conversion (selected separately by S-RECORD-016),
owning Result/sum results, public owner
ABI, edit/view inputs and multiple owners. It adds no implicit copy or assignment
move. The [six frozen factory contexts](../tests/records/owned-wrappers/factories/README.md)
reuse earlier provider/numeric semantics. The [qualification](../tests/records/owned-wrappers/factories/QUALIFIED.json)
at `0aa1286f3` passes both normal CLI emitters, twelve Reference and twenty-four
observations for each native carrier at O0/O2, with four separate static actors
and two informed metadata-swap products. All 109 affected Source methods pass
normally and under optimized Python. Reference heap observations are not native allocation/free counts.

<a id="s-record-016"></a>
**S-RECORD-016 - Exact-child private product conversion.** A private helper with
one explicit `take` product input MAY return a different private product when
both products contain the exact same Source child resource nominal. Metadata
field counts and types need not match, but each product MUST independently
satisfy S-RECORD-012. Equal physical representation or a shared terminal procedure
MUST NOT substitute for exact child nominal identity.

Conversion MUST explicitly unpack the input and construct a fresh output product;
returning the old name as the new nominal rejects. Unpacking consumes the input
product and transfers its duty to the child. Construction evaluates and guards
metadata before replacing that child duty with the output product. A trap at
each stage MUST settle the current input product, child or output product.
Named result transfer and fresh caller binding follow S-RECORD-014. No implicit
cast, copy, destructor or resource reacquisition is introduced. Scalar-extra
inference remains available; edit/view, multiple owner inputs, owning outcomes,
public owner ABI and general nested products remain excluded.

The [frozen conversion packet](../tests/records/owned-wrappers/rewrap/README.md)
contains six contexts, five static refusals and a same-API wrong-route control.
The [qualification](../tests/records/owned-wrappers/rewrap/QUALIFIED.json) at
`4da4a0ed0` passes both CLI emitters, twelve Reference and twenty-four observations
per native carrier at O0/O2. All 116 affected Source methods pass normal/-O.
The admitted routing fault preserves public Source/Core APIs and produces the
frozen eleven instead of twelve, failing the unchanged independent oracle. Its reused provider/numeric semantics do not
establish new resource families, performance gains or a native theorem.

<a id="s-record-017"></a>
**S-RECORD-017 - Direct private product call returns.** A helper with a direct
private product result MAY return a complete checked private Source-body call
whose declared result is that exact product nominal:
`return convert_bundle(raw,tag,flow,gate);`. Shared child identity alone does not
permit a different returned product nominal. Existing explicit take signatures,
scalar-extra inference and ordinary call admission remain required. Constructor
returns and owner-producing expressions nested in arguments remain excluded.

Call arguments MUST evaluate once, in the existing left-to-right order, before
transfer into the callee. An argument trap retains caller custody. After entry,
callee failure MUST settle its current input/product duty and publish no result.
On success, the callee writes directly into the returning helper's distinct,
typed vacant output; no hidden Source binding or copy is introduced. Remaining
local duties MUST match the ordinary exit contract. Only the complete return
operand gains this form; ordinary assignment or general expressions gain no move.

The caller continues to bind the result freshly. The function output cannot
alias an authored input slot. Inline expansion and shared-procedure budgets
remain unchanged. This construct grants no public authored-origin facts; context
profiles which do not understand its checked statement MUST remain unavailable.
The [frozen packet](../tests/records/owned-wrappers/call-returns/README.md) retains
six reused composition backgrounds plus a seventh argument-timing context, five
static forecasts and an inherited wrong-route fault. The
[qualification](../tests/records/owned-wrappers/call-returns/QUALIFIED.json) at
`4b6e8a81a` passes both CLI emitters, fourteen Reference and twenty-eight native
observations per carrier at O0/O2. All124 affected Source methods pass normal/-O.
No performance gain or native theorem is established by these finite results.

<a id="s-record-018"></a>
**S-RECORD-018 - Immediately matched private owning results.** A private
Source-body factory MAY declare `Result[Product,E]` for an admitted private
one-owner product and a scalar domain or Bool error. Factory parameters MUST
have explicit scalar value contracts. Owner/view/edit inputs, public signatures,
general owning sums and owning-result parameters remain excluded.

`return Ok(named);` MUST transfer the exact available innermost product and leave
every other local duty settled. Only a named product payload is selected.
`return Err(expression);` evaluates and guards a scalar error, then MUST leave no
unsettled local duty. Error zero does not imply success or failure of Core
transport. A modeled trap settles the current raw child or constructed product
through its declared terminal and publishes no outcome.

A caller MUST immediately match a direct factory call with exhaustive `Ok` and
`Err` arms, each with one payload position. `Ok` requires a fresh named product
binding and introduces its one duty; `Err` introduces no owner and MAY discard
its scalar payload. Each arm MUST settle or transfer its introduced owner before
continuing or returning. Stored owning results are selected separately by S-RECORD-019. Postfix
propagation and matches inside active loops remain outside this first profile. No implicit copy or cleanup
on ordinary error is added.

The internal result MUST be a private typed Core variant, with the exact product
in `Ok` and a word in `Err`. Both Source outcomes return Core success; Core failure
is reserved for the modeled trap and leaves the typed result vacant. No product
payload may enter copied-word outcome storage. Public scalar Result transport,
compiler budgets and authored-facts restrictions remain unchanged.

The [seven frozen contexts](../tests/records/owned-wrappers/result-candidate/README.md)
reuse existing numeric/provider reasoning and distinguish pre-acquisition Source
refusal from an empty successful product whose consumer returns an error. The
actual acquisition-refusal branch remains uninjected and unqualified. The [Source qualification](../tests/records/owned-wrappers/result-candidate/QUALIFIED.json)
at `b826f28cc` passes both CLI emitters, fourteen Reference and twenty-eight
observations per native carrier at O0/O2. All136 affected Source methods and a
separate60-method existing outcome/inference cohort pass normal/-O. Five static
actors and two informed post-implementation route faults remain separate. The [Core representation witness](../tests/records/owned-wrappers/result-candidate/core/QUALIFIED.json)
is a separate prerequisite, not Source admission or a native theorem.

<a id="s-record-019"></a>
**S-RECORD-019 - Stored private owning results.** A direct factory call selected
by S-RECORD-018 MAY bind its result into one fresh local:
`pending := make(n,flag,policy,flow);`. This binding holds a typed, noncopyable
carrier whose active Ok arm owns the product and whose Err arm owns no resource.
The carrier itself MUST be consumed by an exhaustive destructive match before
ordinary return or scope exit. No alias binding, whole assignment, owning-result
parameter, postfix propagation or public owner ABI is selected.

A trap before successful factory publication MUST NOT install carrier cleanup.
After publication, a trap MUST consume the carrier exactly once. Selecting Ok
for cleanup invokes the exact product terminal on either terminal outcome;
selecting Err discards only its scalar word and invokes no resource terminal.
Generic product/variant drop MUST NOT replace this declared settlement.

`match pending` consumes its available innermost carrier before entering either
arm. The old name becomes unavailable. Ok introduces one fresh product duty;
Err introduces none. Arm guards and later traps MUST use the saved outer failure
continuation, never the cleanup of the already-consumed carrier. The existing
per-arm settlement/exhaustiveness and loop restrictions remain in force.

Both emitters MUST allocate the carrier as its private Core variant before any
copied-word OutcomeType path. Generated cleanup restores the common word-slot
shape: eager error scratch is live-zero on both branches; lazy scratch ends
vacant on both. The selected product scratch is vacant on Err and consumed on
both terminal exits of Ok. These are compiler obligations, not new Core rules.

The [frozen packet](../tests/records/owned-wrappers/result-stored/README.md)
retains seven reused backgrounds and two additive pre-match trap contexts.
The [qualification](../tests/records/owned-wrappers/result-stored/QUALIFIED.json)
at `883cf08c7` passes both normal CLI emitters, eighteen Reference and thirty-six
observations per native carrier at O0/O2. All143 affected Source methods pass
normal/-O. Four additional eager/lazy working-tree Core products remain separate
from these normal CLI cohorts. Five Source refusals, two wrong-arm Core refusals
and two admitted informed route faults are separately recorded. Heap-empty
alone does not establish native terminal-call counts; checked-Core Err-branch
structure and wrong-active-arm refusal are separate controls.

<a id="s-record-020"></a>
**S-RECORD-020 - Private consuming owning-result inputs.** A private Source
helper MAY declare exactly one explicit
`take pending:Result[Product,E]` input, with scalar extras and scalar or ordinary
scalar-Result output, or the exact named return selected by S-RECORD-021. The exact product and error contracts MUST match; equal
physical layouts are insufficient. Scalar extras MAY use existing monomorphic
private inference, but the carrier annotation and `take` mode MUST be explicit.
Public helpers, other carrier outputs, edit/view and multiple-owner inputs remain
outside this slice.

A call MUST supply an available named carrier and evaluate all scalar actuals
and guards before transferring it. A pre-entry trap leaves its conditional
cleanup with the caller. After entry, the callee consumes the carrier on both
ordinary Core exits. Its entry trap cleanup selects Ok for the exact product
terminal or Err for scalar settlement only. Destructive matching replaces this
conditional duty with the selected product duty or no owner. No implicit carrier
copy, word-tuple snapshot or retained input is permitted.

Both emitters MUST pass one exact typed Core place and reuse it as the callee
parameter, without generic outcome guards or word initialization. Entry cleanup
uses the saved outer failure root. The existing whole-result storage, arm guards
and terminal policies remain in force. S-RECORD-021 separately admits exact
named carrier returns. Propagation and host/public carrier ABI remain excluded.

The [ten frozen contexts](../tests/records/owned-wrappers/result-consumers/README.md)
reuse earlier arithmetic and publication expectations across new helper custody
boundaries. The [qualification](../tests/records/owned-wrappers/result-consumers/QUALIFIED.json)
at `3523a9d2c` passes both normal CLI emitters, twenty Reference and forty
observations per native carrier at O0/O2. All150 affected Source methods pass
normal/-O. Four development eager/lazy Core products remain separate.
Structural Err-no-terminal checks and wrong-active-arm Core refusals remain
separate from admitted Source route faults and native terminal-count claims.

<a id="s-record-021"></a>
**S-RECORD-021 - Exact named private carrier returns.** A private Source helper
with one explicit taken `Result[Product,E]` MAY return that same exact complete
contract. Other inputs MUST resolve to scalar domains or Bool; their existing
private inference remains available. Product identity and error-domain identity
MUST both agree, independently of physical layout.

`return pending;` MUST name an available innermost carrier and transfer its whole
selected arm into a distinct, initially vacant result place. Every other duty
MUST already be settled. The return removes the source cleanup; successful
caller binding installs one fresh conditional duty. A trap before return settles
the input's active arm and leaves the output vacant. A trap after successful
caller binding settles the returned carrier. Neither match/reconstruction nor a
copied tag/payload tuple is required for this transfer.

Return calls/constructors in this helper profile, carrier assignment/copy,
multiple taken owners, different result contracts, public/native carrier ABI,
propagation, owning generic variants and new scope/loop grants remain excluded.
The [six frozen contexts](../tests/records/owned-wrappers/result-forwarders/README.md)
reuse provider arithmetic while selecting new transfer and cleanup boundaries.
Fixed qualification at `9026e600a` passes12Reference/24pointer/24value observations
through both normal CLI call modes and O0/O2 native forms. Six static actors
refuse; all38 expected statuses and runner/supervisor0. The94 affected Source
methods pass normal/-O; focused26-method checks overlap and are not additive.
No admitted runtime-fault cohort or native terminal count is claimed here.
Core's existing typed move, call frame and variant rules remain unchanged.

<a id="s-record-022"></a>
**S-RECORD-022 - Fresh owning-result propagation.** A complete fresh binding
`bundle := make(args...)?;` MAY select a direct private scalar-input factory's
`Result[Product,E]` into its owned product. The enclosing function MUST return
an ordinary scalar-payload `Result[T,E]` with the exact same error contract.
The factory call and argument evaluation occur once. The typed carrier MUST NOT
be flattened into copied words.

On Ok, destructive selection initializes the fresh product binding and installs
its declared cleanup before any following operation. On Err, the scalar error
is checked and returned immediately; following statements are skipped. Every
other duty MUST match the enclosing error exit before propagation, so early Err
cannot abandon a live owner. A factory trap publishes no binding. A later trap
settles the successfully propagated product. Represented Err0 remains outer
success, separate from trap failure.

Stored-carrier, nested-expression, assignment, loop and failure-scope propagation,
carrier-input factories, owning enclosing results and public owner ABI remain
excluded. Existing scalar propagation is unchanged. The [six frozen cases](../tests/records/owned-wrappers/result-propagation/README.md)
reuse provider arithmetic and select new early-exit/cleanup boundaries. Source
qualification at `d5d0c0ba7` passes12Reference/24pointer/24value observations,
six static refusals and all38 expected statuses with runner/supervisor0.98affected
Source methods pass normal/-O. The first three-method Source run preserves one
forecast diagnostic mismatch; its informed adoption does not change original
behavior expectations. A separate Source control rejects early Err with an
unrelated taken duty. No admitted runtime-fault cohort is claimed for this packet.

<a id="s-record-023"></a>
**S-RECORD-023 - Copyable-record owner metadata.** A private one-owner product
MAY use exact same-module copyable scalar-leaf records as metadata, including
their already-admitted nested records. Exactly one ordinary resource remains
first. All metadata together MUST contain at most four flattened word leaves;
logical field count and storage width are distinct. Each leaf retains its exact
numeric-domain or Bool contract. Outcomes, owners, views and host fields cannot
be hidden inside metadata; owning nesting and public owning ABI remain excluded.

Construction MUST evaluate metadata fields once, left-to-right, and snapshot
and check every leaf before transferring the child. Later mutations of source
records cannot alter the product snapshot. Destructive unpack MUST preserve each
logical record's exact nominal type and flattened interval. Install the child
cleanup before validating extracted leaves, including discarded metadata, then
publish the copyable record bindings only after all checks succeed. Copyable
records carry snapshots, not extra resource duties.

The [eight frozen contexts](../tests/records/owned-wrappers/record-metadata/README.md)
exercise nested three-word metadata plus a separate tail, post-pack source
mutations, helper/return transfer and pre/post-transfer traps. Fixed qualification
at `45fbe5010` passes16Reference/32pointer/32value, six static actors and a
separate admitted same-type routing fault (16Reference/16pointer at O2). All56
expected statuses and runner/supervisor0.105affected Source methods pass normal/-O.
The separate durable full Source checkpoint passes2160tests with actual exit0;
the earlier interrupted supervisor receipt remains separately preserved.
The existing generated four-word Core workers are reused; scalar-only product
layouts and worker text remain unchanged.

<a id="s-record-003"></a>
**S-RECORD-003 - Irrefutable copyable record bindings.**
`(left,ready) := expression;` opens an exact closed copyable record in declaration
field order. A one-field record uses `(only,)`; a multi-field pattern MAY have a
trailing comma. Empty patterns, grouped-single `(only)`, bare/nominal/nested/typed
patterns and `else` are outside this development grammar and reject S_SYNTAX.
Ordinary `name := expression;` still binds the whole record.

The RHS MUST evaluate once, completely, in the old lexical scope before any new
binding is published. Guards and ordinary call custody/trap effects remain in
force even when all fields are discarded. A pattern cannot select a nominal
record from its arity or names: unresolved RHS rejects S_INFERENCE and a nonrecord
RHS rejects S_TYPE. Field arity MUST match exactly or reject S_ARITY.

Each bound scalar or child record is an independent snapshot with the field's
exact canonical nominal type. Later whole-value assignment cannot change it.
`_` discards a copyable field, counts toward arity and MAY repeat without declaring
a name. Other names follow ordinary same-scope duplicate and lexical lifetime
rules. Nested child records may be opened in a later binding statement; no implicit
nominal conversion or recursive binding pattern is introduced.

The [independent corpus](../tests/records/bindings/README.md) reuses the earlier
scalar/nested/public values and trap observations. Pure outputs and emitted text
do not independently establish runtime RHS call counts. The separate vector
actor qualifies one observable history after its ordinary-syntax baseline:
one evaluation returns8, while the deliberately duplicated policy returns9.
This is finite effect discrimination, not a general native call-count theorem. Existing
source/slot/inference budgets and resource-field exclusions remain unchanged.

<a id="s-record-004"></a>
**S-RECORD-004 - Standalone record values over byte roots.** A normal standalone
Source module MAY combine its existing bounded copyable scalar/Bool-leaf records
with explicit incoming Bytes view/edit formals. Every function MUST have an actual
Source body, with no Core target/prototype, forwarding or operation unit. Existing
record field/type closure, nominal identity, cycle/layout budgets and complete
original/Linked inventories remain mandatory. Resources, host/Words mixtures and
borrowed view fields remain excluded. Source-only byte module graphs require S-RECORD-005; the separate byte/word
provider and forwarding profiles remain unchanged.

A header captured from bytes is a copyable value snapshot. Later backing writes,
whole-value record assignment or assignment to a callee's record parameter MUST
NOT retroactively change earlier caller values. Existing nested records, Bool,
record-bearing Source-only outcomes and checked count/control flow compose with
the existing byte roots and relative helper windows. Incoming readonly roots
never gain edit authority; no descriptor is stored in a record, returned field
or escaping result. Existing Source-only record/native-entry S_ENTRY applies;
scalar wrappers retain their current physical ABI.

Ordinary Err(0) remains distinct from trap. Later traps preserve earlier byte
writes and publish no result; no transaction rollback or finalizer is added.
Constructor guards, snapshots and evaluation order retain their prior contracts;
the finite [record/byte corpus](../tests/records/byte-roots/CONTRACT.md) does not
establish constructor first-failure order or a native theorem. It freezes
twenty-four value/effect histories and keeps Source/Linked refusals separate.
The historical standalone unused-record refusal is explicitly adopted as valid;
the older import-only actor was already admitted under S-MODULE-010 and is not
an additional permission from this rule. Native record ABI, resources, modules,
performance/deployment and whole-agent cost gates remain separate.

<a id="s-record-005"></a>
**S-RECORD-005 - Source record values in byte module graphs.** The S-RECORD-004
value/byte bridge MAY compose through a complete entry-rooted all-Source DAG
under the existing S-MODULE-010 graph/source/call/slot budgets. Defining-record,
domain-only and value-only helper modules need no artificial byte API. The root
MUST expose an actual public explicit Bytes view/edit function. Every function
has an actual Source body, no Core target/prototype, forwarding or operation unit.
Original and reconstructed Linked partitions MUST account for all declarations,
record tables, public closure and canonical aliases; cycles, missing inventories,
unknown targets and cached approval flags grant no admission.

Public Source-only record arguments/results retain defining-module nominal
identity and complete public field/type closure. Equal shapes do not implicitly
convert; private types and fields remain inaccessible. Nested record fields keep
their existing same-defining-module layout restriction. Valid unused private
scalar-leaf records are admitted but remain outside selected API closure; unused
invalid fields, cycles and oversized layouts still reject. This deliberately
adopts the earlier standalone-import and unused-copyable-record refusals without
rewriting their frozen packets.

Snapshots, record-valued ordinary outcomes, readonly reborrows, relative windows,
byte effects and trap-output rules remain. A value-only helper retains no byte
capability. Public record signatures remain native S_ENTRY; scalar native wrappers
keep their ABI. Resources, host/Words mixtures, view/owner fields, provider and
forwarding record graphs receive no new grant. There is no implicit package
search, native record ABI or general lifetime extension. The
[frozen module contract](../tests/records/byte-modules/CONTRACT.md) reuses twenty-four
standalone value/effect answers through shared defining types and exact std.le;
these are module-route comparisons, not new numerical holdouts. It establishes
no constructor-order/native theorem, source-cost or performance/deployment result.

**S-INFER-001 - Private scalar parameters.** In scalar-0, a private parameter may omit `: Type`; ordinary public function declarations still require explicit parameter and result contracts. S-MODULE-004 separately derives a complete signature from an explicitly selected imported public contract, without body inference. The compiler solves one contract per private parameter across the module's bodies and calls. Different nominal domains or Bool/numeric uses conflict; this is monomorphic inference, not automatic generic specialization. An unconstrained parameter rejects even when its function is unused. Conversion contexts are resolved after call/body constraints, so declaration order cannot choose an operand's domain. Multiple incompatible contexts for an otherwise unresolved conversion operand require an annotation. These rules use the existing finite source/checking budgets and add no runtime metadata.
S-INFER-008 separately admits a bounded private explicitly view-mode resource type
hole; it does not infer modes or broaden the scalar/copyable rules above.

<a id="s-outcome-008"></a>
**S-OUTCOME-008 - Private record-bearing copyable outcomes.** A private
`Result[Pair,Code]` MAY carry one closed scalar-leaf record on success and one
scalar error. A private named sum MAY have an arm with one sole record payload;
other arms retain their zero-to-three scalar or nullary payloads. Records may
contain acyclic child records, but MUST NOT contain outcomes, owners, loans,
host values or generic fields in this slice. S-OUTCOME-012 separately admits record-valued Result errors. Nested outcomes
reject S_UNSUPPORTED. S-OUTCOME-010 admits private mixed fields;
S-OUTCOME-011 extends them through closed public Source contracts.

Construction, stored values, local copy/whole assignment, exhaustive matching,
private helper arguments/results and direct forwarding preserve independent
snapshots and exact nominal types. Matching binds a record payload as a fresh
whole-record snapshot; later reassignment cannot change its source. Existing
exact private input inference MAY learn an anchored whole outcome contract under
S-INFER-002. Results remain explicit. Context signatures retain their existing
strings and MUST close outcome, record and numeric dependencies.

For `?`, the success value is the complete record snapshot. The caller's error
contract MUST match exactly; an error with payload zero remains an ordinary
error. The compiler MUST NOT evaluate success-only record guards on an error
path. Checked construction and calls preserve the existing declaration-order
tag, active payload guards and zero inactive words in the private word carrier.
Logical payload arity remains one even when a record spans several words.

Derived placement is rebuilt from current checked record declarations after
inference, before body checking or transport. Placement summaries MUST NOT choose
source type identity or serve as cached admission authority. Existing finite
source/slot budgets apply, including the bounded tag-plus-payload layout.

S-OUTCOME-009 separately admits closed public Source contracts. Core prototypes
for record-bearing outcomes remain excluded with S_UNSUPPORTED. New private
compound sums are omitted from default
exported scalar sum tables; selected scalar APIs and legacy scalar-outcome ABI
remain unchanged. S-OUTCOME-013 separately admits copyable record-payload pattern bindings.
Internal scoped-origin tracing declines record profiles
until separately qualified; this adds no public custody facts or native ABI.

The [independent corpus](../tests/records/outcomes/README.md) separates the
original value/trap histories, informed nested/status-sensitive controls and the
typed-local layout regression. Scalar observations do not directly inspect
private inactive padding or establish native refinement. Native record-bearing
transport, broader payload products and resource fields require separate gates.

<a id="s-outcome-009"></a>
**S-OUTCOME-009 - Public Source record-outcome contracts.** Public Result and
named-sum contracts MAY carry S-OUTCOME-008's copyable record payloads when all
referenced records, sums and numeric domains are public. This closure is checked
transitively, including unused exported declarations; private exposure rejects
S_VISIBILITY. Imported record/sum/error domains retain their exact canonical
identity even when layouts or numeric bounds coincide.

Public helper inputs/results MUST be explicit. A record-bearing outcome anywhere
in the signature makes the helper Source-only: API metadata marks `surface_only`,
and native entry selection rejects S_ENTRY. This applies to both direct Result
and named-sum contracts. It selects no host decoder or native record ABI.
Ordinary scalar wrappers and scalar Result/named-outcome entries keep the existing
native word carrier; their use in record-bearing programs is newly admitted
composition, not a new ABI.

Source importers MAY construct under an exact contextual contract, store/copy/
assign, match, forward and propagate these values. Active records remain snapshots;
`?` propagates the exact scalar error, including zero, without evaluating skipped
success guards. Private types/constructors/helpers remain inaccessible. Core
prototypes, nested outcomes and owning/host/generic payloads retain their
exclusions. S-OUTCOME-011 admits public mixed fields; S-OUTCOME-012 admits record errors.

Selected compound APIs MUST include ordered sum alternatives, record fields and
transitive public domain dependencies, using existing structured Result API
syntax. Context retains its separate string signature convention. Default module
APIs include exported compound declarations; private compounds retain their
omission policy. Selected scalar APIs MUST NOT include body-only compound schemas.

The [public module corpus](../tests/records/outcomes/public/README.md) separates
status-sensitive replays, privacy/nominal/native refusals and informed scalar
Result entry coverage. The earlier private-only N03/N04 exclusions are deliberately
adopted as Source admission with native S_ENTRY; their original CASES remain
historical. Scalar observations establish no raw private-padding or native theorem.

<a id="s-outcome-010"></a>
**S-OUTCOME-010 - Private mixed copyable payloads.** A private named sum MAY
combine zero-to-three logical scalar, Bool or closed copyable record fields in
an alternative. Each record counts as one constructor/match field. Its complete
scalar-leaf width determines storage offsets; logical arity MUST NOT be used as
a physical word offset. Alternatives such as `Produced(Mark,Pair,Bool)` and
`Compared(Pair,Pair)` preserve the exact nominal identity of every field.

Constructor arguments evaluate once, left to right, and complete their guards
before the outcome is published. Stored values, whole assignments, helper
arguments/results and extracted match records are snapshots. Reassigning an
outcome or extracted record MUST NOT alter another snapshot. Only the selected
alternative supplies active fields; skipped alternatives do not run their guards.
Nullary alternatives and scalar error zero remain distinct.

The compiler MUST validate every payload field and check cumulative leaf width
plus the tag against the existing generated-slot budget before extending storage.
A three-field alternative does not imply a three-word carrier. Derived placement
is rebuilt after inference and remains outside logical type equality. Existing
inactive-padding rules are unchanged; scalar observations do not inspect every
private padding word.

This gate admits private named sums. S-OUTCOME-011 separately admits closed public
mixed declarations/signatures; S-OUTCOME-009's sole-record contracts stay admitted.
Scalar native wrappers retain their existing ABI. Core compound prototypes,
nested outcomes and
owning/loan/host/generic payloads remain excluded. No native record ABI is added.
Private mixed sums remain omitted from default exported sum tables; context
retains ordered logical fields and transitive record/domain definitions.

The [mixed payload corpus](../tests/records/outcomes/mixed/README.md) retains
independent values, exact refusals and the separately informed aggregate-width
control. Earlier private N08 becomes an explicit admission adoption with its old
CASES preserved; public N07 is separately adopted by S-OUTCOME-011. These finite checks imply no native
refinement, timing/size result or minimum whole-agent token gain.

<a id="s-outcome-011"></a>
**S-OUTCOME-011 - Public mixed Source outcome contracts.** S-OUTCOME-010's
zero-to-three logical copyable fields MAY appear in public named alternatives
under S-OUTCOME-009's complete public dependency closure. Every referenced record
and numeric domain MUST be public, including dependencies of unused exported
alternatives. Visibility checks apply to linked graphs and direct checked units.
Same-shaped records retain distinct canonical nominal identities across modules.

Public helper signatures remain explicit. S-RECORD-007 admits bounded pure
scalar-input producers and S-RECORD-008 adds pure copyable input/composition
boundaries. Other profiles retain Source-only S_ENTRY. API and
context retain ordered logical payload names and transitive record/domain schemas.
Selected scalar APIs omit body-only compound dependencies. Scalar and scalar
Result native carriers are unchanged. Qualified record constructors and existing
contextual named constructors suffice; no qualified named-arm lookup is added.
Snapshots, cumulative leaf offsets, guards and layout budgets remain S-OUTCOME-010's.
S-OUTCOME-012 separately admits record errors. Core prototypes, nested outcomes,
owners/loans/host/generic fields and native record transport stay excluded.

The [public mixed corpus](../tests/records/outcomes/mixed/public/README.md) replays
previous status histories with distinct same-shaped Left/Right contracts. Earlier
public N07 exclusions are deliberately adopted as closed Source positives with
original CASES preserved; compound native entries remain rejected. Reused scalar
observations establish no private-padding/native theorem or efficiency claim.

<a id="s-outcome-012"></a>
**S-OUTCOME-012 - Copyable record-valued Result errors.** `Result[S,Fault]` MAY
use a closed scalar-leaf record as its error type in private and closed public
Source helpers. S retains the admitted scalar/record choices. Fault is ordinary
copyable data, with no new exception mechanism or owning obligation. Constructor,
copy, whole assignment, helper transport and exhaustive match preserve complete
fault snapshots. An all-zero fault remains Err, distinct from Ok and trap.

For `?`, the exact canonical error nominal MUST match the enclosing Result's
error contract. Same-shaped foreign faults are incompatible. On Err, copy every
active fault leaf unchanged and initialize any remaining destination padding.
The source or destination maximum carrier width MUST NOT substitute for the
active fault width. The caller MAY have a different success type/width; both
narrowing and widening carriers preserve the same fault. On Ok, only the admitted
success snapshot continues. Selected error constructors complete their guards;
a failing error-field conversion is a trap with unpublished caller outputs.
Skipped error arms do not evaluate those guards.

Existing bounded layout, exact private input inference and post-inference
placement rules apply to both arms. Public fault records and their dependencies
MUST close publicly, including unused helper contracts and direct checked units.
Pure scalar-input producers may use S-RECORD-007 on either result arm; pure
copyable input/composition boundaries require S-RECORD-008. Other record-bearing
input profiles retain Source-only/native S_ENTRY. API Result descriptors close
their record/domain tables; context keeps
its separate string signatures. Selected scalar APIs omit body-only fault schemas.
Scalar-error Result transport and Err0 are unchanged. Core prototypes, nested
outcomes, outcome-in-record and owning/loan/host/
generic payloads remain excluded; no native compound carrier is introduced.

The [record-error corpus](../tests/records/outcomes/errors/README.md) separates
manual fault histories, old exclusion adoptions, a deliberately incomplete
transport control and legacy scalar controls. It observes fault data through
scalar wrappers, without directly certifying every inactive padding word or
native refinement. No whole-agent token or performance claim follows.

<a id="s-outcome-013"></a>
**S-OUTCOME-013 - Refutable copyable record payload bindings.** Existing
`Ok(row) := expression else { ... }`, `Err(fault)` and contextual named patterns
MAY capture closed copyable records alongside admitted scalar fields. Arity is
logical, independent of leaf width. Each bound field has its exact canonical
nominal type; inference MUST resolve record names to that contract rather than
a scalar string approximation. No new grammar, nested pattern, qualified pattern
lookup or implicit record-field destructuring is introduced.

Evaluate the complete RHS once before publishing bindings. The selected tag
supplies fresh scalar/record snapshots; reassignment cannot mutate another copy.
Repeated `_` discards copyable fields without skipping producer/payload guards.
All-zero record errors remain selected Err values. A producer guard trap does not
run the fallback or publish caller output. Existing terminal fallback and scope
rules remain: every path returns or leaves an enclosing loop; RHS/fallback see
only prior names, and new names are visible only on success in the same block.
Duplicate/current-scope bindings and escaped names remain errors.

Owning/VariantCall/host/generic payloads remain excluded. In a function mixing
patterns with `using`, an actual record-bearing pattern Result rejects S_SCOPE;
an unrelated record declaration MUST NOT change existing scalar admission.
Separate-function composition rules and public compound native S_ENTRY are
unchanged. Internal traced-origin profiles continue to exclude record programs.

The [record-pattern corpus](../tests/records/patterns/README.md) separates
ordinary-match controls, binding histories, loop/discard Source-only controls,
exact input-inference controls and captured-provider scope checks. Historical
record-pattern exclusions are deliberately adopted with original CASES retained.
The separate [vector effect actor](../tests/records/patterns/actor/README.md)
discriminates match/pattern8 from an admitted duplicate9 through6 Reference/12
native observations under existing resource admission. Its fallback settlement
is Source-only coverage. This finite discriminator establishes no general runtime
call-count or native refinement theorem; whole-agent gains remain separate.

<a id="s-outcome-014"></a>
**S-OUTCOME-014 - Explicit returning match arms.** After `=>`, an arm MAY use
an ordinary block or one explicit `return` statement. Both forms MAY occur in
the same match. The return statement MUST end with `;`; `return;` selects the
function's existing ordinary refusal exit and publishes no return value. An
expression after `return` has the same result contract, evaluation and cleanup
requirements as the corresponding return inside an arm block.

```vive
match work {
  Ok(value) => return value;
  Err(code) => { return; }
}
```

The unbraced form MUST retain the same logical arm scope and nesting depth as
`{ return ...; }`, including nested spawn blocks. It MUST retain the authored
return token's statement-head/source site and MUST NOT bypass the block-depth
budget. Scrutinee evaluation, selected-arm execution, checking of every arm,
payload binding scope, ownership transfer and selected cleanup are unchanged.
Ordinary block arms retain their existing fallthrough and statement rules.

This rule does not introduce a match expression, implicit return, bare expression
arm, arbitrary unbraced statement, comma terminator or additional unbraced
statements. S-OUTCOME-015 separately shares an explicit outer return marker; an
ordinary match still requires a block or explicit return after its arrow.
Core/physical-frame grammar is unchanged. The
[frozen packet](../tests/match-return-arms/CONTRACT.md) separates ordinary block
controls, scalar expectations and reuse of owning-resource contexts. Parsing is
implemented and qualifies at `0999ace92` / tools `e6ffd9486`: 37 focused methods,
36 Reference / 72 native scalar observations over nine contexts, and a separate
52 Reference / 104 native owner-transfer composition replay over 13 reused
contexts. Both call modes and O0/O2 pass. Full-task costs, native refinement and
performance remain open; matched source pairs save six tokens only.

<a id="s-outcome-015"></a>
**S-OUTCOME-015 - Explicit returned match statement.** A Source return MAY share
its explicit marker across an exhaustive match:

```vive
return match work {
  Ok(value) => Out(value);
  Err(code) => Out(code);
};
```

Each arm MUST contain exactly one ordinary expression followed by `;`. The
closing match brace MUST also be followed by `;`. This is a statement form,
normalized to the existing match statement with one return in each arm; it is
not a value-producing match expression. This rule alone grants no match value
in a binding, argument, parenthesized expression or arithmetic operand.
S-OUTCOME-016 separately admits known-context scalar match values. Block arms,
empty expressions, per-arm return statements and comma separators remain outside
this compact statement form. Ordinary S-OUTCOME-014 matches remain
available for explicit returning or multi-statement arms, including `return;`.

The normalized arms MUST retain the same logical scope and nesting depth as
ordinary arm blocks, including depth used by nested spawn bodies. Each derived
return MUST have its own authored arm-arrow site so per-statement custody facts
cannot collide between arms. The outer return marker, match token, actual arrows,
payload names and expression sites MUST retain their provenance; normalization
MUST NOT invent an authored per-arm return keyword. Existing parser depth budgets
apply.

The scrutinee is evaluated once and only the selected expression executes.
Every arm remains subject to the function's ordinary exact return contract,
exhaustiveness/payload rules, effects, custody, guards, cleanup and publication.
A selected expression trap retains existing refusal behavior. No new type join,
owner-return profile, native entry authority, Core instruction or ABI follows.
The [complete example](examples/returned-match.vive) uses this form in an ordinary
Source function. The [frozen packet](../tests/returned-match/CONTRACT.md) compares the existing
explicit-return-arm control with this form over six literal scalar histories.
At b87, all-five build exit0/163.294033s and65focused methods exit0/1.960s. At3672021ab/toolsb87,76commands exit0/24Reference48native observations cover six frozen histories;8ELFs retire131072allocatedbytes. First748d build failure remains. No new full; incomplete regression459 stays open. [Qualification](../tests/returned-match/QUALIFIED.md). No temporal side-effect observer, new owning-profile qualification,
performance or whole-agent gain is implied by those scalar expectations.

<a id="s-outcome-016"></a>
**S-OUTCOME-016 - Known-context scalar match values.** An ordinary Source
expression MAY select one scalar value from an exhaustive match when its exact
result contract is already determined by the enclosing context:

```vive
picked:Positive := match probe(n) {
  Ok(value) => value;
  Err(error) => Positive(2/(1-mode));
};
return Out(picked)+Out(mode);
```

The result contract MUST be one declared numeric domain or Bool. The compiler
MUST NOT choose a nominal result from literal arm values, matching bounds or
payload spellings. In this original known-context cohort, an unresolved result
context rejects S_INFERENCE; S-OUTCOME-022 separately derives an exact context
from existing ground arm evidence. Numeric-literal-only ambiguity still rejects.
A record, resource or outcome result is outside this original scalar profile. The scrutinee MUST have an
already determined, nonempty Result or named-outcome contract whose payload
fields are all copyable scalar domains or Bool. Each arm names one declared
alternative, binds exactly its payload arity and contains one expression followed
by `;`. Tags MUST be unique and exhaustive. `_` MAY discard a copyable payload;
it is not a catch-all alternative. Block/return arms and comma separators are
not match-value syntax. A binding's ordinary terminating semicolon remains.

Every arm MUST check against the same exact result contract in its own payload
scope, including arms not dynamically selected. Static constant validity,
nominal identity, call/effect discovery, expression/block budgets and authored
match/arrow/payload/expression sites remain checked; payload names MUST NOT
escape their arm. Existing limits of 48 parser-expression levels, 64 semantic
expression levels and 32 logical block levels apply. Numeric schemes MAY use
this expression under the narrower pure scalar/Result computation conditions
of S-INFER-003; that extension grants no general outcome generic signature.

The scrutinee executes once, then only the selected expression executes. Lowering
MUST reserve a vacant scalar result place, write it after that arm's ordinary
result guard succeeds, and continue through the join. It MUST NOT fabricate a
zero or default value; Positive2..9 excludes zero in the example. A selected
trap takes ordinary refusal before a joined value is read or published.
Incoming bound facts MUST be restored before each arm; post-join facts MUST be
conservative rather than inherited from the last emitted arm.

The original profile excludes graphs containing resources, owned products or
private owner carriers; S-OUTCOME-017 preserves the duty-free scalar helper
cohort, S-OUTCOME-018 preserves the certified zero/one-duty site cohort, and
S-OUTCOME-019 admits already-authorized ordinary duty lists at those pure sites;
S-OUTCOME-020 separately composes existing keep/replace failure scopes. Host schemas, host/view/text
signatures, task contexts and spawn effects remain excluded. Logical/physical
frame expressions, numeric
templates beyond the S-INFER-003 pure scalar/Result slice and owning/pending
joins remain excluded. Copyable outcome results receive no permission from
this original scalar rule; S-OUTCOME-023 separately admits their bounded shape. S-OUTCOME-021 separately admits checked
copyable record results and record payloads only in ordinary resource-free
graphs; it does not widen the scalar resource-site certificates. A scalar
result is not evidence of unchanged resource duties. S-OUTCOME-018 supplies exact
expression-site proof, and S-OUTCOME-019 applies its unchanged-state check to an
already-admitted ordinary duty list. Other resource-bearing joins require a
separate checked contract and qualification.

S-OUTCOME-014 ordinary matches still require block or explicit-return arms.
S-OUTCOME-015 remains the terminal returned-match statement; a parenthesized
scalar match uses this separate expression rule when its result context is
known. The frozen prior refusals retain their historical scope; active adoption
is recorded additively. No Core instruction, frame syntax, ABI, provider grant
or theorem is added. The [complete example](examples/scalar-match-value.vive)
and [frozen packet](../tests/scalar-match-value/SEAMS.md) separate the numeric
runtime proposal from Bool Source/API coverage. At implementation/tools `e3bd3309b`, the all-five build and 72 focused methods pass. Numeric runtime at `569221f64` passes 76 commands, 24 Reference and 48 native observations over six histories. Separate scalar-effect runtime at `c6dbc3a2d` meets all 71 expected statuses (70 success, one missing-grant refusal), with 16 Reference publications and 32 native trace observations over four histories. Both call modes and O0/O2 pass; all 16 owned executables are retired. The scalar-match qualification guide records exact pins and limits.
The numeric histories do not establish temporal effect counts or Bool runtime;
the separate effect actor provides only its finite trace observations, not
resource custody, general native refinement, performance or whole-agent gains.

<a id="s-outcome-017"></a>
**S-OUTCOME-017 - Duty-free scalar helpers in resource graphs.** This preserved
cohort consists of ordinary Source helpers with a complete pure scalar/Result
callable closure containing an S-OUTCOME-016 expression match. They MAY coexist
with an otherwise admitted resource graph. Current admission uses the unified
expression-site certificate in S-OUTCOME-018; the original whole-helper property
describes this cohort rather than a separate authorization flag:

```vive
scalar_join(gate:Gate)->Tiny {
  picked:Tiny := match scalar_probe(gate) {
    Ok(value) => value;
    Err(error) => Tiny(gate);
  };
  return picked;
}
```

The selected helper MUST have scalar value parameters and a scalar result. Its
ordinary checked Source body and every reachable callee MUST satisfy the pure
scalar/Result computation predicate used by S-INFER-003: intermediate expression
types and helper results are scalar or Result of two scalar payload contracts;
helper parameters remain scalar. All arms and calls, including dynamically
unselected ones, contribute. Explicit or inferred effects, external providers,
framed bodies, owners, borrowed-owner parameters, named sums, records, nested or
owning Result payloads and host/view/task authority receive no permission inside
this original helper cohort. Empty custody alone MUST NOT substitute for a
checked purity certificate. S-OUTCOME-018 supersedes the function-wide
eligibility mechanism with exact expression-site certification; it preserves
these helper programs and their original evidence while separately admitting
pure sites in an otherwise resource-producing caller. No separate function-only
authorization flag is required by the successor mechanism. S030 separately
extends resource-site helper result/intermediate values; this original cohort
and the default S-INFER-003 purity profile retain their scalar/Result scope.

The current S-OUTCOME-018 certification MUST be derived internally from actual
checked functions and expression sites at mandatory resource admission, never
a caller-supplied permit. For this preserved empty-duty helper cohort, the
ownership walk MUST require checked result/scrutinee/payload metadata,
an empty incoming duty list and an empty post-scrutinee list. It MUST inspect
every arm from that same state, bind exact scalar payload types and authored
tokens in a fresh arm-local scope, and require an empty resulting flow per arm.
A payload shadows a same-spelled outer binding, including a consumed owner;
reusing outer locals unchanged is invalid. Missing checked metadata MUST reject.
Certified generated closed instances MUST also receive the ownership walk;
authored module declarations alone are not the full checked function set.

Global representation maps neither prove nor disprove this independence.
Ordinary resources may appear in owner-type maps; ordinary acquisition Result
types may require private carriers. Each actual producer, finalizer and physical
input/output mapping retains its checked authority. Shared carriers MUST NOT
identify distinct Source nominals or turn a taken Source duty into a retained
one. Mapping-only environments without mandatory resource validation MUST reject.
Existing host/view/text, spawn/task and frame exclusions remain.

An owning caller MAY invoke the certified scalar helper through its ordinary
already admitted call boundary. A helper trap follows the caller's existing
refusal/cleanup continuation. Within the helper, S-OUTCOME-016 still evaluates
one scrutinee, executes only the selected dynamic arm, writes its vacant scalar
place after successful guards and joins conservative bounds. No owning state is
joined in the expression emitter. This original helper rule alone grants no
direct expression match in an owning caller; S-OUTCOME-018 separately admits
its bounded pure sites before or after settlement, or with one unchanged
ordinary duty. Owning results/arguments and new pending-duty or cleanup policies
receive no permission.

The [complete example](examples/independent-scalar-match.vive) requires the
unchanged checked provider identified in the
[frozen packet](../tests/resources/independent-scalar-match/ARCHITECTURE.md).
The [qualification guide](../../surface/tests/resources/independent-scalar-match/QUALIFIED.md) preserves exact pins, the
combined historical graph-refusal adoption and both invalid provider-control
attempts before the admitted correction.

At implementation/tools `8f85ea5ea`, the all-five build exits 0 in 78.670562 seconds and the explicit unchecked/mapping-only Lean check exits 0 in 0.969260 seconds. Two original 63-method focused attempts fail at provider control admission: first the input formal, then a missing refusal word. The exact additive correction at `a212f2181` uses the actual `x` formal and `Result[Tiny,Tiny]` singleton refusal contract; corrected 63 methods exit 0 (2.350 unittest / 2.473971 supervised seconds). At runtime source `a1211442e` with these tools and frozen packet `444a77a2c`, all 47 commands exit 0, with 8 Reference and 16 native observations over two independent success/trap histories, both call modes and O0/O2. Eight owned executables retire 125536 logical / 131072 allocated bytes. Separate Source/API and actual Core composition at `4f604408c` with the same tools passes one method (exit 0 / 0.232 unittest seconds): a scalar_join[T] closes one exact Tiny instance from the result context inside the owning caller, and both emitted Core call modes admit. This is no additional Reference/native generic-runtime qualification. The completed 2946-test full regression remains at earlier source `5b8a7974d` / tools `e0d146031`; it is not a fresh full-suite pass after this resource-composition change.
The pure provider and host observe publication, sentinel/canary integrity and
modeled held0 only. They have no C lifecycle event observer: output behavior is
not a measured finalizer count or order. No Core instruction, owner-return ABI,
provider grant, new emitter duty join, native theorem, performance or whole-agent
efficiency claim follows.

<a id="s-outcome-018"></a>
**S-OUTCOME-018 - Site-pure scalar matches with unchanged ordinary duties.**
A scalar match MAY appear directly in a resource-producing ordinary Source
caller when its exact checked expression site is pure and every ordinary
continuation preserves zero or one eligible local resource duty. This original
cohort and its evidence remain preserved; S-OUTCOME-019 separately extends the
same per-duty and exact-flow mechanism to already-admitted ordinary lists. No
helper wrapper is required solely because the surrounding function manages resources.

With one eligible `held:R` already live, the value may be selected directly:

```vive
checked:Tiny := match scalar_probe(gate) {
  Ok(value) => value;
  Err(error) => Tiny(gate);
};
```

After the existing explicit finalizer has consumed R, an empty-duty site may
select a value used by a later guard:

```vive
selected:Gate := match flag_probe(gate) {
  Ok(value) => value;
  Err(error) => error;
};
checked:Tiny := Tiny(selected);
```

The caller MUST have value-only parameters and a result whose exact contracts
are scalar or Result of scalar payloads; no owning or borrowed-owner input or
owning result is admitted. Certification MUST use the actual typed AST and its
checked metadata, keyed by both function identity and exact expression site.
Every subtree node, arm, nested match and sequential match MUST be checked.
All subtree types MUST be scalar or Result of scalar payloads. Calls MUST use
their actual checked resolution: numeric conversions and Result constructors
are distinct from `CallTarget.procedure` callees. The union of actual procedure
callees MUST satisfy the existing complete pure ordinary Source scalar/Result
closure check. Dynamically unselected calls also count.

The selected subtree MUST NOT reference an owner or contain propagation,
providers, views, host paths, tasks, records or named sums. Reachable callees
receive no resource/provider/effect authority from a scalar final result.
The surrounding caller's unrelated acquisitions, settlements and provider calls
are not expression-purity roots; they remain subject to their existing checks.
Source operators, exact nominals, constants, result context and all original
parser, semantic, call and emission budgets remain.

For this original zero/one cohort, the live-duty list MUST be empty or contain
exactly one ordinary locally acquired finalizable resource. S-OUTCOME-019 is the
separate successor permission for longer already-admitted ordinary lists. A nonempty duty MUST be non-retained,
unscoped by failure policy, non-pending, and not an operand temporary, product or
owning envelope. The checker MUST evaluate the scrutinee for flow analysis,
require ordered exact state equality with the input, inspect every arm from
that identical state and require the same exact state after each arm. Equality
includes Duty identity, exact nominal type, retained status and failure policy;
operand identity is part of Duty identity. Matching counts, type bounds,
carrier layouts or finalizer spellings alone MUST NOT authorize equality.
Payloads use fresh arm-local bindings with their exact checked types/tokens,
including when they shadow an outer owner name.

The shared scalar emitter MUST snapshot and compare `ownerFailure`,
`ownerParent` and `ownerScopes` around the scrutinee, every arm and the join.
Each arm starts with the same compatible cleanup state and common bound facts;
the final join restores that caller state and conservative bounds. Generated
instructions, fresh slots/labels, helpers and refusal-use information MUST
survive; restoring an entire emitter state is invalid. Normal selected-arm traps
use the unchanged caller refusal/cleanup continuation. A trap after settlement
MUST NOT reuse a stale cleanup edge or consume the settled owner again.

This expression-site certificate is the unified successor authority for both
the preserved S-OUTCOME-017 empty helpers and these broader caller contexts.
Typed closed instances also receive the ownership walk. Raw unchecked metadata,
resource-empty mapping-only environments, nonempty pending/scoped/retained/
temporary duties, owner mutation/transfer and owner-return ABI extensions remain
excluded. Multiple duties receive no permission from this original zero/one
scope alone; S-OUTCOME-019 admits only longer lists satisfying every unchanged
per-duty restriction and the surrounding profile limits. S-OUTCOME-020 separately
extends eligibility to existing failure-policy duties; these historical scoped
refusals receive no permission from S018/S019 alone. Actual producer input/exit/output mappings and
Source nominal/finalizer origins remain authoritative; a common carrier grants
no nominal equivalence.

The [live-duty example](examples/unchanged-scalar-match.vive) and
[after-settlement example](examples/scalar-match-after-settlement.vive) use the
same checked provider. The [frozen packet](../tests/resources/unchanged-scalar-match/DESIGN.md)
and [qualification guide](../../surface/tests/resources/unchanged-scalar-match/QUALIFIED.md) preserve both contexts and
the exact two historical S-OUTCOME-017 refusal adoptions.

The first build at `c28579b95` exits 1 in 20.925957 seconds on Lean record-update layout; that original receipt remains. The formatting-only correction/tools `1c4b5de7b` builds all five tools with exit 0 in 84.188957 seconds. At source `5d6f0ef61` with these tools, 84 focused methods exit 0 (9.317 unittest / 9.496155 supervised seconds); the explicit unchecked/mapping-only Lean check exits 0 in 0.919890 seconds. At runtime source `ced3c9b11` with the same tools and frozen packet `79c769a22`, all 91 commands exit 0, with 16 Reference observations (8 true / 8 false), 32 native observations (16 true / 16 false), 8 treatment/context/call-mode cells and 16 owned executables retired and absent (250880 logical / 262144 allocated bytes). The same two literal input recipes are exercised in two Source cleanup contexts: four contextual cases, not four unrelated input discoveries. Both call modes and O0/O2 are covered. The earlier completed 2946-test full regression remains at source `5b8a7974d` / tools `e0d146031`; it is not a fresh full pass after this change or the later Core integration.
Reference observes modeled publication/held0; the native scalar host observes
publication, raw sentinels and canaries. The pure provider supplies no physical
C finalizer event trace. These results establish no measured finalizer count or
order, generic native proof, broader resource join, binary/compile/runtime
performance or whole-agent gain. Core instructions, native owner ABI, provider
grants and formal theorem boundaries are unchanged.

<a id="s-outcome-019"></a>
**S-OUTCOME-019 - Pure scalar sites preserve ordinary duty lists.** A checked
S-OUTCOME-018 pure scalar expression site MAY preserve the complete ordered list
of already-admitted ordinary local resource duties. There is no additional
match-specific zero/one count cap. This does not authorize new acquisitions or
raise a surrounding profile's owner limit: ordinary admission remains capped at
four simultaneous owners, with its actual existing profile-specific limits and
already-qualified adoptions unchanged. In particular, the earlier count-four
adoption is not reverted by an old count-two refusal label.

Every duty in the list MUST independently be a locally acquired finalizable
ordinary resource with exact checked nominal identity. A duty MUST NOT be
retained, scoped by a failure policy, pending, an operand temporary, an owned
product or an owning envelope. This original ordinary-list scope and its pins
remain preserved; S-OUTCOME-020 separately permits existing checked failure-policy
duties without relaxing the other restrictions. Empty lists remain eligible. All S-OUTCOME-018
caller, checked-metadata and expression-purity restrictions remain: value-only
scalar/Result caller boundaries, all typed subtree nodes and arms, actual pure
Source callee closure, no owner references or resource/provider/view/task/
propagation operations inside the subtree. The caller's unrelated resource
operations remain separately checked and do not become purity roots.

The checker MUST compare the whole ordered duty list before the scrutinee,
after it, and after each separately scoped arm from that same entry state.
It MUST retain exact duty identities, nominal types, retention and policy facts;
list length, carrier similarity or shared finalizer spelling is insufficient.
No owner state is synthesized or merged. Existing fresh exact scalar payload
bindings, generated-instance walking, raw/unchecked refusal and mapping-only
fail-closed behavior are unchanged.

The shared scalar emitter retains S-OUTCOME-018's complete cleanup-state
compatibility checks and snapshot/restoration of ownerFailure, ownerParent and
ownerScopes, with common arm bounds and conservative joined bounds. This
successor requires no emitter change. Normal traps use the current LIFO cleanup
chain; a previously settled resource MUST NOT be finalized again. Actual
producer input/output masks and Source nominal/finalizer origins retain their
authority. No Core instruction, owner ABI, foreign grant or proof changes.

The [complete two/three-duty example](examples/ordinary-duty-matches.vive),
[frozen design](../tests/resources/ordinary-duty-matches/DESIGN.md) and
[qualification guide](../../surface/tests/resources/ordinary-duty-matches/QUALIFIED.md) distinguish eight contextual histories:
success, all-live trap, innermost-settled trap and fully settled trap at each of
two and three owners. Both treatments retain identical acquisition, settlement,
explicit refusal paths and provider boundaries. The existing stack-four file
callbacks and pure model remain exact; compile-time host symbol rebinding only
selects the new scalar exports. The pure model observes values/custody, while
only actual native callbacks can establish physical event/count observations.

The eight-file packet at `11702a171` passes its 16-status old-tools baseline. Implementation/tools `7cc997c4c` passes the all-five build and explicit unchecked/mapping-only rejection. The corrected 94-method focused run at `20445bb86` exits 0 after recognizing the earlier count-four adoption; its original failed expectation remains preserved. At source `e51c7eb42` / tools `7cc997c4c`, the runtime exits 0 with 132 commands: 131 admissions/executions and one required missing-foreign-grant refusal. Across the same eight contextual histories, both treatments and call modes produce 32 Reference and 64 native observations at O0/O2. Complete frozen values, trap raw sentinels, ordered close events, finalization counts and live arrays agree. All eight owned ELFs are retired and absent. Two earlier receiver failures remain separate: a module-wide API query against a selected-entry literal, then duplicate private generated variants when importing independently emitted modules together. Receiver-only fixes query each exact entry and export each independently admitted module without rewriting generated code or output oracles. The earlier 2964-method full pass at source `f456bc5b3` / tools `99d3ae6a1` predates this feature, lazy header collection and the later Core integration; it is not a fresh full pass for ordinary duty-list matches.
The original S-OUTCOME-018 provider had no physical lifecycle observer; its
publication/held0 evidence and pins remain historical and are not retroactively
upgraded by this separate observer. Only the exact historical two-live row is
adopted here; the separately preserved count-two correction follows the prior
count-four adoption. Broader resource protocols, owner mutation/transfer,
concurrency, native theorem, size/speed/token and whole-agent gains remain
outside this rule.

<a id="s-outcome-020"></a>
**S-OUTCOME-020 - Pure scalar sites preserve checked failure scopes.** A
S-OUTCOME-018 certified scalar expression site MAY preserve local finalizable
duties carrying an already-admitted `keep` or `replace` failure policy. This
extends S-OUTCOME-019 only by removing the additional requirement that each
duty have no policy. It does not infer, introduce, change or join policies.
Every other per-duty, caller and subtree condition remains mandatory.

The enclosing ordinary failure-scope profile MUST first admit the complete
Source graph. Its existing private-resource, uniform-policy-per-function,
exact terminal/enclosing-error, incoming-owner, propagation and actual marker,
loop, count and pattern restrictions retain their authority. Policies may differ
between independently admitted functions; this does not permit mixed policies
inside one function. No new acquisition, owner limit or scope profile is added.
Pending, retained, operand-temporary, product/envelope and owning caller
input/output duties remain outside this successor.

The checker MUST retain the complete ordered policy-bearing duty state before
and after the scrutinee and after each arm from the same entry. Equality includes
exact duty identity, nominal type, retention and policy. The typed purity
certificate MUST cover every subtree node, arm and actual pure Source callee.
No owner reference, acquisition, resource/provider operation, propagation,
policy operation, view/host/task authority or custody transfer is permitted
inside that subtree. Existing payload scopes and raw/mapping-only refusal
requirements remain unchanged.

The emitter MUST preserve and compare the complete `ownerScopes`, `ownerParent`
and `ownerFailure` snapshots around scrutinee, every arm and join. Arm bounds
start from the common entry and joined bounds remain conservative. Existing
S018 lowering already supplies those checks; this successor changes no emitter,
Core instruction, owner ABI, foreign grant or formal theorem.

Ordinary `Err` settlement and a modeled guard trap MUST stay distinct. An
ordinary enclosing return `Err` or admitted whole-statement propagation walks
current failure scopes in reverse acquisition order. Every terminal Result
payload is checked before `keep` may discard a cleanup error or `replace` may
select it. `keep` preserves the primary error, including zero. Each failing
`replace` terminal replaces the carried error, so the last failing terminal in
that cleanup order wins. A finalizer consumes its owner on both exits before
any returned-payload guard; a malformed payload may trap but cannot restore
the consumed owner.

A scalar guard trap instead takes the existing raw trap cleanup chain. It
attempts the remaining finalizers and preserves the trap with unpublished
caller outputs. It MUST NOT become an ordinary `Err`, execute policy-sensitive
error replacement, or re-guard ignored raw cleanup payloads after the trap has
already been selected. A trap after explicit settlement MUST NOT reuse stale
scope or cleanup state or finalize an owner again. These rules concern the
existing synchronous modeled paths, not process death, OS failure or cancellation.

The [complete example](examples/scoped-duty-matches.vive),
[frozen design](../tests/resources/scoped-duty-matches/DESIGN.md) and
[qualification](../../surface/tests/resources/scoped-duty-matches/QUALIFIED.md) preserve twelve contextual histories:
six each for `keep` and `replace`. They distinguish success, ordinary `Err(0)`
before and after the pure site, a selected trap with malformed raw cleanup
payloads, malformed ordinary cleanup and a post-settlement trap. `B` failing
with 4 followed by `A` failing with 3 preserves 0 under `keep` and selects 3
under `replace`. Malformed `Err(64)` is guarded during ordinary cleanup but is
ignored by already-trapped raw cleanup while remaining finalizers are attempted.
The unchanged physical file observer can distinguish close order, counts,
liveness, publication and raw sentinels; the pure model supplies values/custody
only. Repetitions across treatments, call modes and optimizations are not new
independent histories.

The frozen packet at `40490188b` passes all 16 expected pre-change statuses. Compiler/tools `fd1922a73` passes the all-five build; 129 focused/profile tests and unchecked controls exit 0 at `ddf03372e`. Runtime source `4adfe177f` / tools `fd1922a73` exits 0 with 242 expected commands: 241 successes and one required missing-grant refusal. Across twelve frozen contexts, both treatments and call modes yield 48 Reference / 96 native observations at O0/O2, with 40 checked source maps. Complete values, raw trap sentinels, actual file-finalization order/counts and live flags match. All eight owned ELFs are retired and absent. Receiver preparation/source-map corrections remain separate from compiler behavior; frozen expectations and provider bytes are unchanged. See the qualification guide for exact pins and original receipts.

The earlier 2,964-method full at source `f456bc5b3` / tools `99d3ae6a1` predates this successor and retains its original scope. No fresh full pass is claimed here.

Only the exact historical `scoped-live-policy` refusal is adopted by this
successor. The earlier ordinary two-live adoption, count-four adoption, S018
publication-only cohort and S019 physical-event cohort retain their original
bytes, pins, failures and limits. Native finalizer evidence must come from the
new actual run; it cannot be inferred from model output or observer reuse.
Broader phases, mixed policies, asynchronous cleanup, native ownership proofs,
speed/size/token and whole-agent gains remain separate.

<a id="s-outcome-021"></a>
**S-OUTCOME-021 - Closed record match values.** In an ordinary resource-free
Source graph, a match expression MAY return an already-known exact copyable
record type. The matched outcome MAY carry scalar or closed copyable record
payloads, including previously admitted nested records. A scalar result MAY
also select a record payload under this same shape restriction. Outcome-valued
expression results receive no permission from S021 alone; S-OUTCOME-023 is their
separate resource-free copyable successor, preserving this record cohort.

A participating record MUST have a checked positive width no greater than
256 words in the existing record-layout table and no `Ownership.coreType?`
physical carrier. The graph MUST have no Source resources, owner mappings or
private owner carriers. A record spelling, equal width or shared layout alone
does not establish copyability. Existing validation of field types, cycles,
canonical nominal identities, visibility and layout budgets remains mandatory.
Host/view/text authority, task/spawn contexts and broader numeric-template
contracts receive no new permission.

In the original S021 cohort the result context MUST be known before checking
the match. S-OUTCOME-022 separately derives the same exact context from ground
arm evidence before full arm checking; it does not widen record copyability.
Exact nominal unification, exhaustive distinct alternatives, logical payload arity, fresh
arm-local bindings, expression budgets and static checking of every arm are
unchanged. Payload record lanes are snapshots; arm-local names cannot escape.
The scrutinee executes once, then only the selected arm executes. Constructor
fields execute once in their existing order; an unselected dynamic trap or
callback MUST NOT run. Statically invalid expressions still refuse in an
unselected arm.

Lowering MUST reserve the full checked-width vector of fresh result word
places without fabricating a default record. Every successful arm MUST produce
exactly that width. Its entire selected record is recursively guarded before
all lanes are assigned to the common vector. The numeric-only `guardResult`
operation is insufficient for a composite: existing `Aggregate.guardValue`
checks the record's exact scalar leaves recursively. The resulting Value
retains every operand/tail lane and the checked composite kind. Truncating a
zip or assigning only the first lane cannot establish initialization.

The common scalar path preserves its existing bounds optimization. Scrutinee
and arm widths are checked explicitly, each arm starts from the common bounds,
and joined bounds remain conservative. Existing payload snapshots, simultaneous
word assignment and complete cleanup-state checks/restoration are reused.
A selected trap takes the ordinary refusal path before any joined value is
read or caller outputs are published. No zero-filled mutable result workaround
is required; the Positive2..9 example has no legal zero field initializer.

This is a local word-layout extension, not a physical Core variant or owner
join. The original S018/S019/S020 cohorts remain scalar-only; S024 separately
admits a checked record result beside at most one ordinary local owner. Owning
products/results, retained/pending/temporary duties, resource-provider authority,
record policies and custody transfer gain no permission. Core uses its existing
checked word places, dispatch, guards, moves, labels and joins; no parser form,
Core instruction, new ABI, grant or formal theorem is added.

Existing native admission is preserved. Provider-free flat record exports that
already satisfy the declared native record ABI remain admitted. Provider-bound
or other unsupported compound layouts retain their actual existing `S_ENTRY`
gates. Neither the frozen packet's erroneous blanket Source-only claim nor an
internal record join can add or remove native record transport. The
[adoption correction](../tests/record-match-value/ADOPTION-CORRECTION.json)
records that distinction without rewriting the original frozen expectation.

The [complete example](examples/record-match-value.vive),
[design](../tests/record-match-value/DESIGN.md) and
[qualification guide](../../surface/tests/record-match-value/QUALIFIED.md) preserve twelve contextual histories:
asymmetric two-word snapshots, nested three-word payloads and selected-field
callback order, each with success/unselected-trap/selected-trap controls.
Reference values and native event/canary/sentinel observations remain distinct.
Actual Core, 132 focused tests, full regression and 48 Reference / 96 native observations qualify the selected closed-record profile at their recorded pins. Exact effect traces, trap sentinel, snapshots and 24 maps match; existing ABI gates remain.
No native proof, compiler/runtime speed, binary-size, token or whole-agent
improvement follows from this finite connector.

<a id="s-outcome-022"></a>
**S-OUTCOME-022 - Exact match results from ground arms.** When a match result
cell is ungrounded, the compiler MAY derive its exact type from independently
available ground types at arm roots. A result context already known from a
binding, assignment or enclosing expression retains the existing checking path
and diagnostic order. This successor does not choose a nominal domain from
numeric literal values, bounds, layouts or later statements.

The scrutinee MUST be checked once to obtain an exact admitted outcome and its
payload contracts. One bounded arm scan MAY obtain a ground type only from:

- A direct local name whose existing solver cell is ground, or an exact payload
  name in that arm. Payload bindings structurally shadow same-spelled outer names.
- An explicit declared record constructor or numeric-domain conversion.
- A direct non-template helper with an existing ground result signature. Under
  S-INFER-004, prior signature discovery may establish it; this scan does not
  infer or revisit the helper body.
- An intrinsic boolean literal, whose type is already the unique builtin Bool.
- A direct S-INFER-007 predicate whose checked header fixes intrinsic Bool. This
  reads only result metadata, without requesting or inferring an instance.

The scan MUST NOT recursively typecheck an arm, request a generic/template
instance, infer a helper body/signature, evaluate a call or search arbitrary
arithmetic, projections or nested matches for an anchor. Helper result lookup
confers no new effect, purity, visibility, custody or host authority.

All discovered types MUST be the same exact nominal identity. A conflict,
including builtin Bool versus a numeric domain with bounds0..1, refuses S_TYPE
at an original conflicting arm. No anchor refuses S_INFERENCE. Bare numeric
literal arms, even when every value fits some declared domain, do not establish
one. The existing exact solver cell is specified with the selected ground type,
or a fresh ground cell is supplied when no context cell exists.

Every arm is then checked once against that exact context using the ordinary
checker. Exhaustiveness, tags, arity, names, scopes, static constants, exact
nominality, expression budgets and existing result/payload/profile gates remain
mandatory. Ground payload evidence comes from its real arm scope; names cannot
escape. An invalid expression in an unselected arm still refuses. A nested
literal match may receive the already-selected outer context, independent of
outer arm order. If no outer arm supplies ground evidence, nested literals do
not manufacture one. A later assignment or call cannot retroactively anchor an
ambiguous earlier match binding.

This is annotation inference only. Existing S016 scalar and S021 copyable-record
joins, S018/S019/S020 resource-site certificates, complete cleanup state, actual
provider effects and native ABI restrictions remain authoritative. Outcome-valued
results gain no permission from inference alone; S-OUTCOME-023 separately admits
their copyable shape. Owning results and unsupported host/view/task shapes gain
no permission. Bare alternative names still do not provide a ground anchor.
No syntax, lowering operation, Core instruction, calling convention, grant or
formal theorem is added. The known-context fast path remains unchanged; inferred
checking adds one arm-root scan, one scrutinee check and one ordinary arm pass
under existing source/depth/layout budgets, without a global fixed point.

The [complete example](examples/match-result-inference.vive),
[frozen design](../tests/match-result-inference/DESIGN.md) and
[qualification](../../surface/tests/match-result-inference/QUALIFIED.md) distinguish twelve byte-reused record
histories from fourteen new scalar probe inputs across seven explicit/inferred
pairs. The old numeric `unanchored-literals` refusal remains; only the exact old
record `missing-result-context` row receives the named adoption. The corrected baseline, all-five build, 136 focused methods and unchecked controls pass at their exact pins. The runtime passes 514 expected commands, 104 Reference / 208 native observations and 52 maps over 26 contextual histories; all 80 owned ELFs are retired.
No compiler/runtime speed, deployment size, token ratio or whole-agent gain is
established by removing these annotations.

<a id="s-outcome-023"></a>
**S-OUTCOME-023 - Closed copyable outcome match values.** In a Source graph
without resources, owner mappings or private owner carriers, a match expression
MAY select an exact closed copyable Result or named-outcome value. Its result
contract must be known from the ordinary context or derived through the existing
S022 exact-ground-arm rule. This successor does not infer a result type from
bare alternative names. The original scalar and closed-record paths remain.

A result outcome MUST have a nonempty declared alternative set, no physical
`Ownership.coreType?` carrier and a total checked width from 1 through 256 words.
Every alternative field MUST independently satisfy the existing match-field
predicate: a scalar domain/Bool, or a validated closed copyable record with
positive width at most 256, no physical carrier and the same resource-free
restriction. Validate every field before computing the outcome width. Outcome
payloads cannot themselves contain another outcome; existing declaration/layout
validation, nominal identity, visibility and depth/node/slot budgets still apply.
The matched scrutinee's payload profile is unchanged.

`Ownership.copyableMatchField` defines the unchanged scalar/record field gate;
`copyableMatchResult` adds only the closed tagged result. Elaboration, aggregate
lowering and the complete-result guard MUST use the same result predicate.
A compatible tag count or word width alone cannot establish nominal equality,
copyability or custody authority. The original S023 profile adds no resource-site
outcome result. S024 separately admits its bounded record result; S025 adds only
its internally certified one-owner policy-free outcome site. None grants owning,
pending, retained, temporary, host/view/task or provider permission. S027
separately permits only the already-admitted standalone failure-scope route.

The scrutinee executes once and only the selected arm executes, with all arms
statically checked against the exact result type. Distinct exhaustive tags,
payload arity, lexical scope, payload snapshots, constructor field order and
conservative bounds remain. Lowering reserves the entire fresh word vector,
checks raw and guarded arities, recursively validates the selected complete
value and assigns every lane before continuation. It MUST NOT initialize the
join with a fabricated zero/default outcome or use a truncated assignment.

The tag is its zero-based declaration index. Each selected alternative's active
fields occupy their existing logical/recursive record order after the tag;
remaining lanes are zero padding to the maximum payload width. The recursive
guard MUST check the tag, only that alternative's active field contracts, and
zero inactive padding separately. Inactive zero words are not values of other
alternatives' positive or negative domains. A selected trap leaves caller output
unpublished; it is not ordinary Result Err data. Complete cleanup-state snapshots
and the existing scalar range path are unchanged.

This is a Source join over existing checked word places, tagged constructors,
guards, assignments and dispatch. No parser form, Core instruction, owner ABI,
foreign grant or formal theorem is added. Existing native admission remains:
provider-free record-bearing producers satisfying the current flat word ABI may
already expose every tag/payload/padding word. Attaching a provider or choosing
an otherwise unsupported boundary retains its actual existing gate; Source
copyability does not grant host transport.

The [complete named example](examples/outcome-match-value.vive),
[Result example](../tests/outcome-match-value/result-candidate.vive) and
[qualification](../../surface/tests/outcome-match-value/QUALIFIED.md) preserve eight manual tuples across two
statement/helper controls and matched expression candidates. They distinguish
asymmetric snapshot words, Empty padding, ordinary Err0 and selected/unselected
field traps. Scalar wrappers alone cannot validate inactive padding; full-word
producer observations are required for that claim. The corrected baseline, all-five build, 164 focused methods and corrected raw checks pass at their exact pins. The 92-command runtime passes 32 Reference / 64 native pointer observations, 16 maps and all 16 owned ELF retirements over eight manual histories. Full regression passes 2,981 methods with zero failures, errors or skips. Generated value-root behavior remains unrun.
The named prior copyable-Result-result refusals are adopted additively, with
frozen JSON and first API failure retained. No performance, binary-size, token
ratio or whole-agent gain follows from these finite cases.

<a id="s-outcome-024"></a>
**S-OUTCOME-024 - Record values beside an ordinary resource.** An internally
certified pure match site in a resource graph MAY return a validated copyable
record while at most one ordinary local finalizable owner remains live.
S026 separately extends only the eligible ordered-duty count. Every live duty
MUST have no failure policy outside S027's admitted standalone failure-scope
route. The global owner limit and existing
scalar sites, including S020 keep/replace support, are unchanged. The caller
retains value-only scalar/scalar-Result contracts. Scrutinee payloads remain
scalar except for S033's validated copyable record fields.

Structural shape and permission are distinct. `copyableRecordShape` requires an
exact declared record, checked width1..256 and no physical owning carrier;
existing layout validation excludes owning children. This alone is not site
authority. Mandatory checked ownership metadata must derive the exact eligible
site from every typed subtree node. Record constructors must resolve as checked
record calls; field projection must recursively validate its base, so a scalar
field of an owning product cannot borrow record authority. Actual Source helper
roots retain scalar parameters except S031 and the original scalar/scalar-Result
closure except S030's permitted closed result/intermediate values. The default numeric-
template `checkPure` profile is not widened.

The complete ordered duty state MUST be identical across scrutinee and each
arm, preserving exact Source identity, nominal/finalizer origins and actual
producer masks. Raw analysis or mapping-only environments cannot supply a
certificate. Retained, pending, operand, product, incoming-owner, scoped-policy
outside S027,
multi-owner record joins beyond S026 and broader resource-graph outcome-result
profiles remain excluded; S025 adds a checked copyable outcome result and S026
separately permits only the already-admitted ordered policy-free duties.
Existing full vacant record vectors, exact arities, recursive field guards,
payload snapshots, complete cleanup maps and conservative bounds are reused.
Selected traps use current cleanup and publish no caller result; settled owners
cannot be finalized again.

The [example](examples/resource-record-site.vive) and
[qualification](../../surface/tests/resources/record-match-sites/QUALIFIED.md) preserve four contexts with one real file:
asymmetric record snapshots, an unselected field trap, Err0 fallback and a
selected second-field trap. Only actual file callbacks establish close count
and liveness; Reference supplies modeled values/custody. The old-gate baseline, all-five build, corrected 15-method targeted run and all 72 integration commands pass at their exact pins. The four frozen contexts have 16 Reference / 32 native observations and eight maps; actual cleanup and all eight ELF retirements pass. Original fixture/environment setup failures remain preserved. Full/archive refresh is deferred.
No parser/Core instruction, public owner/record ABI, provider grant or theorem
is added. No new full, performance, deployment-size, token or whole-agent claim
follows from this bounded connector.

<a id="s-outcome-025"></a>
**S-OUTCOME-025 - Copyable outcome values beside an ordinary resource.** An
internally certified pure match site MAY return an exact closed copyable Result
or named outcome while at most one ordinary local finalizable owner remains
live, with no failure policy outside S027. S026 separately extends only the eligible
ordered-duty count. This extends only S024's result shape. Existing
global owner bounds and scalar multi-owner/keep/replace profiles are unchanged.
The caller retains its value-only scalar/scalar-payload Result contract;
scrutinee payloads remain scalar except S033; S031 separately extends helper
value parameters.
S030 separately admits
closed aggregate helper results/intermediates; the default template purity
checker is not widened.

The result MUST have a nonempty declared alternative set, no physical owner or
private carrier, and total checked tagged width from 1 through 256 words. Every
field MUST independently be scalar or an already validated closed scalar-leaf
copyable record with no physical owning carrier and checked positive width at
most 256. Nested outcome fields and owning children receive no permission.
Nominal identity is determined by the actual Source declaration, not layout,
shared carriers or equal tag counts. This structural shape alone is not site
authority: mandatory internally derived metadata MUST validate every typed node,
constructor and projected base under the existing S024 certificate.

The complete ordered duty state MUST equal the same entry state after the
scrutinee and each arm, preserving exact owner identity, Source nominal/finalizer
origins, actual producer masks and complete cleanup maps. Raw analysis or mapping-
only environments cannot supply this certificate. Scoped policies outside S027,
retained or
pending duties, operand temporaries, owner products, incoming owner boundaries
and multiple live owners beyond S026 remain outside this compound-result
extension. The old
S023 resource-graph refusal uses a keep scope and is not adopted by this ordinary
policy-free profile. S027 separately adopts only that exact named scope actor,
with its original bytes and refusal history preserved.

Existing full vacant word-vector joins, exact arities, all-lane assignment,
constructor order, active-field recursive guards and independent zero inactive
padding remain mandatory. All arms are checked statically, the scrutinee executes
once, and only the selected arm executes. Copies retain independent snapshots.
An ordinary Err0 is data; a selected raw trap publishes no caller result and
uses existing cleanup. A settled owner cannot be finalized a second time.

The [frozen packet](../../surface/tests/resources/outcome-match-sites/README.md),
[eight manual histories](../../surface/tests/resources/outcome-match-sites/CASES.json),
[unchanged adapter](../../surface/tests/resources/outcome-match-sites/OBSERVER.json) and
[qualification](../../surface/tests/resources/outcome-match-sites/QUALIFIED.md) separate modeled values from actual A-file
close count and liveness. Scalar wrappers do not observe the internal three-word
outcome vectors or independently establish padding; those vectors remain manual
expectations unless separately observed. This adds no grammar, Core instruction,
provider/effect grant, native compound ABI, ownership profile or theorem beyond
the exact site permission above, and no performance or whole-agent claim.

<a id="s-outcome-026"></a>
**S-OUTCOME-026 - Compound sites preserve existing ordered duties.** An S024
record or S025 copyable-outcome match site MAY preserve the current ordered list
of already-admitted ordinary local finalizable owners. It MUST NOT reject solely
because that list contains more than one live duty. The actual enclosing caller's
owner limit remains mandatory; this rule introduces no global count, new owner
profile or acquisition permission.

Every duty MUST retain ordinary eligibility: its exact Source resource has its
declared finalizer, it is local rather than retained/incoming, has no operand-
temporary custody and carries no failure policy outside S027. The full ordered state MUST
remain exactly equal after the scrutinee and every arm from the same entry.
Actual Source nominal/finalizer origins and checked producer masks remain
binding. Existing mandatory typed-site/every-node/projected-base metadata,
the scrutinee profile (extended only by S033), caller/helper pure closure,
structural result shapes
and finite budgets do not change. Raw/mapping-only metadata, policies outside
S027, pending
or retained duties, products, incoming-owner and other excluded profiles gain
no authority.

Consumption/finalization retains newest-first duty order. An innermost owner
explicitly settled before the match is absent from the live state at that site;
normal continuation or selected-trap cleanup MUST NOT settle it again. Existing
complete cleanup maps, fresh full vectors, exact arities, recursive guards,
active/inactive outcome rules, snapshots and no-output-on-trap behavior remain.
No Model, IR, lowerer, grammar, native ABI or provider/effect changes are required
by this ordered-duty exception.

The [independent packet](../../surface/tests/resources/ordered-compound-sites/README.md),
[adoption](../../surface/tests/resources/ordered-compound-sites/ADOPTION.json) and
[qualification](../../surface/tests/resources/ordered-compound-sites/QUALIFIED.md) distinguish record/two-owner,
Result/three-owner and named-outcome/four-owner actors across twelve full-live or
innermost-already-settled normal/trap histories. This is not a full shape/depth
crossproduct. Observable scalar scores plus checked Source/maps establish the
join route. Final LIFO close traces alone do not distinguish when the join ran.
Actual callback counts/liveness remain separate from modeled custody; scalar
wrappers still do not expose complete internal outcome vectors or padding.

Only the exact S024 `two-live-ordinary-record-site` fence and S025
`TWO-OWNER.json` refusal are adopted additively. Their original bytes, expected
refusals and receipts remain historical; S027 separately adopts its two exact
keep-scope actors. Other negative actors remain refused.
No new theorem, performance, size, token or whole-agent claim follows.

<a id="s-outcome-027"></a>
**S-OUTCOME-027 - Compound joins in admitted failure scopes.** Existing certified
record/Result/named-outcome match sites MAY preserve keep/replace duties only
through the successfully admitted standalone marked FailureScopes profile whose
module-scope, count and loop-scope flags are false. S028 separately extends
only the module-scope flag while retaining count/loop denial. S029 separately
permits only its exact standalone outer count-body context. The compiler MUST carry the
profile returned for that same original lexical graph from Frontend through
Pipeline to Ownership. Every other entry route defaults to no permission;
direct/package checks MUST retain the compound-policy fence without that route.
This does not widen their pre-existing scalar-scope behavior.

The profile is trusted internal compiler provenance, not an unforgeable token,
independently validated certificate or formal proof. Internal callers can
construct its data and MUST NOT attach unrelated metadata to arbitrary units;
public Source/CLI/provider/package schemas cannot supply it. Actual site authority
still requires complete checked function/site/types, subtree purity, ordinary
local finalizable duties, exact nominal errors/finalizer origins/producer masks,
actual caller owner limit and full ordered sameState after the scrutinee and
each arm. Complete failure/parent/scope maps MUST be restored between arms and
checked at the join. No Model, lowerer, Core instruction, ABI or schema changes
are introduced.

Existing lexical admission remains mandatory: uniform policy within a function,
private resource declarations, an enclosing exact Result error contract and the
current no-incoming-owner/complete-propagation rules. Mixed policies, public
resource graphs, excluded operation units, modular profiles beyond S028 and
count/loop profiles outside S029 gain no permission. Existing
retained/pending/operand/product/owning/nested-outcome
restrictions, scalar scrutinee/caller/helper pure closure, shape/budget checks
and every-node/projected-base certificate remain unchanged. S030 separately
admits permitted aggregate helper results/intermediates, and S031 separately
admits closed copyable value parameters. Non-value aggregate parameters and
aggregate-result/parameter callers with their own expression match outside S032
gain no authority.

Ordinary Source error and whole-statement `?` preserve current guarded terminal
calls in reverse scope order: keep retains the original error; replace updates
it on each terminal Err, so the last failing outer terminal wins. A malformed
terminal payload traps before keep may discard it. A duty is consumed before
its terminal call and MUST NOT be finalized twice. An already-selected raw trap
uses existing cleanup, attempts remaining finalizers and stays a trap; ignored
cleanup payloads on that route are not newly guarded. Successful exits still
require explicit lawful LIFO settlement. Existing complete fresh vectors,
recursive active-field guards, inactive padding, snapshots and no-publication-on-
trap behavior remain.

The [frozen design](../../surface/tests/resources/compound-failure-scopes/DESIGN.md),
[manual cases](../../surface/tests/resources/compound-failure-scopes/CASES.json),
[adoption](../../surface/tests/resources/compound-failure-scopes/ADOPTION.json) and
[qualification](../../surface/tests/resources/compound-failure-scopes/QUALIFIED.md) distinguish sixteen record/named histories,
ordinary errors, terminal `?`, raw selected traps and malformed terminal payloads.
Only the exact old record `resource-graph-compound-join` and outcome
`resource-graph-outcome-result` keep actors are adopted; original source/golden
bytes and refusal receipts stay unchanged. Their unused picked bindings qualify
admission only; the new actors supply observable aggregate computations.
Actual finalizer/liveness observations remain distinct from modeled custody,
and scalar totals do not independently observe full tagged padding. No native
correctness theorem, performance, token or whole-agent claim follows.

<a id="s-outcome-028"></a>
**S-OUTCOME-028 - Compound joins in admitted modular failure scopes.** The S027
route MAY retain its already-admitted marked profile when the original Source
graph is modular. Only the additional module-scope exclusion is removed; count
and loop-scope flags MUST still be false for this modular route. S029 grants no
modular count composition. The same successfully admitted original
lexical Profile MUST travel through Frontend, Pipeline and Ownership. Direct or
package routes without it continue to default deny. This trusted internal route
fact is not an unforgeable token or independently validated certificate.

All existing function/site/type/purity, ordinary finalizable-duty, exact nominal
error/finalizer/producer-mask, actual caller limit and full ordered sameState
checks remain mandatory. Whole-graph lexical validation still covers every
loaded declaration, privacy, uniform policy per function, incoming-owner and
operation exclusions, complete propagation and current budgets. This grants no
public owning boundary, imported private-helper access, package artifact route,
count/loop compound permission or new pending/retained/product/helper profile.

Linked worker resource/finalizer identities MUST remain canonical to their
actual defining module. A same-spelled root helper or a shared physical carrier
MUST NOT retarget finalization or imply nominal equivalence. Selected public
wrapper APIs expose only their closed scalar contracts; private Lease, finalizer,
record and outcome declarations receive no public authority. Actual source maps
MUST retain worker origins for its compound sites and private finalizers.

An import boundary creates no second cleanup stack. Existing linked checked
functions use complete failure/parent/ordered-scope snapshots, guarded ordinary
Err/terminal `?`, keep/replace precedence and already-trapped raw cleanup.
Settled duties cannot be finalized again. Frontend graph freshness and whole-
unit expansion charging remain unchanged. The permission change itself is
Check-only. A separate lowerer repair MUST recognize a resolved ordinary Err
constructor by its constructor identity, including a qualified worker.Err, so
already-admitted modular error returns take their intended cleanup path. This
restores control behavior rather than granting new scope permission. Model,
Core instructions, Source grammar, native ABI and provider dependencies do not
change.

The [proposal](../../surface/tests/resources/modular-compound-scopes/PROPOSAL.md),
[selected API literals](../../surface/tests/resources/modular-compound-scopes/API-SELECTION.json),
[route controls](../../surface/tests/resources/modular-compound-scopes/ROUTE-NOTES.md) and
[qualification](../../surface/tests/resources/modular-compound-scopes/QUALIFIED.md) keep eight inherited manual expectations
separate from new modular observations. Source-based default/count/loop controls
must admit their own ordinary controls before candidate refusal is credited;
they do not supply forged Profiles or qualify loop execution. The root Bool
`finish` decoy must remain distinct from worker Lease cleanup. Scalar scores
observe compound use but do not independently expose every inactive padding
word. Standalone S027 receipts retain their original scope. No theorem,
performance, size, token or whole-agent result follows.

<a id="s-outcome-029"></a>
**S-OUTCOME-029 - Compound scopes in an exact outer count body.** A previously
admitted standalone marked count profile MAY preserve policy-bearing compound
match sites only inside the actual body of an outermost count statement. The
same original Profile MUST be marked, use count and loop scope, and not be
modular. That trusted graph provenance is necessary but insufficient: a separate
local checking fact MUST start false and become true only for a `.count` body
entered with no enclosing loop context. These are trusted internal checking
facts, not unforgeable tokens or formal theorems. No public option creates them;
direct/package checks without admitted provenance default deny.

This local fact MUST remain independent of the existing iteration-body fact
that controls acquisition. It is cleared in every count/while header, nested
count body, count inside while and while inside count. Unrelated while functions,
sites outside/after the outermost count and nested count endpoints receive no
permission from graph-wide usesCount. After a nested loop finishes checking, a
later sibling statement still lexically inside the outermost count body uses
that enclosing body context and remains eligible. This is an immutable structural
checking context, not a runtime flag that remains cleared after an inner loop.
Branches and ordinary statement-match arms inside the eligible body may retain
its local fact. The S027/S028 non-loop route stays unchanged; this
rule introduces no general loop capability or modular count composition.

Every existing typed function/site/subtree proof, ordinary local finalizable
duty check, exact nominal/error/finalizer/producer mask, caller owner limit and
ordered sameState remains mandatory. Loop headers, backedges, break/continue and
returns retain their current custody checks and scope budgets. No acquisition,
owner phase, retained/pending/operand/product/carrier, aggregate-helper or nested-
outcome permission is added. Pure helpers and caller/scrutinee/result profiles
remain unchanged. Count endpoints keep their existing once-only evaluation and
zero-based domain contract; explicit numeric conversion does not authorize a
compound expression inside an otherwise excluded header.

Existing complete vector snapshots/guards, cleanup maps, selected-arm execution,
ordinary guarded Err/terminal `?`, keep/replace order and raw-trap cleanup remain.
Zero iterations, repeated assignment, break/continue and a selected later-lap
trap MUST preserve the same duties and no double finalization. The local body
rule changes only checking context: no Model, lowerer, Core instruction, grammar,
ABI, provider grant or new Profile field is added. Existing terminal-tail
planning is not a new counted-compound rewrite requirement or proof.

The [proposal](../../surface/tests/resources/count-compound-scopes/PROPOSAL.md),
[manual cases](../../surface/tests/resources/count-compound-scopes/CASES.json),
[route notes](../../surface/tests/resources/count-compound-scopes/ROUTE-NOTES.md) and
[qualification](../../surface/tests/resources/count-compound-scopes/QUALIFIED.md) distinguish sixteen record/named histories
from static route exclusions. The old modular empty-count/post-outermost-count candidate
remains negative unchanged; its earlier contrary forecast is corrected additively,
not adopted. Two endpoint-control Count conversions are fixture repairs, not new
header permission or runtime-oracle calibration. Scalar scores observe aggregate
use across iterations, not every internal padding word. Actual callback/liveness
remains separate from modeled custody. No native theorem, performance, token,
size or whole-agent result follows.

<a id="s-outcome-030"></a>
**S-OUTCOME-030 - Pure aggregate-result helpers at resource matches.** An existing
certified resource expression site MAY call visible pure ordinary Source helpers
whose exact result or intermediate values are a previously admitted copyable
record or closed copyable Result/named outcome. Scalars and scalar-payload Result
remain admitted. Every helper parameter MUST remain scalar with value access
unless S031's separate closed-value parameter opt-in applies.
Existing validated scalar-leaf record/outcome shapes, finite widths, nominal
identity and owner/private-carrier exclusions remain; equal layouts grant no
type equivalence.

Only the result/intermediate-value predicate of the existing transitive purity
check is extended for this resource-site call. Ordinary statement bodies, empty
inferred effects, absence of nonempty effect annotations and transitive rejection
of external/provider callees remain mandatory. Every checked expression type
in every reached helper MUST satisfy the supplied closed-value predicate;
dynamically unselected code cannot hide an effect, external call or wrong value
contract. This adds neither another purity checker nor a visibility/capability
shortcut.

The shared purity checker's default MUST remain scalar/scalar-payload Result.
Numeric template instances and public numeric-scheme preflight keep that default;
they do not acquire aggregate helpers from this caller-specific extension.
Generic error wording may describe permitted closed values without changing
those default semantics or the S_UNSUPPORTED diagnostic class. The resource
checker supplies the same scalar/record/outcome value-shape union used by its
actual subtree checks. S031 separately extends only explicitly opted-in value
parameters; other purity gates and all default parameter rules remain.

The separate enclosing-function fence is unchanged by this rule. Outside S032,
a function containing its OWN expression match still requires the existing
scalar/scalar-payload Result caller result and value parameter profile. S032
separately admits only its private closed whole-body-pure caller headers. Aggregate helpers
may use existing ordinary constructors, branches and relay returns instead.
Public/host entry admission and existing aggregate ABI gates remain separate;
a copyable helper result alone grants no new public/native entry.

Existing site/graph authority, duty policies/counts, exact owner/finalizer/producer
maps, full ordered sameState and every-node/projected-base checks remain. Complete
fresh return lanes, selected vector guards, snapshots, cleanup restoration and
trap publication use existing lowering in both call modes. No Model, lowerer,
Core instruction, grammar, schema, ABI, provider grant or new owner/phase profile
is introduced.

The [packet](../../surface/tests/resources/pure-aggregate-helpers/PROPOSAL.md),
[manual histories](../../surface/tests/resources/pure-aggregate-helpers/CASES.json),
[effect control correction](../../surface/tests/resources/pure-aggregate-helpers/FENCE-ADOPTION.json),
[true-default receiver](../../surface/tests/resources/pure-aggregate-helpers/RawDefault.lean) and
[qualification](../../surface/tests/resources/pure-aggregate-helpers/QUALIFIED.md) distinguish helper-return semantics from
scalar projection, default checker retention and stronger lexical fences. The
effectful candidate remains unchanged and refuses at the resource/task lexical
gate; it does not newly exercise callee-effect traversal. Original failed controls,
packet bytes and expectations remain preserved. Scalar projections do not prove
all tagged padding, and no performance, size, token or theorem claim follows.

<a id="s-outcome-031"></a>
**S-OUTCOME-031 - Closed copyable value parameters in pure helpers.** An existing
certified resource expression site MAY pass an exact admitted scalar/Result,
copyable record or closed copyable outcome value to its pure ordinary Source
helper closure. Parameter shapes use the same existing closed-value predicate as
S030 results/intermediates. Every actual parsed FunctionDecl parameter MUST have
value access when this parameter extension is selected. Copyability or physical
word placement MUST NOT imply view/edit/take or alias authority.

The parameter permission MUST be independent of the result/intermediate
permission. With no parameter opt-in, the shared purity checker retains exactly
its scalar parameter predicate, not scalar-payload Result and not the optional
value predicate. Supplying only S030's admitted result/local-value predicate MUST
still reject aggregate parameters. Fully omitted numeric-template/public-scheme
defaults, their diagnostics and existing effects/body/annotation/transitive
external-provider checks remain unchanged. Only the resource caller supplies
both independent existing closed-type predicates; no second checker, new type
shape, generic parameter profile or Ownership-to-Templates dependency is added.

The explicit value-mode guard MUST inspect admitted declaration modes at every
reached helper. It cannot rely on earlier elaboration: record non-value modes
may pass that ordinary boundary and still MUST refuse this purity opt-in. Named
outcome non-value modes may already fail their existing higher elaboration gate;
that refusal is not new callee-purity coverage. Exact nominal checks and existing
record/outcome field/width/owner-carrier restrictions remain mandatory.

Composite actuals retain existing value snapshots. Repeating one actual in
several argument positions or calls MUST NOT alias later whole-value parameter
reassignment or saved caller locals. A callee may use existing whole-value
assignment without changing the caller's independent value. No field mutation,
borrow, move/owner transfer, provider effect or native calling convention is
introduced. Existing return lanes/guards, selected execution, full cleanup state,
site/duty/policy/count authority and trap publication remain unchanged.

A function with its OWN expression match retains the existing scalar/
scalar-payload Result caller fence outside S032. Aggregate-parameter helpers
in this original profile use ordinary statements, arithmetic, constructors or
statement matches; S032 separately admits its private closed pure callers. Public/native
entry and existing aggregate ABI gates remain separate. No Model, lowerer, Core
instruction, grammar, schema, ABI, provider grant or new owner phase changes.

The [proposal](../../surface/tests/resources/copyable-helper-parameters/PROPOSAL.md),
[manual histories](../../surface/tests/resources/copyable-helper-parameters/CASES.json),
[fences](../../surface/tests/resources/copyable-helper-parameters/FENCES.json),
[conditional adoption](../../surface/tests/resources/copyable-helper-parameters/ADOPTION-PROPOSAL.json) and
[qualification](../../surface/tests/resources/copyable-helper-parameters/QUALIFIED.md) distinguish snapshot/repeated-actual semantics,
parameter defaults and value modes. Only S030's exact
`record-argument-helper-remains-refused` row is eligible for additive adoption
after its literal pair qualifies; original bytes/refusal history remain. The
older S030 true-default receiver remains unchanged. Scalar snapshots do not prove
full outcome padding, and no speed, size, token or theorem claim follows.

<a id="s-outcome-032"></a>
**S-OUTCOME-032 - Private closed callers with expression matches.** Under the
existing resource-graph match checker, a private ordinary Source function MAY
contain its own expression match with closed copyable parameter/result headers.
The header set is scalar, scalar-payload Result, validated closed record or
validated closed NAMED outcome. Result with record payload remains outside this
caller-header extension, even though existing local/return transport can carry
it elsewhere. Every actual declaration parameter MUST have value access, and
exact shape/nominal/visibility rules remain mandatory.

Preserve the old scalar header path exactly: scalar/scalar-payload Result result
and parameters, with its existing value modes. Only a newly admitted non-scalar
header MUST seed that function itself into the existing whole-body pure closure
before its expression sites are checked. Its entire body, all intermediate
types, effects/annotations, parameters/modes and transitive calls must pass the
same S030/S031 closed-value purity check, even if the helper is unused. An owner
or provider operation outside the matched subtree cannot hide behind an unused
private aggregate caller. Do not self-seed or narrow old scalar/Result callers;
they may still own resources outside their separately certified pure subtree.

Private status MUST come from actual admitted declaration authority. Normal
linking preserves Source visibility and canonical origins; package linking uses
the logical member's declared public flag. Omitted pub in implementation text,
a private generated worker name or internal remapping MUST NOT turn a public
logical contract into this private permission. This is trusted checked compiler
state, not an unforgeable internal metadata claim.

Existing site certification and ownership walk still check exact typed nodes,
constructors/projected bases, the expression-scrutinee profile (extended only
by S033), ordered
duties, policies, caller limits, producer/finalizer origins and budgets. This
rule itself adds no record-payload scrutinee; S033 separately extends that field
profile. It adds no owning header, public aggregate expression-
match entry, generic/default, scope/count/loop or provider permission. Numeric
and public-scheme purity defaults remain unchanged. Bare return-match controls
already normalize to statement-match returns; no syntax is introduced for them.

The expression join may now feed later ordinary local work in an eligible
private caller. Saving its complete selected value, overwriting that local and
returning the saved value MUST preserve independent snapshots. Existing fresh
vectors, complete return lanes, recursive guards, cleanup state and private call
transport provide this behavior; no Model, lowerer, Core instruction, grammar,
ABI or schema change is added.

The [proposal](../../surface/tests/resources/private-match-callers/PROPOSAL.md),
[manual histories](../../surface/tests/resources/private-match-callers/CASES.json),
[refusals](../../surface/tests/resources/private-match-callers/FENCES.json),
[conditional adoptions](../../surface/tests/resources/private-match-callers/ADOPTION-PROPOSAL.json) and
[qualification](../../surface/tests/resources/private-match-callers/QUALIFIED.md) distinguish true post-join local snapshot
work from already-normalized return matches. Only the exact old S030 aggregate-
result caller and S031 aggregate-parameter caller rows are eligible for additive
adoption after literal-pair qualification; original bytes/codes/receipts remain.
Public/mode/provider/owner/Result-record and scrutinee exclusions are not adopted.
Sixteen literal observations do not establish full padding, a native theorem,
performance, size, token or whole-agent gains.

<a id="s-outcome-033"></a>
**S-OUTCOME-033 - Closed record payload consumers under live owners.** An existing
certified resource match expression MAY consume a pure Source-produced Result
or named outcome whose alternative fields are scalar or validated closed scalar-
leaf copyable records. A record remains one logical payload, even when it spans
several words. Every alternative retains exact tag/arity/nominal checks, and
record payload bindings retain independent whole-value snapshots in their actual
arm scope. Owning, pending, physical/private-carrier and nested-outcome fields
gain no permission.

Elaboration, aggregate emission and ownership checks MUST use the same existing
match-field predicate. It admits scalar fields or a positive checked record
width at most 256 with no physical owning carrier, in a real resource graph or
the original map-free resource-free context. An environment containing only
owner/private-carrier mappings but no actual resources MUST NOT create this
record permission. Structural eligibility alone is not authority: existing
internally derived function/site/type/purity and ordered-duty certificates remain
mandatory, including recursively checked projected bases and exact actual
producer/finalizer origins and mappings.

The complete scrutinee keeps its existing closed outcome shape/width checks and
canonical tag, active-field and inactive-padding guards. It executes once; only
the selected arm executes after all arms are statically checked. A selected
record payload may be projected or passed to an already admitted S031 value
helper, preserving every lane and caller-independent snapshots. Ordinary Err0
remains data and selected raw traps retain existing cleanup/no-publication
behavior. Source/map/scalar observations do not independently reveal every
inactive padding word or exact helper-call count.

Pure library chains may already return record-bearing Result or named values
through ordinary statement bodies. This changes only the consumer payload gate,
not S032 caller headers: a private function with its own expression match still
cannot use a Result-record header. No record-payload provider ABI, public owner
entry, numeric/public default, effect/helper closure, policy/count/scope, type
shape, Model result permission, lowerer, Core instruction, grammar or schema is
introduced. Shared result admission remains the same; the earlier resource-record
result path already accepted the same validated record shape.

The [proposal](../../surface/tests/resources/record-payload-consumers/PROPOSAL.md),
[manual histories](../../surface/tests/resources/record-payload-consumers/CASES.json),
[refusals](../../surface/tests/resources/record-payload-consumers/FENCES.json) and
[qualification](../../surface/tests/resources/record-payload-consumers/QUALIFIED.md) separate ordinary statement consumers from
expression consumers under two ordinary or admitted keep duties. These are new
actors, not historical refusal adoptions. Effectful candidates retain the stronger
existing lexical resource/task gate; that is not new callee-effect traversal
coverage. Actual callbacks/liveness remain distinct from modeled custody. No
native theorem, performance, size, token or whole-agent result follows.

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
closed cells. Defining declaration plus exact nominal T remains the instance
key, regardless of returned Bool or auxiliary values, with all existing finite
request/instance/cloned-node budgets and conflict checks.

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
contracts. Bool arguments remain ordinary evaluated values. They MUST NOT create
new value-based specialization keys: the existing defining-declaration/exact-T
identity and finite request/instance/node budgets remain authoritative.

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
one definition and its canonical declaring package/module origin. Separate
ordinary types/members and multiple scheme rows MAY coexist in the interface;
existing finite budgets apply without a special scheme-count cap.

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
public-name exclusion and readonly/custody/scope/budget checks remain S008's.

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
Exact Source nominal/finalizer/live-duty identities, ordinary one-owner/signature
limits, module/scope/budget checks, no alias/reassignment and readonly edit/take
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
acyclic private relay calls. Declaration order and branch/call occurrence order
MUST NOT choose a different contract. Ordinary checking MUST validate every use
and branch against the resolved exact contract; conflicting nominals refuse
S_TYPE. An unresolved result refuses S_INFERENCE, even for an unused helper.
A bare numeric return or a conversion around its call MUST NOT invent a nominal
result default. Bare outcome tags likewise do not determine a complete identity.

This discovery precedes the normal checked body pass; it does not add speculative
body checking, generic requests or runtime inference. A helper result already
ground at that point MAY supply S-OUTCOME-022 arm-root evidence. That lexical scan
still does not infer helper bodies, and a later local use cannot rescue a local
unanchored literal-only match binding. Existing acyclicity, finite budgets,
guards, effects, custody, API closure and native entry rules remain unchanged.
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
constructor. Discovery reaches a fixed point under a hard 64-pass budget; the
ordinary checker then validates every use, payload, return and custody obligation.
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
**S-INFER-003 — Bounded numeric templates and public Source schemes.** A Source
function MAY explicitly declare one lexical numeric-domain binder with `[T]`. Every
parameter MUST have an explicit value contract: the binder, Bool or a closed
declared numeric domain. Its result MUST be exactly the binder except for the
S-INFER-007 fixed intrinsic Bool predicate profile. The body MUST
be ordinary pure Source code within the scalar/Result computation profile below.
Templates MAY be private or canonically public Source definitions. They MUST
NOT be provider, framed or forwarding declarations and MUST NOT declare effects. Owning, host/view, outcome/record and broader generic
boundaries receive no permission. Existing signed-domain/profile restrictions
remain. An unmarked private helper retains S-INFER-001/S-INFER-002 monomorphic
inference; two incompatible calls do not silently turn it into a template.

```vive
max[T](a:T,b:T)->T {
  if a<b { return b; }
  return a;
}
```

The binder is lexical, even beside an unrelated domain named `T`; free names
retain normal module resolution and visibility. Each call MUST allocate its own
fresh numeric T inference variable, shared only by that occurrence's binder-
typed argument positions and result context. Closed auxiliary positions MUST
retain cells anchored to their own exact declared Bool/domain contracts and MUST
NOT share the T cell. Private input discovery MUST preserve the same distinction.
Only a closed declared NumericDomain satisfies T; a closed Bool slot does not
make Bool a NumericDomain. Later ordinary context MAY determine the result.
Unresolved calls refuse
S_INFERENCE; incompatible nominals refuse S_TYPE even when bounds are equal.
There is no implicit conversion, type choice from a body literal or first-call
specialization. Closed names use ordinary module resolution and visibility:
unknown closed contracts refuse S_TYPE; known non-scalar auxiliary contracts
refuse S_UNSUPPORTED. Closed actuals retain exact nominal checks, even when
bounds coincide. No binder-typed input is required for the original binder-result profile:
existing zero-argument and result-only schemes remain valid when T is determined.
A S-INFER-007 Bool result supplies no numeric T context by itself. Actual arguments retain
ordinary eager source-order evaluation.

After caller constraints settle, intern each exact defining-declaration/closed-
nominal key and check every demanded instance as an ordinary closed body before
publication. Closed auxiliary contracts are fixed by the declaration and do not
add per-call instance-key choices. One valid instance MUST NOT mask another invalid body. Repeated
same-key requests reuse a checked instance but remain separate authored calls.
This is finite closed instantiation, not a proof for every possible future
domain. An unused private template refuses because it has no checked closed
instance. An unused public Source scheme MAY remain explicitly deferred after
the preflight below; dependent body typing is not universally established.
Direct ordinary callees MUST have explicit parameter contracts; instantiation
MUST NOT retroactively choose a helper's monomorphic input signature. Reachable
callees MUST be checked pure ordinary Source bodies with scalar parameters.
Intermediate expression types and ordinary helper results MAY additionally be
`Result[A,B]` when both exact payload contracts are scalar numeric domains or
Bool. Named sums, records, nested or owning Result payloads and outcome helper
parameters remain outside this template computation profile. Template parameters and binder/fixed-Bool results remain scalar;
S-INFER-007 adds no outcome generic signature.
Reachable bodies MUST have no external provider, framed, host, ownership or task
effect authority. Empty inferred effects alone MUST NOT excuse an explicit
nonempty effect annotation. Inspect the complete transitive callee closure,
including calls in every dynamically unselected match arm.

Public scheme authority MUST come from the canonical public declaration in the
resolved Source graph, including imported declarations whose local visibility
flag is hidden. Before admitting an unused public scheme, validate lexical
formals/locals, assignment targets, duplicate names, branch/loop scopes and
separate match-arm payload scopes;
resolve free calls and closed annotations in the defining module; require public
closure of fixed auxiliary contracts; and check supported scalar/Result shape, purity
and the original acyclic/depth-limited call graph. An unused definition MUST NOT
bypass unknown-name/type, visibility, provider or effect checks. This preflight
MUST NOT invent a representative domain or claim universal dependent typing.
Every demanded exact instance still undergoes ordinary body, literal/domain,
effect and call admission. Caller-private numeric domains MAY instantiate a
public scheme behind a closed concrete wrapper; equal bounds MUST NOT merge
nominal identities or export the caller-private type as a library contract.

The original resolved callable/template graph MUST be acyclic before expansion
and satisfy existing depth 12. At most 16 instances per template and 64 across the
checked graph, 16384 cumulative cloned syntax nodes and 4096 call requests are
admitted. Charge every match scrutinee, arm expression, arm and payload binding
toward cloned syntax, including dynamically unselected arms; discover their
calls and check their lexical scopes as well. Charge each request before
allocating its cell/evaluating nested actuals, and each instance before
cloning/checking. Existing emission expansion,
slot and instruction budgets remain. These are bounded safety policies, not
measured optima or compile-time guarantees.

Generated names MUST be unspellable as authored identifiers and MUST retain the
original declaration, binder substitution and requesting function/logical-source-label/sites.
Inspect adds `template_instance` only for generated closed functions. Structured
context retains one authored template body under `templates[name]`, with separate
closed signatures and request provenance; omitted-body selection remains.
Ordinary non-scheme syntax/inspect JSON keeps its existing shape. Public API
MUST describe schemes separately from concrete functions: one NumericDomain
binder, exact parameter/result relationships, fixed closed auxiliaries,
per-closed-instance checking and Source-only status. Inspect MUST retain checked
instance origins; public scheme context MAY select its one authored body even
with zero instances. Private original-template rich-context entry remains closed.
Original schemes and generated workers MUST NOT become native entries (S_ENTRY).
Header fingerprints describe headers; complete defining Source/dependency body
revisions MUST authorize instance reuse and edits. Equal API headers MUST NOT
authorize stale instance reuse. Concrete wrapper native authority stays unchanged;
generated code is not authored source. Normal authored-body editing and the bounded private package
route follow the separate qualifications below; generated clones gain neither
authored editing nor public generic entry authority. No new Core IR, ABI, generic native entry,
provider grant, semantic cross-nominal code sharing or proof is introduced.

The typed local below supplies its already known closed T context after ordinary
specialization. Its scrutinee has a closed scalar-payload Result contract;
matching does not infer T from an arm or identify equal-range domains:

```vive
pick[T](a:T,b:T,flag:Flag)->T {
  picked:T := match decide(flag) {
    Ok(value) => a;
    Err(error) => b;
  };
  return picked;
}
```

All arms MUST retain exact nominal, tag, arity, constant and scope checking in
each demanded closed instance. Existing S-OUTCOME-016 selected-arm execution,
vacant result place and conservative join apply. An unused public scheme still
has deferred dependent body typing after its lexical/call/purity preflight;
preflight neither chooses a representative T nor proves every future instance.
The [complete example](examples/numeric-template-matches.vive),
[frozen packet](../tests/inference/numeric-template-matches/RECOMMENDATION.md)
and [qualification guide](../../surface/tests/inference/numeric-template-matches/QUALIFIED.md) retain the bounded extension
separately from the original template and match-value studies.

At implementation/tools `e0d146031`, the all-five build exits 0 in 48.872473 seconds and 56 focused methods exit 0 (4.158 unittest seconds). At runtime source `5b8a7974d` with the same tools and frozen packet `4fb0b92e7`, all 108 commands exit 0, with 28 Reference and 56 native observations across seven independent histories, both call modes and O0/O2. Sixteen owned executables are retired. Four histories select values; three invalid-input histories qualify existing export guards, not selected-body arithmetic traps. Public zero-instance admission and negative preflight cases are Source checks, not runtime generic proof. A separate fresh full at `5b8a7974d` with compiled `e0d146031` passes 2,946 methods with zero failures/errors/skips: actual test and supervisor exits 0, 368.463 unittest seconds / 371.337999 supervisor seconds. Its per-test ledger is retained. This does not establish the cause of the historical incomplete run under #459, whose original receipt remains unchanged.
No new Core instruction, generic runtime representation, native entry, ABI,
provider grant, owning-duty join, native theorem or performance claim follows.

The [public Source scheme packet](../tests/inference/public-numeric-schemes/CONTRACT.md)
and [design](../design/public-numeric-schemes.md) extend canonical Source reuse
without qualifying public compiled-package/interface/archive scheme transport.
S-INFER-005 separately adopts the self-contained all-T artifact profile, with
the S-INFER-006 intrinsic Bool input and S-INFER-007 fixed-Bool result
extensions; other public package scheme closures remain excluded.
The original private public-boundary refusal and all earlier receipts remain
historical; [explicit adoption](../tests/inference/public-numeric-schemes/ADOPTION.json)
records the additive admission. Qualification remains separate in the
[reviewed guide](../../surface/tests/inference/public-numeric-schemes/QUALIFIED.md). No qualification counts are supplied by this edition
preparation; private all-T, auxiliary, arithmetic and effectful-actual evidence
keeps its original pins and does not automatically qualify public reuse.

The [closed scalar auxiliary packet](../tests/inference/private-numeric-generics/auxiliary/CONTRACT.md)
adds explicit Bool/numeric-domain value positions without changing the binder,
result, monomorphic helpers, purity, graph or budgets. Its independent expectations
were frozen before implementation. Qualification is recorded separately in the
[auxiliary guide](../../surface/tests/inference/private-numeric-generics/auxiliary/QUALIFIED.md). Existing all-T, arithmetic and effectful-actual
results retain their original revisions and do not automatically qualify this
extension. No Core IR, ABI, grant or native-proof change follows.

The [independent packet](../tests/inference/private-numeric-generics/CONTRACT.md)
and [selected decisions](../tests/inference/private-numeric-generics/DECISIONS.md)
retain the original forecast. Count/Byte/Twin request three distinct nominal
instances through six authored calls, four for Byte; this is provenance, not
machine-call counting. Original Core scalar-provider control refuses S_LIBRARY
because it lacks the required Result protocol. The [additive control correction](../tests/inference/private-numeric-generics/CORE-CONTROL-CORRECTION.json)
retains all original files/oracles and adds explicit Result bindings/wrappers;
no checker is weakened. PhaseA `dc74ca7`/`8ab10` build0/seven focused methods0
qualify only parsing and deliberate execution refusal. That refusal is separately
superseded by the complete instance mechanism, preserving its original history.

The first all-five-tool build at `2ccfa9f4b` passes with exit 0 in 285.035348 seconds.
First focused 17 fails on test-fixture punctuation/logical-source-label
assumptions; corrected 60 at `fb4066f17` passes with exit 0 in 1.093 unittest seconds.
Corrected tools `b4275df545fc8ec3cd4b06fa0b1bd64959610aba` build with exit 0 in 69.056237
seconds. Two request-boundary methods at `1a3a76d22` pass with exit 0 in 0.145 seconds; four
instance/clone-budget methods at `9d626d663` pass with exit 0 in 0.118 seconds. These finite
API checks distinguish 16/17 instances per template, 64/65 per graph,
16384/16416 cloned nodes and4096/4097 requests without emission-budget claims.

The first runtime receiver records five successful child commands, then exits1
before Reference/native because the corrected Core control's whole-module API
includes its auxiliary private Code domain. That receipt is preserved. Full
module APIs differ; the corrected receiver independently checks fifteen actual
selected-entry contracts equal across the three treatments rather than hiding
the protocol's extra Source/cost. At `9d626d663ecf0c79ea48c7e43152b4c418f16c2d`
with tools `b4275df54`, the [qualified evidence](../../docs/research/results/private-numeric-templates-linux-20261117.json)
passes all 297 commands, 48 Reference/96 native observations. Eight literal
histories are repeated through three treatments, both call modes and O0/O2;
these are not 48 new histories. Thirty native cells/sixty executable ELFs are
retired and absent (941688 logical/983040 allocated bytes). The first new full
regression passes 2906 methods at that same source revision (503.850 unittest/
507.850423043 supervised seconds, process exit 0).

Original-template context selection refuses E_ENTRY and callable API selection
refuses S_ENTRY. The [normal authored-body editor](../tests/inference/private-numeric-generics/normal-tools/QUALIFIED.md)
separately passes two Source-only methods at `628909f46` with tools `a6741efa`
(0.118 seconds). Invalid255 fails validation without publication; a valid min
body updates only authored Source, rejects an old revision, and restores exact
original bytes/revision. Every demanded instance is revalidated. Generated names
refuse inspect/apply E_ENTRY and remain non-public API entries. The original
private template MAY be selected by normal edit.inspect/apply; rich context
still selects a concrete public function and shows one authored template body.
No edited-min Reference/native behavior is credited to this editor run.

A scalar package implementation unit MAY contain the same private templates;
bodyless interface template declarations remain excluded. Public artifact
definitions require the separate S-INFER-005 profile; broader public template
signatures remain excluded from this private route. Its
binder MUST remain lexical through headers, local annotations and conversion
calls, including beside a global domain of the same spelling. Free names retain
existing package resolution/privacy. The shared ordinary Pipeline checks each
closed instance. Private physical workers use an injective Core-safe encoding
of internal instance identities; this grants no authored identifier or generic
ABI. Existing concrete public wrappers remain the only exported contracts.

The [private package qualification](../tests/inference/private-numeric-generics/package/QUALIFIED.md)
uses the additive packet `b513117bdc419025a4e7856d51776fb0524e2e19`.
First code `dcab1931c` builds all five tools with exit 0 in 77.488262 seconds;
first focused 19 fails on two invalid `$` physical-worker identifiers. Corrected
`d07cf02f6065753a176f1b3c3cc90e6023780eca` builds with exit 0 in 10.147651 seconds,
and corrected 19 passes in 1.179 seconds. Core's identifier policy is retained.
At `e278385b2e2ddcb9c0ca6f17f56f6728e1724a4f` with tools `d07cf02f6`, the
[package evidence](../../docs/research/results/private-template-packages-linux-20261117.json)
passes all 22 commands and 10 Reference observations: cold/warm admission;
max result 2/min result 0/body restore 2; caller Byte result 255; restored Count input 255 gives ordinary
`err`/null, followed by valid result 2; global-T shadow gives Count 2/Byte 255; final
restore result 2. One candidate cache is reused across these edits. Cache statistics
and interfaces are observational, not a frozen hit-count/schema oracle. Source
is exactly restored; two owned caches are retired and absent (1690664 logical/
1695744 allocated bytes).

This package slice qualifies Source/Core/Reference and bounded cache invalidation,
not native packages, archives or corruption resistance. The standalone full 2906
remains pinned to `9d626d663`, before these additions and later Core integration;
there is no fresh full-suite claim. No argument-order/entry-timing observer,
native overflow matrix, fresh SDK provenance, native refinement, binary-size/
performance or complete agent-task token ratio is established.

`view` grants read access without custody; `edit` grants exclusive mutation without an implicit ownership transfer; `take` transfers custody. An omitted mode is legal for copy values. A non-copy parameter requires a boundary mode. Ordinary call sites infer the declared mode and MUST NOT repeat a capture or state machine merely to restate a known signature.

In a checked Core library procedure, `val name:word` lets the procedure change its own copy while the caller retains the original word on success or refusal. Surface calls continue to use the declared parameter modes and evaluate their arguments in source order. [Core word inputs](../../core/spec/SPEC.md#vc-007)

Results may name a closed sum or spell a closed row of tagged alternatives:

```vive
submit(take request: Request)
    -> Applied(Receipt) | Refused(Request) | Unknown(Pending);
```

This bodyless sketch denotes an interface requirement. `Refused` returns the original request's custody. `Unknown` returns a recovery obligation. Tags of an anonymous result row are unique, and row compatibility requires the same tags and payload contracts. A named sum remains nominal; identical layouts do not merge its identity with another sum.

`Result[T,E]` is a library sum with `Ok(T)` and `Err(E)`. Postfix `?` unwraps `Ok`; on `Err` it returns the error through a compatible enclosing `Result`, after required scope cleanup. It does not catch traps, discard owners or guess an error conversion. Other outcome rows require exhaustive `match` or a declared library adapter. A wildcard may ignore only payloads that can legally be discarded.

**S-RESULT-001 - Returned scalar alternatives.** The implemented subset accepts `Result[A,B]` return contracts, with each of `A` and `B` either `Bool` or a declared numeric domain. A return MUST construct `Ok(payload)` or `Err(payload)` with exactly one payload matching its arm's nominal contract, forward a call under S-RESULT-002, or return a same-contract local under S-RESULT-004. A constructed payload is evaluated and checked before publishing either output; nonselected branches are not evaluated. A constant contract violation rejects the source; a dynamic violation traps. All ordinary paths MUST return. Constructor spelling is contextual when a complete Result contract is expected by a return, annotated binding, Result assignment or explicitly typed private outcome parameter; existing scalar functions named `Ok` or `Err` keep their ordinary call meaning elsewhere, including inside a payload. The API result is `{"Result":["A","B"]}` and selected API retrieval includes both arm contracts. Changing a body alone does not change that interface fingerprint.

**S-RESULT-002 - Forwarding a scalar Result.** `return helper(args);` MUST call a known function with the identical `Result[A,B]` contract: both arm types match nominally, without widening, renaming or error conversion. Arguments follow ordinary arity and left-to-right evaluation rules. Private helpers may additionally receive copyable outcomes under S-OUTCOME-005 and S-INFER-002; scalar inference is unchanged. The helper's ordinary tag and payload become the caller's return unchanged; an argument or helper trap publishes neither caller output. Forwarding is terminal and participates in the same acyclic call graph and compiler budgets as scalar calls. Public input guards run even when the helper's selected branch does not use that input. Inline and shared lowering have the same observable contract.

```vive
module example;
domain Count = 0..10;
domain Error = 20..21;
choose(n:Count) -> Result[Count,Error] {
    if n == 0 { return Err(20); }
    return Ok(n);
}
pub route(n:Count) -> Result[Count,Error] { return choose(n); }
pub recover(n:Count) -> Count {
    match choose(n) {
        Ok(value) => { return value; }
        Err(_) => { return 0; }
    }
}
```

**S-RESULT-003 - Exhaustive scalar Result matching.** `match helper(args) { Ok(value) => { ... } Err(error) => { ... } }` evaluates a known scalar-Result helper call once and executes only its selected arm. The scrutinee MAY instead name a Result local; it reads that local's current value once. There MUST be exactly one `Ok` and one `Err` arm, in either order. Each pattern has one scalar payload binding, whose nominal type comes from that arm of the Result contract. The arm receives a scalar snapshot: reassigning the matched local inside the arm does not change its bound payload. The binding exists only inside its arm and may shadow an outer name. `_` discards that scalar payload without binding a name; a catch-all arm is outside this subset. All arms are statically checked even when a particular input selects only one.

The match is a statement. An arm may assign an outer scalar or Result binding, return, continue, break or fall through under the ordinary scope and loop rules. A function still requires a return on every ordinary path. Argument evaluation and helper execution retain their trap behavior: a trap does not enter the `Err` arm. The match may appear in scalar-returning or Result-returning functions and obeys the existing call-depth, expansion and source budgets. It introduces no resource cleanup, error conversion or public ABI change.

**S-RESULT-004 - Copyable Result locals.** A local MAY store `Result[A,B]` when both alternatives carry scalar contracts. A helper call or another Result local supplies the complete inferred contract: `saved := helper(n); copy := saved;`. A constructor requires an explicit expected contract, as in `saved:Result[Count,Error] := Err(0);`. The checker MUST NOT invent the unselected payload type from a constructor without context. An ordinary scalar function named `Ok` or `Err` remains a function outside Result constructor context.

Assignment replaces both tag and payload and requires exactly the same nominal alternative contracts. `saved = Ok(n);` uses the existing binding's contract; `saved = saved;` preserves the value. Copying creates an independent value, never an alias to the source binding. A Result local MAY be returned under an identical Result contract or matched repeatedly. A binding is initialized before entering scope; a shadowing initializer sees the outer binding. Existing lexical, return-coverage and loop rules apply. Results cannot be silently lifted from scalars or used as scalar operands/arguments.

```vive
pub remember(n:Count) -> Result[Count,Error] {
    result := choose(n);
    saved := result;
    result = Err(20);
    return saved;
}
```

The compiler represents these locals with internal tag/payload slots and ordinary Core control flow. Calls and constructors can write directly to destination slots; copying requires no heap allocation, hidden runtime object or new Core instruction. Both zero-valued alternatives remain ordinary values, distinct from traps. This rule applies only to copyable scalar payloads and grants no permission to copy resources.

Core-library outcome-valued parameters, nested payloads and general pattern matching remain unsupported by the development compiler. Explicit public copyable inputs follow S-OUTCOME-006. Resource payloads are restricted to the immediately matched S-OWNER-001/002/003 profiles. Outcome expressions are admitted as complete bindings, assignments, returns, match scrutinees or copyable arguments under S-OUTCOME-005/006; scalar Results may be operands of S-RESULT-005. Scalar helper calls in a payload are supported. Bounded matching does not conflate a returned error with a trap.

<a id="s-result-005"></a>
**S-RESULT-005 - Exact-error scalar propagation.** For an operand with the complete contract `Result[A,E]`, postfix `?` evaluates that operand once. `Ok(value)` yields a scalar snapshot of `A`. `Err(error)` immediately returns the same error from the containing function, which MUST return `Result[B,E]` with the identical nominal error contract; `A` and `B` may differ. Error zero is an ordinary error. An inlined callee returns to its own continuation, not its caller's enclosing return. A trap bypasses both alternatives and publishes no caller output.

Postfix propagation binds more tightly than unary `!` and binary operators. Existing left-to-right evaluation and Boolean short circuiting apply; a skipped operand is not evaluated. Calls and typed Result locals provide complete operand contracts. A bare `Ok(...)` or `Err(...)` still needs an explicit matching contract and cannot infer its other payload from `?`. Named sums do not acquire Result behavior from similarly named alternatives. Scalar operands, another `?` on the unwrapped scalar and implicit error conversion reject. This bounded rule adds no resource scope or cleanup. The [independent corpus](../tests/propagation/README.md) and [reference/native evidence](../../docs/spec/results/surface-propagation.json) retain their actual freeze, fixture-correction and replay revisions.

<a id="s-outcome-001"></a>
**S-OUTCOME-001 - Closed nominal scalar outcomes.** The implemented subset admits a nonempty declaration such as `sum Outcome { Ok(Data), Read(Data), Cleanup(Data), Both(Data,Data) }`. Alternative names MUST be unique; each carries zero to three payloads, each either Bool or a declared numeric domain. `_` is reserved for discarding individual pattern payloads. Different sum names remain different contracts even when their alternatives and layouts coincide. Generic sums, records, nested outcomes and recursive layouts are outside this profile. Resource payloads have the separate S-OWNER-002/003 direct-match restrictions and are never copyable scalar outcomes. Private copyable outcome parameters are implemented under S-OUTCOME-005; S-INFER-002 allows exact missing input contracts to be inferred.

A helper MUST NOT have the same name as an alternative of its own outcome return type. Such a declaration rejects with `S_DUPLICATE`; the helper must be renamed. This rule also applies to `Ok`/`Err` helpers returning Result and corrects previously accepted source whose meaning could change after adding a binding annotation. Ordinary scalar helpers and domain conversions retain their contextual call meaning.

<a id="s-outcome-002"></a>
The three-field copyable extension can retain an operation error and two
independent ordinary finalization errors without encoding absence as an error
value. Zero remains a valid error payload. The tag distinguishes alternatives;
all inactive words MUST be zero. Constructors, copies, inferred private inputs,
assignment and matches preserve the complete resolved field order and nominal
contracts. A trap in any payload, including the third, publishes no output.

Three is the bounded development support envelope, not a production arity
commitment. S-OWNER-002/003 still admit only one owner plus at most one scalar per
alternative: wider owned outcomes MUST reject. The Core-library output bridge
still binds scalar `Result` payloads. This adds neither simultaneous owners nor
automatic ordinary finalization, and leaves the existing modeled-trap/Core Fault
boundary unchanged. The [three-cause corpus](../tests/structured/three-causes/README.md)
retains all eight ordinary outcome combinations, zero causes, copying, inactive
words and third-field traps, with [separate replay evidence](../../docs/spec/results/surface-three-causes.json).

**S-OUTCOME-002 - Construction, forwarding and local values.** A constructor requires the expected return contract, an annotated/assigned binding contract or an explicitly typed private parameter contract under S-OUTCOME-005. Its payload count and nominal scalar types MUST match exactly; a nullary alternative is constructed as `Ready()`. An unannotated constructor does not infer its contract from a later use. A helper call or local copy supplies a complete contract. Returning, copying or assigning between distinct sum names rejects without implicit conversion. Copies are independent scalar values, and assignment replaces the complete alternative. Payload expressions evaluate left to right and retain their ordinary constant rejection and dynamic trap behavior. Existing acyclic call, source, expansion and slot budgets apply.

<a id="s-outcome-003"></a>
**S-OUTCOME-003 - Exhaustive named-outcome matching.** A match evaluates one outcome local or helper call once and handles every declared alternative exactly once, in any arm order. A nullary pattern is `Ready`; a payload pattern such as `Failed(first,last)` MUST contain exactly the declared number of bindings. `_` may discard one scalar payload; no catch-all arm is admitted. Duplicate names within a pattern reject. Each bound payload is an arm-local scalar snapshot and may shadow an outer binding. Mutating the matched value does not change those snapshots or select another arm. Every arm is checked, and ordinary return, scope and loop obligations remain. A trap bypasses the arms.

<a id="s-outcome-004"></a>
**S-OUTCOME-004 - Callable outcome transport.** A named outcome uses one tag word followed by as many scalar words as its largest alternative. Tags are zero-based declaration indices, and every construction resets inactive payload words to zero. A wholly nullary sum therefore publishes only its tag. Every alternative takes Core's ordinary success exit. A private failure transports a Surface trap without publishing any caller output, including when evaluation of a second payload traps. All output pointers retain Core's distinct, aligned and writable requirements. Outcome-valued standalone entries remain unsupported, while scalar standalone clients may consume an outcome helper.

This is a development callable contract, not a production layout freeze. Named sums add no Core instruction, heap object, Rust wrapper or resource cleanup. Foreign outcome inputs remain unsupported, so valid tags are an internal construction invariant. The [frozen corpus and focused contract](../tests/structured/README.md#focused-paired-spec-input) and [retained replay summary](../../docs/spec/results/surface-structured.json) distinguish the original 624-case oracle, later holdouts, merged-Core replay and declaration-only fix. Their Git bases are not relabeled as this edition's Core pin. The pure `combine` fixture establishes value composition; resource finalization and event order retain their separate policy and tests.

<a id="s-outcome-005"></a>
**S-OUTCOME-005 - Private copyable outcome parameters.** A private Surface
function with a body MAY declare an input such as `work:Result[Value,Error]` or
`report:Report`, where the named outcome has only the scalar payloads admitted
by S-OUTCOME-001. Its complete exact nominal contract MUST be supplied by an
annotation or determined under S-INFER-002. Outcome parameters are copy values
and accept no `view`, `edit` or `take` mode. Explicit public inputs follow
S-OUTCOME-006. Bodyless Core-library outcome prototypes and nested or resource
payloads remain outside this profile.

A call evaluates its arguments once, left to right. Before evaluating the next
argument, it snapshots the complete current tag and payload words of each
outcome. The helper receives an independent local value: replacing a parameter
MUST NOT mutate its caller or another parameter, even when the same value is
passed twice. Constructors receive the corresponding parameter's closed
contract; arguments are not implicitly lifted or converted. Scalar arguments
retain their existing inference and guard rules.

```vive
choose(work:Result[Value,Error], fallback:Result[Value,Error]) -> Result[Value,Error] {
    match work {
        Ok(_) => { return work; }
        Err(_) => { return fallback; }
    }
}
```

Parameter locals support the same exact-contract assignment, matching, return
and scalar Result propagation as other copyable values. A helper's `?` returns
from that helper only. A trap retains the containing caller's trap continuation;
when S-OWNER-001 has a live owner, its selected modeled-trap finalizer still runs
exactly once. Passing an outcome grants no custody or cleanup authority, and
ordinary finalization/error combination stays explicit.

Inlining copies the value into private slots; shared lowering flattens each
value into its tag and payload word inputs in argument order. Both forms use
existing Core instructions and admission. Public input transport, selected API
fingerprints and source/slot/expansion budgets are unchanged. The
[independent corpus and later holdouts](../tests/parameters/README.md) and
[recorded full-flow evidence](../../docs/spec/results/surface-parameters.json)
cover both strategies, helper isolation and the unchanged owner-policy oracle.
They establish neither general native correctness nor the token-efficiency gate.

<a id="s-outcome-006"></a>
**S-OUTCOME-006 - Public copyable outcome inputs.** An ordinary public Surface
function MAY take explicitly annotated scalar-payload Results or closed named
sums. S-MODULE-002 requires public payload domains and public sum declarations
at module boundaries. Equal payload ranges or layouts MUST NOT erase nominal
identity. Value copies, parameter replacement, left-to-right argument snapshots
and exact contracts follow S-OUTCOME-005. No owner, nested outcome, access mode,
public input inference or Core-library outcome parameter is admitted by this rule.

A callable export flattens inputs in parameter declaration order. Scalars occupy
one word; an outcome occupies its declaration-order tag followed by enough words
for its largest alternative. Result uses tag 0 for Ok and 1 for Err, with one
payload word. A wholly nullary sum occupies one tag word. Each input MUST validate
before the function body executes, even when the body ignores it: the tag is in
range, each active payload satisfies its exact numeric domain or Bool 0/1, and
every inactive padding word is zero. Invalid input is a trap, not an ordinary
Err; no caller output is published. Error zero remains an error. Existing output
ordering, zero inactive output words and scalar-only signatures are unchanged.

`check`, `api` and both `emit-core-export` call strategies admit these contracts.
Standalone `emit-core`, `run` and `build` MUST reject an outcome-bearing input or
result with S_UNSUPPORTED. They do not implicitly flatten a JSON value. Public
API parameter types use the existing vocabulary: scalar/named types by name,
Result as its structured pair of payload contracts. Complete and selected APIs
MUST include input-only sum definitions and required payload domains, excluding
unrelated private/imported definitions. Alternative order affects the fingerprint
and transport; body edits may preserve the API while changing source revisions.
S-MODULE-004 forwarding can leave these outcome arguments unbound.

The [independent contract and corpus](../tests/public-outcomes/README.md) retain
79 cases frozen before implementation, four specific historical promotions and
two later valid promotion holdouts. At `8e9c8718`, with Core tools from `06a1e940`,
Clang/GCC each pass 182 Reference and 546 native observations, eleven source
refusals, three standalone refusals and six admitted mutation controls. All 56
sanitizer execution batch logs are empty. Initial failed attempts and the
independently justified promotion correction remain distinct in the
[retained evidence](../../docs/spec/results/surface-public-outcomes.json).
This is finite word-boundary evidence, not public resource custody, a compiler
proof, a native proof or a token-efficiency result.

<a id="s-outcome-007"></a>
**S-OUTCOME-007 - Refutable scalar local bindings.** The development profile
admits `Ok(n) := helper() else { return Err(0); }`. The selected alternative
MUST belong to the RHS's independently closed Result or named-sum contract,
with at least two alternatives. All payloads of every alternative MUST be
numeric domains or Bool. Flat unqualified patterns bind exact-arity names or
`_`; a nullary pattern uses its bare tag. There is no semicolon after the block.
Without `else`, `name := expression;` retains its ordinary binding meaning.

Evaluate the RHS once using existing snapshots, traps and produced-alternative
payload guards. Validate discarded and mismatching produced payloads too; do
not inspect other alternatives' vacant fields. A mismatch executes the explicit
else policy. This adds no implicit error conversion and does not broaden `?`.
RHS and else see the prebinding environment. Successful names enter the same
enclosing lexical block afterward, with ordinary duplicate, shadowing, assignment
and lifetime rules. They are unavailable in their own RHS/else unless an outer
binding already supplies that name. Discards create no binding.

Every else path MUST structurally return or use valid enclosing-loop break or
continue. Exhaustive if/match paths may establish this; fallthrough and an
apparently infinite loop do not. Otherwise reject with S_CONTROL. Normalize
checked bindings to existing matches with one continuing selected arm; fresh raw
fallback clones use a cumulative 8192 syntax-node budget before allocation.
Nested expansion does not reset that budget. Oversize/deep expressions reject
with S_LIMIT rather than escaping as an implementation recursion error.

Owner payloads (S_RESOURCE), VariantCall-backed outcomes (S_UNSUPPORTED),
and one-alternative sums (S_MATCH) remain excluded. Separate unmarked scalar
pattern helpers MAY coexist with resource-scope functions. Preserve their
qualified raw syntax before private scope preparation; then recheck the entire
program with fresh ordinary binding/type state. Retained-owner and ambient
custody duties still apply.

A root-defined function MAY combine one scalar Result pattern with one private
`using` acquisition:

```vive
using keep h := open_reader();
Ok(v) := read_reader(h) else { return Err(0); }
done := close_reader(h)?;
return Ok(v);
```

The calls retain their declared acquisition, read and consuming-finalizer
contracts. The fallback explicitly maps the read error to0; keep/replace still
controls a subsequent cleanup refusal. Both statements MUST occur directly in the function's
authored block, with the pattern after the marker. Scalar and fallible prefixes,
retained Result locals, either Result tag, discarded payloads and successful
fallback recovery after explicitly consuming the owner are admitted. A typed
explicit consuming operation in the prefix rejects with S_SCOPE at that call,
including a conditional consume followed by return. A typed taking/transition
pattern RHS also remains outside the retained-call slice. Newly mixed functions admit
at most one simultaneously live Source owner; this is not a total-acquisition
limit or a restriction on existing nonmixed functions. Calls to typed
owner-producing helpers while an owner is live are outside this slice. Ordinary
type and custody failures retain precedence over new profile restrictions.

Newly mixed functions exclude named sums, loops, imported mixed bodies and
explicit Core targets/instances. Existing view/host/pending-resource exclusions
remain. Before-marker and nested-block patterns reject at their pattern tags;
a second pattern rejects at its tag. These are initial admission limits, not
permanent S0 restrictions. No ordinary error may be converted into successful
admission by the private planning phase.

Capture pattern identity within the actual parsed program. After ordinary
private checking, rebuild the actual immediate list's remaining continuation
exactly once inside the selected ordinary match arm. Preserve original name,
duplicate and constructor rules before moving that tail. Final admission MUST
reconstruct fresh ordinary syntax and re-run full custody without the planner's
prospective failure callback. Do not retain private Binding/Type state.

Count raw syntax of every pattern-bearing function cumulatively before any
helper snapshot allocation: more than 8192 nodes rejects with S_LIMIT. Snapshot
only unmarked helpers. The final shared 8192-node scope budget charges their
privately normalized nodes and all reconstructed mixed continuations/cleanup;
restoring smaller raw syntax MUST NOT bypass it. The independent pattern budget
above remains. Exact admitted8192/refused8193 controls and preserved older
cumulative controls are in the [same-function packet](../tests/pattern-in-scope/README.md).
This adds no Core instruction, carrier, cleanup policy, ABI or native theorem.

Source-only component coverage uses retained controlled provider declarations.
Real provider admission, Reference/native histories, normal CLI/editor behavior
and complete-agent efficiency remain separate gates. Owning-variant/transition
closure tests are explicitly typed-metadata controls, not matched native proof.

The [frozen trial](../tests/pattern-bindings/CONTRACT.md) and its separate setup
correction retain original failures and exact expectations. The [finite replay](../../docs/research/results/surface-pattern-bindings/summary.json)
passes 43 literal histories through candidate/control and inline/shared: 172
Reference/344 native observations, eight builds. All 28 Source refusals and four
admission controls pass; a separate four-provider replay closes the original
fixture-guard gap without relabeling the original run. Final Python regressions
pass 1459 tests. Produced-provider, observable call-count, complete tool/edit and
fair-cost gates remain open. The [small example](examples/pattern-bindings.vive)
is source-checked; it is not an additional runtime cohort.
No production syntax freeze, runtime-overhead or token-efficiency win follows.

The separate [composition contract](../tests/pattern-scope-composition/CONTRACT.md)
was frozen at `bae5e3e6d` before implementation. Its explicit migration adopts the
old unrelated-function example; the original rejection packet and receipts stay
unchanged. Source-only regressions pass, including ordinary custody, imported
constructor identity and both shared budget boundaries. The separate normal
[composition replay](../tests/pattern-scope-composition/results/summary.json) at
`7c1d1be3e` passes 809 actors, 102 Reference and 204 native observations; all 52
binaries are retired. Its independent saved reader passes both Python modes and
nine corruption groups per mode. All 2287 runtime evidence members standard-restore
with exact bytes/modes. These are informed finite checks, including actual Reader
and explicitly selected WordGroup providers. The separate
[followup gates](../tests/pattern-scope-composition/results/followups-summary.json)
at `28c6c4f13` pass 157 optimized-product commands and 58 normal CLI/edit commands
per Python mode. Complete Core/maps, snapshots and C permit historical runtime
reuse; those comparisons add no new native observations. A separate run at
`ce8f67934` adds ten Reference/14 native module/actual-edited-file observations
and retires six outputs. Normal Source execution, saved-reader optimization,
optimized products and these new finite runtime observations remain distinct.
The earlier scalar replay is not relabeled as evidence for this combination.

Core accepts a final standalone `?` on a fallible instruction. It returns the declared `err` slot context without synthesizing cleanup; that context must already meet the procedure's return obligations. This Core shorthand does not implement Surface's `Result` operation or its scope cleanup. Surface postfix `?` is separately implemented by S-RESULT-005; resource cleanup and the broader outcome connector remain pending.

A frontend that emits a direct Core call can rely on Core omitting an unreachable ordinary refusal edge when the resolved nonempty local body contains no `return err`. Byte-window preflight can still refuse before entry, and a modeled fault still unwinds. Surface Result tags and declared outcome contexts keep their existing meaning. [Core outcome rule](../../core/spec/SPEC.md#vc-003)

## Ownership and finalization

<a id="vc-004"></a>
### VC-004 - Custody survives every path

Each live non-copy obligation has one accountable owner. A move changes that owner without changing the resource's identity. A supported return must finalize through an admitted transition, transfer responsibility or return an owned retry/pending value. The checker MUST reject an abandoned obligation; losing a variable or reclaiming memory is not evidence that an external operation completed.

**Candidate general scope policy.** `using name := acquire()?;` installs the library's admitted lexical cleanup policy immediately after successful acquisition. Ordinary owning bindings still have terminal duties; `using` selects automatic scope handling rather than weakening those duties. Moving or consuming the resource removes that scope's obsolete cleanup action. Acquisition failure creates no fictitious owner.

Cleanup follows dependencies. Reverse acquisition order is the ordinary nested case, not the definition for arbitrary graphs. Fallible cleanup must fit the enclosing outcome/effect contract. The library states whether failure consumes local custody, returns a retry owner or returns a pending obligation, and how primary and cleanup errors combine. S0 imposes no universal cleanup-error wrapper. The implemented bounded spelling
below requires an explicit `keep` or `replace` policy and omits the acquisition
`?`; the general spelling in this paragraph remains a candidate.


<a id="s-loan-007"></a>
**S-LOAN-007 - Copied numeric query references at resident calls.** A private
registered resident producer MAY adapt at most one additional explicit numeric
Source value parameter to an actual retained readonly Core ref<word> input.
Its exact formal name and physical index MUST agree with normal checked input
mapping. Intrinsic Bool, inferred, record, host, resource and non-value inputs do not
qualify. The genuine closed-word frame MUST retain every input on both ordinary
exits without input loans; other inputs remain the one exact parent reference
and previously admitted scalar words. The fresh success-only ref<word> result
MUST borrow solely from that original parent, never the query snapshot, an
alternative origin or a paired origin. All existing role, module/finalizer,
producer, call/binder, parent-duty and live-arm certificates remain mandatory.

After ordinary Source argument evaluation and guards, lowering MUST copy the
numeric value into an independent temporary word home and open ref.local over
that home. It MUST NOT borrow the caller's scalar binding directly. On BOTH
ordinary Core exits it MUST drop the temporary query reference and then its
word home BEFORE entering either Source arm or running its guards. The result
remains live only because its checked origin is the owner. Existing resident-
then-owner-adapter closure/cleanup follows unchanged. Complete emitted Core
admission remains mandatory; dropping a word home while its query reference is
live MUST refuse. No query reference or home is exposed as a Source value.

CallPlan.wordViews records only this checked physical input index and defaults
to empty; inquiry omits it when empty, preserving existing plan output. This is
not Source address syntax, a general reference conversion, mutable/escaping
borrow, resource/helper/purity/loop permission, or a Core/native ABI change.
Arbitrary provider-internal hard faults remain at the existing checked Core and
trusted native boundary; ordinary-edge cleanup is not a general fault-unwinding
theorem.

The ordinary std.hashmap module MAY use this adapter privately for map_get[word,
word] behind public get(view map:Map,key:Key)->Result[Value,Empty]. Empty is an
exact singleton domain; returned Value is copied through existing certified
resident-return rules. The [qualification](../../surface/tests/resources/scalar-reference-residents/QUALIFIED.md) reuses five exact old
hash-map case/input/output objects with zero new histories. Additional empty,
present, missing/MAX, duplicate-value and scalar-snapshot assertions are new
observations within those histories, not a new independent output corpus.
The earlier five-operation library and failed/malformed controls retain their
original pins. No arbitrary key-family or native lifetime proof follows.

<a id="s-loan-006"></a>
**S-LOAN-006 - Copied scalar-leaf record returns.** S005's certified retained-view
return result MAY also be a validated closed Source record, including nested
records with scalar/Bool leaves, nonzero flattened width at most 256 and no physical
Core carrier. The existing copyableRecordShape predicate supplies this shape;
exact nominal/site/parent/custody certificates and the complete word snapshot,
Aggregate.guardValue, resident/adapter closure and publication ordering stay S005's.
This is a Model result-predicate extension, not new lowering or an output ABI.
Result/outcome record payloads, nested outcomes, owning/borrowed/host/view leaves
and all other S005 parent/control/escape restrictions remain excluded.

The [record qualification](../../surface/tests/resources/resident-record-returns/QUALIFIED.md) has five NEW record-output behaviors:
three numeric input tuples overlap earlier scalar guards, two nested-mode tuples
are new, and zero old case/output objects are reused. Every returned field is
observed after parent replacement/get. Only the earlier S005 direct record-result
negative is adopted; other fences and frozen vendors retain their original scope.
No Core/ABI, general loan, performance or native lifetime theorem follows.

<a id="s-loan-005"></a>
**S-LOAN-005 - Certified copied returns from retained resident arms.** A value
return inside a lexical resident Ok arm MAY terminate its function only with a
checked certificate for that exact return statement, active producer/role/binder,
parent DutyId and result type. The sole live parent MUST be ordinary, finalized,
policy-free, non-temporary and retained from the original explicitly typed view
formal; its custody MUST equal the expected function return state. The complete
return expression MUST have the checked function result type. Scalar domains,
Bool and nonempty flat scalar-payload Result/named sums qualify. S-LOAN-006
separately admits validated scalar-leaf records; record payloads inside outcomes,
nested outcomes, owners/residents, host/view or borrowed results stay excluded.

The return evaluator MUST NOT forward caller publication destinations into the
expression. It MUST evaluate the selected expression, snapshot the complete word
vector into independent homes and apply all ordinary tag/payload/domain/padding
guards while the resident and adapter are still live. Only after those operations
succeed may it drop resident, drop adapter, restore outer cleanup state and
publish the copied value. A selected guard/arithmetic trap still closes resident
then adapter before existing owning-caller cleanup. An unselected return branch
executes none of its expressions or guards. No reference carrier is returned.

A conditional return closes only its returning path. A sibling fallthrough path
MUST retain its live resident cleanup context and close references at ordinary
arm completion. The match falls through exactly when its Ok or Err arm falls
through; a terminated arm must not manufacture fallthrough or duplicate drops.
Producer Err still drops only the adapter before its ordinary arm. Other
restrictions remain: no bare return, break/continue, propagation, loop inside the
live arm, using, resource calls, acquisition/tasks or nested loans. Existing outer
while/count permissions are not broadened. Local-owned/edit/pending parents,
inferred view annotations, resident copy/store/pass/escape and public/native loan
ABI remain excluded even if a return value is scalar.

The [copied-return qualification](../../surface/tests/resources/resident-copied-returns/QUALIFIED.md) separates eight exact reused
production-find inputs (zero new main histories) from three NEW guard boundaries:
selected valid 7, unselected invalid 8 and selected invalid 8 trap. Public find/
Search/get and provider mappings remain unchanged. Only the prior conditional
retained-view return refusals in while/count cohorts are intentionally adopted;
the local-owned-parent return refusal and frozen predecessor vendors remain.
No result/mode/public inference, generic borrowing, Core language/ABI, performance/
size/token or native lifetime theorem is introduced.

<a id="s-loan-004"></a>
**S-LOAN-004 - Resident reads in an outer readonly count body.** The direct
registered match admitted by S003 MAY also occur in the BODY of an outermost
`for index in 0..limit` loop over the same exact original explicitly typed view
formal. The parent MUST remain the sole ordinary, policy-free, non-temporary
retained duty, with current custody equal to the loop's checked entry state.
Existing catalog/producer, Source family/finalizer/module, call/binder and parent
DutyId checks remain mandatory. This intentionally adopts the earlier count-body
refusal; the original while cohort and refused receipt keep their own history.

S-ITER-001's immutable cursor, exact endpoint/index nominal, once-only endpoint
snapshot, half-open visit order and dedicated latch remain unchanged. The bound
is not inferred to equal collection length. A reached producer refusal closes
its adapter before ordinary scalar prefix return; a selected range guard remains
selected per iteration. No future element is prechecked because count is used.
Source call snapshots still protect the immutable cursor from Core scalar slots.

Only the outer count BODY gains this direct-site route. Headers, nested bodies,
edit/local-owned parents, inferred annotations, extra owners and broader count
resource profiles remain excluded. The original live Ok arm falls through; S-LOAN-005 separately permits a
certified copied-value return. Loops, other control transfers, propagation,
using, resource calls, acquisition/tasks and nested loan remain excluded. Resident then adapter MUST end before later scalar work or backedge.
No resident becomes a loop-carried value; trap cleanup retains S001/S003 order.

The [count qualification](../../surface/tests/resources/resident-word-count/QUALIFIED.md) reuses all eight exact S003 case objects
and byte-identical root callers: eight reused, zero new independent histories.
Only scan's local index/while/manual increment changes to count syntax. The old
copied-control literal failure and its separate all-word snapshot correction
remain historical; neither is relabeled as this admission change. No Core,
lowerer, ABI, iterator/escaping/generic/public loan, termination, performance/
size/token or native-lifetime theorem is introduced.

<a id="s-loan-003"></a>
**S-LOAN-003 - Repeated residents in an outer readonly while body.** S001/S002's
direct registered resident match MAY occur in the BODY of an outermost while
loop when its sole live parent is an ordinary, policy-free, non-temporary retained
duty belonging to the exact original explicitly typed Source view formal. Other
inputs retain the existing scalar restrictions. The current duty state MUST match
the loop's checked entry state. Actual catalog/producer, Source family/finalizer,
module, call/binder and parent DutyId checks remain unchanged.

This original while profile grants no direct resident-site permission in a
loop header, nested loop body, count body, edit-formal or locally owned-parent
loop. S-LOAN-004 separately admits the same retained parent in an outer count BODY. It does not infer an
annotation or broaden count-profile authority. The immutable outer body context
resumes after a nested scalar loop ends: a later outer-body match is distinct
from a match inside that nested body.

Each original resident Ok arm MUST fall through except for S-LOAN-005's
certified copied-value return. Loops, bare return, break/continue, propagation,
using, resource call, acquisition/task and nested loan remain excluded. Numeric copies/guards and scalar branches remain S001's. Normal resident
and adapter drops MUST precede subsequent loop work and every backedge. Producer
Err closes only the adapter before its ordinary arm; a scan may then return a
scalar prefix outside any live resident. Inside-arm trap settlement still closes
resident/adapter before propagating to the owning caller's existing cleanup.
No resident or borrowed descriptor is loop-carried, copied, stored, passed or
returned. Complete emitted Core must check vacancy and parent lifetime per edge.

The [scan qualification](../../surface/tests/resources/resident-word-loops/QUALIFIED.md) has eight NEW independent contexts;
it does not relabel the earlier snapshot/module cases. The view helper returns
Result[Value,Value] for sum/prefix, and the caller may mutate only after it returns.
Third-iteration guard failure occurs after two completed loan lifetimes, not an
upfront check of all elements. No new Core/lowerer/ABI, iterator/escaping/generic
loan, broad loop grant, termination, performance/size/token or native lifetime
proof follows.

<a id="s-loan-002"></a>
**S-LOAN-002 - Module-private residents behind public copying wrappers.** A Source
library MAY keep S001's raw Cell role and explicit vector_get[word] producer
private while exposing an ordinary public copying helper over its exact opaque
Vector contract. A wrapper may accept a retained view Vector and scalar inputs,
copy resident.value through explicit numeric conversions inside the direct
Ok arm, then return its scalar Result after closure. S-LOAN-005 separately permits
certified copied returns from a retained-view arm, closing references first. The
caller retains its owner and may mutate it only after the helper returns. No
Cell, producer or borrowed descriptor becomes part of the public contract.

Syntax-qualified private resident declarations MAY be provisionally deferred past
Resolve contract/duty-import checks and separated from ordinary/pending module
resource facts. This is not admission: actual catalog-backed producer registration,
exact Source family/finalizer/module authority, call/binder certificate and parent
DutyId MUST still validate before execution/lowering. A private raw resource with
no valid resident registration remains subject to the ordinary pending rules.
Missing authority, unrelated declaration shapes or seeded/cache flags MUST NOT
supply that validation. Public Cell or public borrowed-result interfaces remain
excluded; an importing caller cannot bind another module's private producer.

All S001 live-arm, readonly, escape and ordered-drop restrictions remain. Normal
helper closure drops resident then adapter before return; a trap inside the
helper closes its resident/adapter before propagating to the owning caller's
existing parent cleanup. Producer Err closes only its adapter before the
ordinary Err arm. The existing retained incoming-duty classifier and concrete
Core graph perform this work without new ownership, lowerer or Core operations.

The [module qualification](../../surface/tests/resources/resident-word-modules/QUALIFIED.md) reuses the exact eight original
lifetime case objects: zero new independent contexts. Module/retained-helper
observations and cross-call inside-guard traps keep their own pins; S001's local
controls remain unchanged. S-LOAN-003 separately admits repeated direct matches in an outer retained-view
while BODY, with no resident live across a backedge. This module extension adds
no package/nested/public-loan/native Cell ABI, owner/pending authority, general
borrowing, performance/size/token or native lifetime theorem.

<a id="s-loan-001"></a>
**S-LOAN-001 - Lexical resident word loans.** The original standalone local
finalized Vector profile MAY declare a private raw Cell and a private explicit vector_get[word]
producer selecting it. The checker MUST register a separate resident role and
checked producer plan; Cell does not become an ordinary owner, pending operation
or public borrowed-value type. Registration MUST preserve the defining module,
exact Source resource/finalizer identities and actual checked reference origins.
No ordinary ownerType, pending, resolver or module-authority rule is relaxed by
this standalone profile. S-LOAN-002 separately provides narrow syntax deferral
followed by mandatory catalog registration for a module-private resident role.

Only a direct immediately matched registered producer call qualifies. Its
Ok(cell) binder MUST have the exact call/binder certificate and parent DutyId.
The original selected Ok arm MUST fall through; S-LOAN-005 adds only its certified
retained-view copied-return exception. It MAY use branches/scalar work and the
intrinsic cell.value projection through an immediate explicit numeric-domain
conversion, including repeated independent scalar copies and selected guards.
Loops, bare return, uncertified return, break/continue, propagation, using,
tasks, acquisition, nested loans and resource calls remain excluded while the
resident is live. The cell cannot be
copied, stored, returned, passed, exposed publicly or transported through native
entry ABI. A borrowed projection is not a general Source record/host field.

On successful arm completion, lowering MUST drop the resident reference, then its
parent adapter, before allowing parent mutation or finalization. A trap inside
the arm MUST perform resident drop, adapter drop and only then the original
parent trap cleanup. On producer Err no resident exists: drop only the adapter
before the ordinary Err arm resumes. Scalar copies retain their snapshots after
closure and are independent of later parent replacement. Complete emitted Core
MUST admit the actual reference/parent graph; the certificate routes this bounded
Source permission and is not an end-to-end native lifetime proof.

The [eight-history qualification](../../surface/tests/resources/resident-word-loans/QUALIFIED.md) separates copied-word controls,
resident candidates, actual Core lifetime refusals and native observations. The
old terminal-resource candidate refusal retains its original receipt. Ordinary
control/runtime stages must complete before the separate sanitizer stage; a
missing/failing sanitizer is not a skipped success. No generic/owning element, loop/nested/escaping loan, public/imported loan-value
contract or public/native Cell ABI is added. S-LOAN-002 separately permits a
private module implementation behind a copying wrapper; S-LOAN-003 separately
permits repeated reads in an outer retained-view while BODY. No full-suite,
performance/size/token or native-refinement claim follows.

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
binds one vacant Core owner that is live only on success. Acquisition is allowed
as the direct scrutinee of an exhaustive match, or through the separately checked
failure binding in S-OWNER-012. `Ok(handle)` MUST bind its
owner; discarding, storing, copying, propagating or returning that acquisition
Result rejects. The error payload retains its ordinary scalar domain guard.
An acquisition refusal creates no owner. An unused scalar success word from an
acquisition carries no owner and is not an application payload.

Private Core prototypes use `edit handle:Handle` to retain that exact owner on
both ordinary exits, or `take handle:Handle` to consume it on both.
S-LIBRARY-024 separately admits one call-scoped immutable view over an ordinary
word-buffer owner; its temporary reference is dropped on both ordinary exits. Each call
admits exactly one owner except for S-LIBRARY-021's private checked retained
word-buffer pair and S-LIBRARY-022's strict certified forwarders. Other ordinary
Source-body helpers retain their one-owner cap. Exact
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
unsupported. S-OWNER-006 admits four ordinary simultaneous opaque acquisitions with nested consumption.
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
**S-OWNER-002 - Immediately matched owner transitions.** A private Core-call
prototype may consume one opaque owner and return a named outcome with exactly
`Ok` and `Err`. Both alternatives MUST carry the same single opaque owner type;
each may additionally carry one Bool or domain payload. Declaration order and
owner/scalar payload order do not determine which Core exit selects an arm.

```vive
sum Closed { Ok(HeldCursor), Err(HeldCursor,Code) }
close_cursor(take live:LiveCursor,outcome:Mode) -> Closed;
```

Both owner types follow S-OWNER-001's ordinary, nongeneric, opaque and unanchored
requirements. Checked Core metadata MUST identify one live input consumed on
both exits and one previously vacant output live on both exits. The returned
output is the same physical formal and nominal type on both paths. Its type may
differ from the consumed input's type. Retained-input refusal, different output
owners on different exits, multiple returned owners and borrowed/anchored dependencies
remain unsupported. Metadata establishes occupancy, not a provider's physical
identity, effect or fault-freedom promise.

The call MUST be the direct scrutinee of an exhaustive match. Each arm MUST bind
its returned owner and consume it before leaving that arm. The consumed input
binding is unavailable on both paths. An owning outcome cannot be constructed,
stored, copied, assigned, passed to a helper, propagated, returned from a Surface
body or exported publicly. Core's actual ordinary exit chooses `Ok` or `Err`;
an error payload of zero remains an error. Scalar words MUST have explicit
payloads; omitted scalar words require the existing singleton reconstruction
contract when a scalar payload is declared.

Argument evaluation occurs while the input owner is still live. Once the call
returns, the returned owner and its selected terminal handler MUST be installed
before guarding any returned scalar or executing user code. A subsequent modeled
Surface trap invokes that returned owner's handler once, on either close outcome,
then continues the enclosing trap with caller outputs unpublished. It MUST NOT
invoke the consumed input's handler again. The handler itself MUST consume the
returned owner on both ordinary outcomes. Ordinary finalization and error
combination remain explicit source code. Core Fault, native faults, asynchronous
cancellation and process death remain outside this synchronous guarantee.

The [frozen transition corpus](../tests/transitions/outcomes/README.md) uses an
ordinary checked wrapper around Core's live/held cursor example. Its terminal
handler releases the held cursor, then aborts the returned transaction on both
release outcomes. Closing and releasing remain distinct operations. The
[recorded evidence](../../docs/spec/results/surface-owner-outcomes.json) separates
the twenty original cases from later layout checks and rebuilt-Core replay.
This adds no Core instruction, host authority or public ownership ABI.

<a id="s-owner-003"></a>
**S-OWNER-003 - Retained-input refusal.** The immediate-match profile also admits
one input owner consumed on success but retained on refusal, with one previously
vacant output owner produced only on success. The selected source outcome MUST
name the exact live nominal on each Core exit. For example:

```vive
sum Opened { Ok(LiveCursor), Err(Transaction) }
open_cursor(take txn:Transaction) -> Opened;
```

`take` ends the old **Surface binding** on both paths. Success binds the new output
slot; refusal binds a fresh arm name to the retained input slot. There is no
resource copy and no additional owner created by the transition. The old name
MUST NOT remain usable on
either path. Each arm has exactly one owner and at most one scalar payload;
both nominals retain S-OWNER-001's opacity, nongeneric and unanchored conditions.
The selected owner MUST be consumed before leaving the arm. This profile does
not yet admit an ownerless success, a second returned owner or a returned loan.

Core's actual ordinary exit selects the arm, independently of any scalar value.
A signature without a scalar error output does not invent one. If a scalar
payload is declared, its domain guard follows installation of the selected
owner's terminal handler, even when the source pattern discards that payload.
A modeled trap on refusal handles the retained input once. A trap on success
handles the new owner; it MUST NOT additionally handle the consumed input.
Arguments are evaluated before the transfer, while the input's handler applies.
Both terminal-handler outcomes continue a trap without publishing caller outputs.

Ordinary refusal does not imply retry, abort or unchanged resource contents.
The source explicitly chooses its next admitted operation. The first corpus
aborts the returned transaction and preserves abort refusal separately; its
instrumented provider checks original handle identity and ordered effects.
Query metadata itself establishes only nominal types and slot occupancy.
Core Fault, native faults, cancellation and remote completion remain excluded.
See the [retained-input corpus](../tests/transitions/retained/README.md) and
[finite reference/native evidence](../../docs/spec/results/surface-retained-owner.json).
The earlier twenty-case control and four new preimplementation cases are distinct
from later returned-payload guard holdouts. No Core instruction or public ABI changes.

A later [combined retained-input replay](../../docs/spec/results/surface-retained-core-43d8.json) used the exact `8c8a9d89` Surface/Core source composition with the existing qualified `43d8fa02` Core tools. GCC 13 passed 60 reference and 180 native observations across the base and returned-payload guard corpora, both emission strategies and O0/O2/sanitizers, with source/authority refusals and edit controls retained. This postimplementation check supplements the original source-pinned evidence; it adds no compiler build, general native proof or timing claim.

The bounded [buffered-writer profile](../tests/resources/buffered-writer/README.md)
uses these existing transitions for Clean→Dirty queueing and Dirty→Clean flush.
Its selected refusal occurs before writing and retains the same identity and
pending bytes. Dirty discard explicitly consumes without flushing; terminal error
zero still consumes. At `c56e4e0ab`, eight histories pass 16 scripted Reference /
32 pointer-native observations (inline/shared, O0/O2), five Source custody/type
refusals and two missing-authority refusals. Two same-score semantic faults are
detected by independent native data/events. Reference does not observe files or
queue contents. This adds no admission rule: partial/uncertain writes, durability,
general RP-01 coverage remain outside the original gate. A separately frozen
four-case acquisition/queue addition now passes eight Reference / sixteen native
observations at `c3f0afac4`, replaying the original eight separately in the same
run. Failed acquisition creates no owner or file; queue refusal retains Clean
until one explicit consuming close. [Additive qualification](../tests/resources/buffered-writer/acquisition/README.md).
A separate [known-prefix control](../tests/resources/buffered-writer/prefix/README.md)
now reuses the same Source program: a deliberately requested actual count1
advances Dirty to its remaining suffix, then existing Source chooses retry or
discard. Four new histories pass eight public Reference / sixteen native
observations, plus separate private symbolic state probes on reused contexts.
Duplicate full replay and a wrong symbolic head keep public scores unchanged
but fail their independent data/state observations. This is an adapter stop
signal after an explicit prefix, not an OS errno or arbitrary short-write result.
No Source projection, ABI, permission or general uncertainty/durability guarantee
is added; retained ownership already permitted contents to change.

<a id="s-owner-004"></a>
**S-OWNER-004 - Private helpers declare explicit owner custody.** A private Surface
body may declare exactly one opaque owner parameter with `edit` or `take`. Its nominal
MUST satisfy the existing ordinary, nongeneric, opaque and unanchored conditions.
For `edit`, the source binding MUST remain available on every ordinary return. The helper
may invoke admitted retained Core operations and other private `edit` helpers,
but MUST NOT consume, copy, assign, replace or return the owner, nor acquire a
second simultaneous owner. S-MODULE-005 separately admits public module-only retained-owner helpers.
Inferred owner parameters, owner-valued returns and general loans remain
unsupported. Inference MUST NOT introduce an owner input
after these explicit access and helper-arity checks.
Loops with a retained owner follow S-OWNER-005.

An ordinary `take` body MUST settle its one input on every ordinary exit,
including `Err(0)`. All argument expressions, snapshots and contract guards run
before transfer; an argument trap leaves responsibility with the caller. After
transfer the helper owns modeled-trap cleanup. A trap before explicit settlement
invokes that input's selected finalizer once; a trap after settlement MUST NOT
invoke it again. The caller MUST NOT reuse the transferred binding on either
ordinary outcome. Only the innermost live owner may be transferred; older caller
custody remains with the caller. Existing acquiring-helper restrictions remain.

This extension admits only ordinary synchronous unanchored resource inputs and
copyable nonowner inputs/results. It grants no pending/view-duty contract, owning
return or native owner transport. S-MODULE-005 separately admits public module-only
consuming bodies under closed public contracts. Complete lexical
visibility MUST remain available after linking; erasing public flags cannot grant
host-facing admission. Existing bodyless public provider operations remain valid.
Shared lowering consumes the take-owner formal on both ordinary and private-trap
exits while retaining scalar inputs. Its selected finalizer stays authoritative;
no Core operation or public word ABI changes. The [take-helper corpus](../tests/resources/take-helpers/README.md)
records finite Source/Reference/native evidence and its observation limits.

```vive
relay(edit h:ExitResource) -> Result[Value,Code] {
  return inspect(h);
}
```

Scalar and copyable-outcome parameters retain left-to-right
evaluation and independent snapshots. The owner actual MUST name an available
owner binding; it is not copied into a word slot. Its position may differ from
the scalar and outcome parameters. Existing acyclic-call and compiler budgets
apply. Ordinary errors, including `Err(0)`, remain outcome data. Exact-error `?`
inside an `edit` helper may return its ordinary error while retaining the input owner;
it does not grant propagation past an owning caller's unfinished responsibility.

For `edit`, shared lowering uses a typed Core formal live on both normal and private trap
exits. A modeled Surface trap propagates with custody retained; the owning
caller invokes its selected terminal handler once and publishes no public
outputs. The helper MUST NOT finalize that input on its trap edge. Inline
lowering aliases the same owner slot and reaches the equivalent caller cleanup.
An argument trap occurs before entering the callee. A returned ordinary outcome
leaves finalization and error combination to the caller's explicit source.

For `edit`, the source ban on consuming or replacing an input is stronger than a signature
merely reporting a live nominal on both exits. Query occupancy alone does not
prove physical identity or unchanged contents inside a provider operation.
The [helper corpus](../tests/resources/helpers/README.md) reuses the thirteen
independent owner cases; [recorded evidence](../../docs/spec/results/surface-owner-helpers.json)
separates later mixed-parameter/propagation and generated-Core mutation controls.
Dropping the retained owner rejects admission. Swallowing a helper trap can still
admit and settle custody, so behavior tests must also check the actual outcome.
Core Fault, native faults, cancellation and general native refinement remain
outside this synchronous modeled-trap guarantee. Public word ABI and Core
instruction semantics are unchanged.

<a id="s-owner-005"></a>
**S-OWNER-005 - Loop continuations preserve entry custody.** A `while` loop may
execute with the profile's available owners. Evaluating its condition, reaching
its back edge, taking `break` and taking `continue` MUST preserve the same ordered
owner bindings that were available at loop entry. Short-circuit alternatives must also
agree. Consuming, replacing or abandoning that owner on a continuing edge MUST
be rejected; an empty or zero-iteration loop is permitted. Direct acquisition or
an owner transition within the loop body remains unsupported.

A function return follows its function custody contract instead of the loop's
continuation contract. A private `edit` helper MUST retain its input, including
when ordinary Result propagation leaves the loop. An owning caller may consume
its owner and return from the body. That terminal path MUST NOT remove the
cleanup responsibility from the separate zero-iteration or condition-false exit.
After the loop, the entry owner and its selected modeled-trap handler remain
available. Break and continue target the nearest enclosing loop.

S-ITER-002 adds count loops with a derived budget: four for standalone implicit
ordinary one-family graphs, one for explicit-instance or imported opaque graphs. Its
active-loop acquisition restriction also covers transitive helpers and repeated
while conditions in that profile; it does not narrow older non-count profiles.

Modeled condition and body traps use the active owner handler, or propagate from
an `edit` helper to its owning caller. Ordinary errors and EOF/error zero remain
data; they do not imply disposal. The existing finalizer policy, foreign authority
and no-public-owner-ABI rules remain unchanged. No numeric loop invariant,
termination proof, provider identity guarantee, cancellation cleanup or general
native refinement follows from custody preservation.

The [loop corpus](../tests/resources/loops/README.md) freezes twenty real-file
histories and six source refusals before implementation. Its
[evidence](../../docs/spec/results/surface-owner-loops.json) checks both emitters
and C compilers, including a deliberately wrong result with correct cleanup.
The unchanged historical `owner-loop` unsupported fixture (`while false {}` before
explicit close) is now admitted; its original refusal reports remain historical.
All other original owner refusals are preserved.

<a id="s-owner-006"></a>
**S-OWNER-006 - Bounded nested synchronous owners.** Up to four directly
acquired opaque, unanchored owners may be live together in the ordinary profile.
S-ITER-002 separately admits four in standalone implicit ordinary one-family
count graphs; explicit-instance/imported count graphs and separately single-owner
functions remain at one. Stored duties and variants retain separate admission and accounting. The source checker tracks their bindings in
acquisition order. A consuming `take` call or immediate owner transition MUST
select the innermost live owner. Retained `edit` calls may select any live owner,
including through a private S-OWNER-004 helper. A transition replaces its selected
obligation; it does not permit outer-first consumption or two returned owners.

Continuing branches, short-circuit alternatives and loop edges MUST agree on
ordered custody. A fifth ordinary acquisition, owner transition inside a loop,
or a helper that acquires while its caller retains an owner remains unsupported.
Acquisition inside a loop requires the separate S-OWNER-013 profile; the retained
loop rules alone do not grant it. Private
retained helpers still take at most one owner. An owner cannot escape its
acquisition/transition arm. A terminal path that consumes owners does not change
another path's live obligations.

Ordinary finalization remains explicit, inner before outer. A refused second
acquisition creates no second owner and leaves the first responsibility live.
Source code chooses how to preserve operation, acquisition and finalization
causes; zero is not absence. S-OUTCOME-001 can retain three independent scalar
causes without conflating that value representation with resource custody.

A modeled Surface trap invokes the selected handlers for the remaining live
owners, inner before outer, once each. Both ordinary handler outcomes continue
the trap; discarded cleanup payloads are not guarded again. Consumption takes
effect before returned-payload guards, so already-consumed owners are not
finalized twice. After a branch join, cleanup follows the continuing live state,
not the lexical nesting that existed before consumption. All public output
words remain unpublished on a trap.

This rule adds neither an implicit ordinary cleanup policy nor a runtime owner
registry. It does not infer independence of borrowed/paired dependencies, handle
cancellation, promise continuation after an arbitrary Core/native/provider fault,
or establish remote completion. Same-nominal handles still have distinct
identities; type and finalization count alone are insufficient behavior oracles.
The later [four-file packet](../tests/resources/stack-four/CONTRACT.md) preserves
29 manual histories, two separately labelled entry guards and explicit adoption
of the old third-owner refusal. It uses the existing `keep` policy: public cause
selection and the complete observer event log are separate. This rule adds no
implicit packing of an operation plus four finalizer causes into a three-field
outcome. The full receiver at `3bb5b8990` passes62 Reference/124 native
observations across both call strategies and two C optimization levels; the
separate admitted read-order mutation preserves words but fails exact events.
Runner and supervisor exit0; the earlier mixed-Lean-cache failure remains
retained. These finite observations establish no native refinement. The original two-file
model/observer and their frozen error/identity controls remain unchanged.

The [frozen two-file corpus and later join holdouts](../tests/resources/nested/README.md)
check exact outcomes, identity, events and custody through Core/reference/native
execution. [Retained evidence](../../docs/spec/results/surface-nested-owners.json)
keeps failed harness attempts and successful rebuilt-Core runs distinct.

<a id="s-owner-007"></a>
**S-OWNER-007 - Private view-dependent duties.** The experimental
`emit-core-unit` profile admits a single private source module with exactly one
explicit `view root:Root` and one `take duty:Duty` parameter per selected body.
The two resource types are declared privately without `using`. They MUST be
associated by a private, explicitly typed Core terminal prototype: one retained
`slice<word>` root and one opaque, non-constructible, non-host-owned nominal
anchored directly to that exact view. The public checked declaration MUST
consume the duty on both ordinary exits, retain the view on both and contain no
other formal roles. Generic or constrained procedures, alternate/paired roots,
projected fields, public pending types and imported pending modules reject.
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
that abandons a live duty. The complete emitted frame, including hidden provider
operands and branch locals, MUST fit 256 slots; branch plans admit at most 256
actions including generated identity returns. Existing source/token budgets apply.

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
bodies and count toward the complete frame limit. A local slot has one fixed
type and cannot be redeclared while occupied. Nested checking permits at most
256 authored actions, 256 expanded actions including generated returns and
transfers, 256 total frame slots, and call depth 32. The depth bound is not a
total-call-count bound. Existing source/token budgets also apply.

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
imports, local type declarations or neighboring functions. The limits remain
64 KiB source, 8,192 tokens, depth 32, 256 authored and expanded actions, and 256
frame slots including hidden operands. It adds no raw arithmetic, stored linear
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
**S-OWNER-012 - Bounded failure bindings.** A private synchronous resource may
be acquired with an explicit failure policy in the root module or an imported
module. A `keep` binding has this form.

```vive
using keep handle := acquire(args);
```

`replace` is the other admitted policy. The operand MUST be a direct acquisition
call returning `Result[Owner,Error]`, without postfix `?`. The ordinary refusal
MUST carry no owner. Successful acquisition binds the owner for the remaining
lexical block; its refusal propagates the error after settling previously live
marked owners. `keep` and `replace` remain ordinary identifiers elsewhere.

A marked function MUST return a scalar `Result` and select one policy for all
its markers. At most four ordinary acquired owners may be live, under S-OWNER-006. The newly mixed pattern profile
under S-OUTCOME-007 narrows this to one simultaneous owner. It MUST have no
incoming owner. Marked loops use the standalone exception below. Every resource declaration in a graph with a marked
body MUST be private. The loader resolves each type, call and finalizer in its
defining module before expansion. A public wrapper exposes a closed copyable
signature. All loaded bodies are checked, including unused imported helpers.
A caller with a live owner cannot call a helper that acquires another owner,
including through an import alias. Pending duties and private operation units
remain outside this profile.

On a supported ordinary failure, remaining marked owners are finalized once in
reverse acquisition order. A consuming call removes its owner on both ordinary
exits before subsequent cleanup or payload checks. The selected finalizer MUST
take that owner and leave it absent on both ordinary exits; retained-owner
refusal rejects. Other owners keep their own custody obligations. The finalizer
and enclosing error contracts MUST match exactly. Provider results are checked
against their declared **Surface** payload domains before either policy may use
or discard them; an invalid payload traps. A Core word alone does not establish
that domain. `Err(0)` remains an ordinary error, distinct from success and trap.

`keep` preserves the primary error through cleanup refusals. `replace` replaces
it at each cleanup refusal; the last failing finalizer in that reverse order
supplies the returned error. Successful cleanup leaves the current error intact.
An explicit `return Err(value);` and postfix propagation occupying a complete
binding or assignment operand select these failure paths. A dynamic Result
return with live owners, expression-nested propagation, mixed policies or an
unmarked live owner that would need implicit settlement rejects. Success still
requires explicit consumption or transfer; the marker is not success cleanup.

Expansion produces ordinary calls, matches and returns, then repeats full type
and custody checking. Both callable strategies still require Core admission and
retain the existing scalar Result export ABI. Modeled traps retain S-OWNER-001's
separate cleanup behavior. This rule covers synchronous ordinary exits.
Context retrieval retains authored bodies and their source revisions. A
provider-bound edit selects one root body and binds the full Surface import
graph and the loaded provider sources. A changed private helper or provider
invalidates the old edit revision.

**Standalone marked loops.** A standalone module with private synchronous
resources MAY contain loops in a marked function. That function MUST have
exactly one marked acquisition, outside every loop, and no incoming owner,
except for the all-marked count composition below.
Its scalar Result and selected finalizer MUST have the same error contract.
Conditions, backedges, `continue` and `break` MUST preserve the same loop-entry
owner binding under S-OWNER-005. Zero trips create no extra duty. Failed
acquisition creates none; a consuming finalizer removes the owner on both
ordinary exits, including `Err(0)`. Ordinary refusal and explicit error return
settle only the still-live marked owner under the selected policy. Success
still requires explicit consumption. Acquisition or owner transition inside a
loop, imported marked loops, public resources, pending duties and private
operation units remain outside this exception.

Count/scope graphs retain the standalone implicit private one-family boundary.
The all-marked extension MAY contain two to four markers in a function that
actually contains a `for` count loop. Every Source acquisition call in the whole
graph, including unused helper bodies, MUST be a marker operand; an unmarked
acquisition retains the old one-owner/one-marker profile. The per-function marker
budget is lexical, including sequential acquisitions. Only count-bearing
functions get this larger marker budget; another count function MUST NOT promote
a while-only marked function. Same-policy checking, active-loop exclusion and
both complete typed/custody rechecks remain mandatory. Explicit instances,
imported opaque count scopes, mixed policies and helper/provider-owner arities
receive no grant. Without this selection, the old count/scope limits remain.

The [compact packet](../tests/resources/count-four/scopes/DELTA.md) freezes twelve
unchanged #409 histories plus one independent Count3→51 holdout and three refusal
neighbors. An informed second client uses complete assignment `?` operands inside
the loop; its text and provenance remain separate from the initial candidate.
Complete Source measures 695, 422 and 346 authored lexical units for explicit,
compact and informed forms (no synthetic EOF). These are not model-token, loaded
context or whole-agent measurements. The historical sequential two-marker N12
keep/replace refusals have a separately informed Source-only adoption; original
templates and receipts remain unchanged. Both forms admit Source/Core and keep
the explicit client's selected API. At `573e169d9`, each client separately passes
26 Reference/52 native observations,169 expected statuses and runner/supervisor0.
Twelve reused histories and one new holdout are not multiplied into new cases.
Each also detects a separate admitted routing mutation by exact events despite
unchanged sums and custody. These finite results establish no native theorem.

The normal Source profile is forwarded only after the
complete parsed graph selects that composition; it does not widen no-count
byte/word/view or imported-scope admission. A private retained worker's return
is still a function return. A dynamic Result return with a live owner remains
unsupported settlement and fails ordinary custody checking. The initial R2
development implementation passes the separate finite admission, execution and
normal-tool gates recorded in S-ITER-002. These results do not admit broader
resource profiles or establish native refinement, performance or whole-agent cost.

An implementation MAY share a typed terminal tail only when owner/binding
identity, the complete returned expression, guard order, provider effects and
exact keep/replace errors are preserved. A nested loop's return cannot become
an outer loop's `break`; a shadowed binding is not interchangeable merely
because its source name matches. Lowering retains both original and shared
origins in its metadata; emitted maps still locate authored source.
Complete ordinary type/custody checking follows expansion. This
permission changes no Core instruction, callable ABI, provider grant or budget,
and establishes neither termination nor native-fault cleanup.

[Standalone qualification](../tests/resources/failure-scope/ADMISSION.md) ·
[Private-module execution results](../../docs/research/results/module-failure-scopes/normal-qualification.json) ·
[Standalone loop qualification](../tests/resources/failure-scope/loops/admission/README.md)

<a id="s-owner-013"></a>
**S-OWNER-013 - Iteration-local ordinary acquisition.** A standalone Source
module with no Source imports and exactly one private ordinary finalized resource
family MAY directly match a checked acquisition Result in an outermost loop body.
The enclosing function MUST have scalar value inputs, no incoming owner, and a
scalar or `Result` of scalar contracts as its output. A named copyable report is
not a scalar Result for this baseline; the separate S-OWNER-014 profile admits
only named all-scalar outcomes. Both the loop-entry and current duty tuples
MUST be empty at acquisition; no new owner is carried between iterations.

The full-match scrutinee MUST be one direct checked provider/prototype call
returning exactly `Result[Owner,Code]`, with Owner equal to that private family,
Code scalar and only scalar value inputs. The direct acquisition seed does not
include authored/transitive acquiring helpers, framed functions or operation
bodies. Checked producer resolution, exact types and finalizer authority remain
mandatory. The exception belongs only to that match's exact call site, producer
and ordinary owner. It MUST NOT pass into call arguments or matched arm bodies.
A nested loop body does not inherit this acquisition permission, even when its
entry duties are empty. Existing loop and resource budgets remain unchanged.

Every normal continuing/back edge, `break`, `continue` and ordinary return MUST
explicitly settle or transfer the selected duty under the existing custody joins.
An owner MUST NOT survive the acquisition arm or reappear under its consumed name.
Acquisition refusal creates no owner. A consuming terminal removes the duty on
both ordinary exits, including a represented error. No normal-exit finalization
is implicit. Existing modeled-trap cleanup applies only to the still-live selected
owner; a consuming cleanup Err7 MUST NOT turn a primary trap into successful
publication or cause retry/double cleanup. A trap after explicit close MUST NOT
reuse the old terminal duty.

This permission does not admit acquisition in while conditions, active nested
count endpoints or acquiring helpers. Existing once-only top-level count
preheader behavior is unchanged. Using-bound/pattern/stored-result acquisitions,
unpack, nested owning operand temporaries, incoming or loop-carried owners,
public/imported families, pending/async/loan/task mixtures and additional-owner
profiles remain outside this extension. S-OWNER-012's marker restrictions remain
separate; no implicit `keep`/`replace` policy is selected. Zero trips do not skip
static body checking. No grammar, Core representation, ABI, grant or proof change
is introduced.

The [nine-context packet](../tests/resources/iteration-local-owners/CONTRACT.md)
was frozen at `112518708ac64f2e81d1721285791b66cdfad5ce`. Its explicit count/while
bodies and finite no-loop control are independent of compiler outputs. The separate
[additive nested-body refusal](../tests/resources/iteration-local-owners/ADDITIONS.json)
was frozen at `6b035`; it is not a runtime observation or a rewritten original
negative. The old named-Report `acquire-without-entry-owner-in-loop` refusal
forecast and receipts remain unchanged; S-OWNER-014 supplies separate additive
admission for that exact Source. Corrected tools at `c04400e97` build successfully; 76 focused methods
pass at `76c9108d3`. Actual cyclic Core admission precedes the independent runtime
at `41100bd28`: 308 expected statuses (302 success/six missing-trust refusals1),
54 Reference and 108 native observations across count/while/no-loop controls,
both call modes and native O0/O2. These repeat nine finite contexts, not 54 or
108 independent histories. Exact native handle/event/count JSON, both Result
words/sentinels and output canaries match; Reference observes publication/held0.
Twelve executables were retired (270336 allocated bytes).
[Verified evidence](../../docs/research/results/iteration-local-owners-linux-20261117.json)
retains the interrupted compiler-growth attempt, bounded probes, corrected build
and first test-category failure separately. No fresh full suite, real-file/OS/
allocator guarantee, termination, task-cost or general native theorem follows.

<a id="s-owner-014"></a>
**S-OWNER-014 - Scalar named outcomes around iteration-local owners.** An
S-OWNER-013 function MAY additionally return an already declared named outcome
whose every alternative contains only scalar fields. The resolved nominal MUST
identify an actual entry in the checked sum environment. A missing lookup MUST
refuse; an empty fallback or general copyability test cannot select this profile.
Each field MUST independently satisfy the existing scalar predicate. The
original scalar and scalar-Result enclosing outputs remain supported unchanged.

This is only an enclosing publication-boundary extension. Records, including
scalar-only records, Result-of-record, nested named outcomes, hosts/views and
owning payloads do not gain admission. No flattening or `not linear` shortcut
is permitted. All original family, direct-match, body-position, empty-duty,
input-mode, effect and explicit-settlement requirements remain unchanged. In
particular, public/imported families, nested-body and acquiring helper/header
permissions are not widened. Ordinary represented errors may be distinct scalar
report alternatives; a primary trap still publishes no value and preserves
all output sentinels, even when cleanup consumes with Err7.

```vive
pub sum Report { Ok(Total), Read(Code), Cleanup(Code), Both(Code,Code), Open(Code) }
```

The existing named-outcome word transport carries that declaration's tag and
selected scalar payload, with its established inactive-word padding. This
extension introduces no Core representation, calling convention, grant, native
owning ABI, normal-exit finalization, resource phase transition or proof change.
S-OWNER-013 remains the separately qualified scalar-output baseline.

The [independent packet](../tests/resources/iteration-local-outcomes/CONTRACT.md)
was frozen at `60c8cdd4414224be45f11816b62b74755ee983fc`. It retains five existing
actor contexts and one new simultaneous read error 6 / consuming close error 7 context; expected
Report words and the new actor are literal contracts. The old exact Report
`acquire-without-entry-owner-in-loop` refusal and initial S013 forecast stay
frozen; a separate active admission test adopts that unchanged Source. No raw
receipt or oracle value is rewritten.

Tools `bd085` build successfully in 34.283 seconds. All positive Source/API and
emitted Core checks pass in the first focused run, but that 79-method run exits with code 1:
two frozen negative recipes omit a required record-field semicolon. The additive
[test-only correction](../tests/resources/iteration-local-outcomes/EXCLUSION-CORRECTIONS.json)
records original diagnostics and exact fixes at `d1252c2f0`, preserving the old
Source recipes. It changes no compiler, positive Source, oracle or runtime packet.
The corrected 79-method run at `d1252c2f0` passes in 4.575 unittest seconds.
At `ee5bd8167d978c1ecba2879c34334d83fcdf4464`, tools
`bd085b1ca40c81b4933780f2207b4f03aa29bcd9` pass 24 Reference / 48 native
observations over count/no-loop controls: all 148 statuses are expected
(144 zero, four missing-trust refusals1). The six contexts comprise five reused
actors and one new Both 6/7 actor, repeated through four cells; while retains
Source/API/Core coverage only. Full Report words, trap sentinels, output guards
and complete finite actor observations match. Eight executable ELFs were retired
(148640 logical / 180224 allocated bytes).

The first full run at that same pin executes 2,874 methods and exits with code 1
only on the stale R3 `R01-constructor-inside-owner-free-zero-loop` Report refusal.
The separate [R3 adoption](../tests/collections/counted/cases.json) preserves
its frozen JSON and checks the exact old Source/API and both Core modes at
`d127a8aee36d48590ab9e5060bdab8a24575cddb`. Its corrected eight-method gate
passes after two retained test-only failures involving provider output-directory
setup; no compiler or oracle change is involved. That adoption has no separate
native-runtime credit. Corrected full2874 passes at `d127a8aee` with tools `bd085` in 462.163 unittest seconds; HEAD remains stable.
General native correctness, physical resource behavior, performance and
whole-task cost are not claimed.


<a id="s-owner-015"></a>
**S-OWNER-015 — Direct stored transitions inside an iteration.** Within the
S-OWNER-013 outermost body, a full match MAY consume the one currently live
ordinary owner through a checked stored-result provider. The enclosing function
MUST have only scalar value inputs and an S-OWNER-014-compatible return type.
Its loop-entry custody MUST be empty. The current duty MUST be one nonretained
named owner of the standalone private finalized resource, without a pending
policy, operand temporary or another live owner.

The call MUST resolve to one private provider/signature declaration whose
prepared provider plan actually has a stored result. The Pipeline supplies that
checked identity; source spelling, preliminary count shapes and the existence
of some other mapped provider cannot grant this authority. The first formal
MUST take the exact resource, with an actual naming the original live binding.
Other formals MUST be scalar value inputs. The checked expression and signature
MUST have the same result and exact arity. The named result MUST be a private
actual mapped sum. Every arm MUST contain that same resource FIRST, followed by
at most one scalar. Empty, other-family, scalar-first, record and nested-owning
arms remain outside this profile.

```vive
sum Step { Data(Reader,Byte), End(Reader), Fault(Reader,Code) }
step_reader(take reader:Reader,kind:Kind)->Step = iteration_step;
```

Argument evaluation precedes transfer. A guard trap during scalar arguments
settles the original duty. After transfer, the old name is unavailable. The
stored carrier remains opaque until selected destructuring; its owner field is
tracked before any following scalar refinement. A selected invalid scalar
settles that returned duty. Every ordinary branch MUST explicitly consume its
selected owner before leaving the match arm or taking a loop back, break,
continue or return edge. A consuming terminal error does not restore the owner.
Represented operation errors remain distinct from a physical provider refusal
without a result. This profile adds no implicit normal-exit finalization.

Count preflight recognizes only private same-family owner-first scalar-tail sum
shapes; this is declaration eligibility, not permission to call a provider. The
exact historical unused `Carried` declaration therefore gains separate admission,
while its frozen R1 refusal forecast remains intact. Within S-OWNER-015, a Source relay, ordinary
split provider, stored binding, constructor, nested operand, unpack, using scope,
header, nested-loop body, public/imported family, incoming or loop-carried owner
receives no new permission. Core's existing stored variant, call, selected match
and vacancy checks are unchanged; no IR, ABI, native owning entry, grant or proof
is introduced.

The [independent packet](../tests/resources/iteration-local-transitions/CONTRACT.md)
was frozen at `5aea28fa3`. Old tools `6bcb48a289` actually admit the unrolled form
and refuse count/while before implementation. Tools `46f96b69b` build successfully
in 58.792 seconds. First focused87 fails only on the old unused-sum assertion;
the separate [adoption](../tests/resources/iteration-local-transitions/ADOPTION.json)
preserves frozen source/JSON and checks exact Source/API/both-Core admission.
Corrected88 passes at `cfee87803` in 8.915 unittest seconds. Its runtime passes
197 expected statuses (193 zero/four missing-trust refusals1), 32 Reference and
64 native observations over count/unrolled, both call modes and O0/O2. Six initial
contexts and two additive malformed callback contexts retain literal full result,
sentinel, canary and actor expectations. The actor actually emits and logs
success256/refusal64; pure Reference observes publication/held0 only. Eight native
executables were retired (149544 logical/180224 allocated bytes). An earlier
receiver invocation failed exact-pin preflight before any target; it is not a
semantic runtime failure or a passed history.

The separate [split-provider discriminator](../tests/resources/iteration-local-transitions/SPLIT-DISCRIMINATOR.json)
at `0833dc8d7` passes with the 89-method gate (9.293 unittest seconds). Its
unrolled positive checks the actual ordinary split plan has no stored slot and
no mapped Step carrier, then checks Core in both call modes. Count and while
refuse at the loop match. This is Source/Core authority evidence, not another
native cohort.

A second [producer discriminator](../tests/resources/iteration-local-transitions/PRODUCER-DISCRIMINATOR.json)
at `cb9ef9315` passes the 90-method gate in 9.404 unittest seconds. Another
unused provider supplies an actual stored mapping for the same Step type, while
the active split provider has no stored slot. Its unrolled form and both Core
modes admit; count and while still refuse. Type-wide mapping therefore supplies
no permission to the different active producer. Neither discriminator adds a
native runtime history.

While has Source/API/Core admission only. The last full2874 predates this slice;
there is no new full-suite, physical I/O, general native-correctness, termination,
performance or complete task-cost claim.

<a id="s-owner-016"></a>
**S-OWNER-016 — Checked private ordinary phase transfers.** This separate
extension permits direct full matches of checked split or stored providers in
an S-OWNER-013 outermost iteration body. The standalone module MUST have no
Source imports. The enclosing function retains scalar value inputs and the
S-OWNER-014 output boundary. Loop-entry custody MUST be empty; the current duty
MUST be exactly one original nonretained named ordinary owner. Every ordinary
edge MUST explicitly settle its selected duty. S-OWNER-015 remains the separate
same-family stored-provider profile and fallback.

Each participating resource MUST be private and explicitly bound to a private
provider terminal taking exactly that Source nominal. The terminal MUST return
scalar `Result` fields, consume its physical input on both exits, and leave no
live nonscalar output on either exit, including boxed outputs. Every resource
declaration in the candidate module MUST satisfy these conditions; an invalid
or unused member cannot be filtered out to construct a partial permission.
At least one actual checked transfer fact MUST exist.

The active call MUST resolve to its own private provider/signature declaration
and prepared plan. Its first parameter MUST take the exact current Source
nominal through its original live binding; remaining parameters MUST be scalar
values. Its private named result MUST have one eligible ordinary owner FIRST
and at most one scalar in every arm. Returned arms MAY name different private
resources, each retaining its exact Source nominal, physical mapping and
finalizer origin. Equality of physical carriers never supplies nominal phase
equivalence, a conversion, or permission from another producer.

For a stored result, the old input MUST be absent on both exits, the carrier
MUST be vacant on entry and live only on success, and actual tags/fields MUST
match the checked Source arms and their exact physical types. For a split
result, the two `Ok`/`Err` edges MUST each expose exactly one live nonscalar
owner first, with the matching scalar tail. If that owner reuses an entry
formal, it MUST be the original taken formal. Stored vacancy and split
retention are distinct checked transport facts. Counts may preliminarily admit
multiple private owner-first result shapes only when an owning outcome exists;
this lexical eligibility grants no provider or finalizer authority.

Arguments execute before transfer. A scalar-argument trap settles the old duty;
transfer invalidates its name. Selected destructuring tracks the returned owner
before scalar refinement. Opaque Code64 transport therefore traps at its
selected match guard, not at provider completion. Existing terminal errors
consume; a cleanup error does not replace a primary guard trap. There is no
implicit normal-exit finalization. Public/imported families or generic Source declarations, incoming
or loop-carried owners, helpers, stored bindings, nested operands or loops,
loans, pending policies, headers, using/unpack scopes and broader output types
receive no new permission. Core representation, ABI, grants and modeled proof
boundaries are unchanged.

The [phase packet](../tests/resources/iteration-local-phases/CONTRACT.md) freezes
eight new literal contexts with two separately observed instances, not eight
replays of an earlier singleton actor. The [adoption sidecar](../tests/resources/iteration-local-phases/ADOPTION.json)
preserves the `0833dc8d7` split and `cb9ef9315` other-producer refusal forecasts;
their exact loop recipes deliberately gain separate Source/API/both-Core
admission from the active split plan. No old raw receipt or runtime oracle is
rewritten. The bad-terminal baseline admits its unrolled Source/API and emission
but fails Core's owned join; it is not a Core-positive control. The new profile
refuses it and the unused bad-member neighbor early.

Tools `05056478e` first build successfully in 63.530 seconds. First focused93
fails only on old diagnostic priority. First runtime stops at Reference case1
before any native observation: `Byte(17+i)`/`Byte(33+i)` evaluate inner arithmetic
under Count's bound before conversion. Nine isolated diagnostic commands pass;
the [additive operand recipe](../tests/resources/iteration-local-phases/SOURCE-CORRECTIONS.json)
uses `Byte(17)+Byte(i)`/`Byte(33)+Byte(i)`, preserving all five original packet
blobs, literal expectations, provider and actor. This is an authored correction,
not a numeric-rule change or evidence the original recipe passed. Direct module
checks first fail on syntax, then missing `Inhabited`, before passing separately.

Corrected tools `3555c8cd607d0821991dcd46264e910bf81bec75` build successfully in
62.400 seconds; focused93 passes (12.745 unittest/12.889354857 supervised seconds).
The corrected [runtime evidence](../../docs/research/results/iteration-local-phases-linux-20261117.json)
passes 197 expected statuses (193 zero/four missing-trust refusals1), 32 Reference
and 64 native observations over eight new contexts, count/unrolled, both call
modes and O0/O2. Eight executables were retired (181968 logical/196608 allocated
bytes). While has Source/API/Core admission only. The first new full regression passes
2883 methods at the same corrected `3555c8cd6` revision (521.924 unittest/
526.092580527009 supervised seconds), with actual process exit0. Finite per-instance actor observations and Reference held0 do not
establish physical I/O, universal lifecycle correctness, termination, native
proof, performance or whole-task token gains.

<a id="vc-005"></a>
### VC-005 - Loans refer to actual backing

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

The separate Core typed-storage profile implements a synchronous read reborrow from `mutbytes` to one or more `bytes` parameters. The caller retains its original access after either normal return; whole-view writable arguments still require exclusive use; the projected call-window exception is described below. This is a Core admission rule consistent with shared reads, not an implemented Surface lowering or a general subtype conversion.

The same Core target supports temporary byte windows at synchronous calls. It checks all bounds before transfer and restores the caller's complete view on a normal return. Several byte arguments may borrow one mutable parent. When any argument writes, Core requires a structurally disjoint range: literal half-open intervals or a prefix and suffix using the same resolved cut. Independent dynamic positions are not inferred disjoint. Parent bounds must still hold before any callee effect. Surface S-LIBRARY-003 lowers the narrower one-root read-only call case and distinguishes preflight refusal from provider outcomes. Multiple or mutable roots, stored slices and general returned loans retain separate pending connectors. See [Core's byte-view rules](../../core/spec/SPEC.md#vc-005).

Core's ordinary libraries provide borrowed `PackedBytes` lookups whose results remain tied to the collection, and checked sparse-storage gap growth. They add no Surface syntax; Surface lowering for these slices and collections remains pending. See [Core's storage library rules](../../core/spec/SPEC.md#vc-007).

Core can declare several possible input origins for a returned shared reference or typed slice. Every named input remains protected while the result is live, including after a local read-loan join. Separate output slots on distinct exits can retain only the selected input. A future Surface connector must preserve those dependencies and still respect Core's exact-view scoped dependencies and single-receiver owning-host limit. This adds no Surface syntax, borrowed-result lowering or new owner profile. [Core returned-loan rules](../../core/spec/SPEC.md#vc-005)

Core also supports opening a compaction cursor at a checked initialized-prefix position, retaining the original backing and earlier residents. An invalid start retains the original buffer. The Core removal helper uses this cursor and explicit finishing. Core code can read the count of unread elements through an owned cursor or a shared reference to it. Surface collection and traversal lowering remain pending. The zero-based and positioned model/native boundaries are described in [Core VC-007](../../core/spec/SPEC.md#vc-007).

Core's private anchored records own their fields while depending on one exact live shared view. A direct `anchored slice<T>` position requires the particular incoming or local slice descriptor named by its slot. Empty slices and equal-range siblings remain distinct. A library can return overlapping windows over the original elements. Its caller keeps each window's backing live through the ordinary loan rules. Construction, movement, calls and both ordinary exits preserve that view association; another view of the same type cannot substitute. A returned resident reference may retain the collection independently of its iterator. Surface's bounded S-OWNER-007 preserves one incoming direct view/duty association through a consuming terminal. S-OWNER-008 additionally forwards a complete closed operation with one retained exact word-slice root and separate flat owning exit roles. Collection, borrowed-iterator, scoped-wrapper and general anchored-result lowering remain outside these bounded connectors. A broader connector must preserve the actual view dependency and disposal duties rather than treating the position as a freestanding owner. [Core VC-005](../../core/spec/SPEC.md#vc-005)

A Core provider can return a private position tied to its exact incoming immutable byte descriptor on either ordinary exit. A frontend targeting such a provider must pass the named descriptor itself wherever a position enters or leaves a call. Passing a projected window is valid when the helper keeps its position local and returns ordinary scalar values. Surface S0 currently emits no immutable-byte position declarations or host exports. [Core byte positions](../../core/spec/SPEC.md#positions-in-immutable-bytes)

Core also admits a private wrapper with one nested scoped position, using `anchored Root via field`. Packing and unpacking require that exact field projected directly from the exact outer view. A same-typed sibling or a join that forgot the field cannot justify the transfer. The declaration query exposes the outer anchor; only an origin allowed to pack or unpack sees `anchorField`. This adds no Surface anchored-record lowering or permission for S-OWNER-001/002/003 to carry anchored values. [Core projected-field rules](../../core/spec/SPEC.md#vc-005)

Core also admits a private ordinary `paired left right` record whose two named fields each own a single-view scoped position. A `Pair@a&b` slot retains the exact ordered views through construction, movement, calls and both ordinary exits. Role names determine the roots independently of field order; two distinct views of one backing owner are allowed. Paired records remain excluded from stored fields, containers, type arguments and freestanding owning-host export. An item `ref<T>@a|b` retains its possible origins independently and may outlive the position while those origins remain live. The pair and origin-union annotations are not interchangeable. This adds no Surface pair, iterator or borrowed-result lowering. [Core paired-position rules](../../core/spec/SPEC.md#vc-005)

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

A named alternative received from Core carries the duties of its active payload. A private provider can expose matching while retaining constructor authority. Source stores this value in a typed Core place and uses Core's checked case transfer when it is matched. Copyable stored values may be read repeatedly. Matching an owning stored value consumes it. Ordinary public Source exports continue to expose their checked scalar contracts.

The Core declaration interface supplies inferred key, ordering, disposal, worker and static-call requirements on generic procedures. The scalar-0 connector continues to submit concrete calls to Core. Existing annotations and concrete calling conventions remain compatible. Surface generic requirement syntax is a separate language decision. [Core value duties](../../core/spec/SPEC.md#vc-007)


A checked Core provider can use a nominal policy to select a procedure at compile time. Its generic helpers call that procedure with ordinary argument inference. A provider can bind a generic implementation for a concrete nominal receiver and override individual type tuples. Core checks the selected implementation’s requirements and resource settlement, including across prebuilt packages. A provider may use the library’s checked Ordering internally and expose an ordinary scalar result through its existing provider interface. Surface has no syntax for declaring or binding these Core methods. [Core static procedure bindings](../../core/spec/SPEC.md#static-procedure-bindings)

A Core provider can sort a borrowed mutable child by its declared element order or select a rank within that child. An owning payload moves with its resident. The provider can return an ordinary scalar through its supported Surface interface. [Core slice ordering](../../core/std/slice_natural_order.vive)

A Core provider can also inspect a vector through a shared reference or deduplicate consecutive elements by a mutable predicate or projected key. Surface clients can observe a supported scalar result through an existing provider declaration. Core checks custody and the callback’s refusal exits inside that provider. [Core vector operations](../../core/bench/vector-dedup-by/README.md#direct-callbacks)

For shared adjacent deduplication, a Core provider lends both current residents to its comparison policy and explicitly settles discarded owners. Core also supplies UTF-16 conversion and checked UTF-8 edits. Zero-reserve map/set construction leaves the backing empty. Reservation or insertion can later allocate or refuse, so concrete providers must requalify observable capacity, allocation and refusal histories. Each exposed Surface operation still needs a separately qualified provider binding. These Core additions do not admit new scalar-0 text, borrowed-result or callback connectors or change its host ABI. [Core text operations](../../core/std/coverage/TEXT.md) · [Core collection operations](../../core/std/coverage/README.md)

Core declaration queries expose the client methods required by a fixed nominal receiver. When an exact override can change those duties, the public query identifies a callable application for concrete Core admission. Private forwarding helpers can change without changing the client’s obligation. Surface’s provider profile determines which declarations it admits. [Checked declaration interface](../../core/design/checked-declarations.md)

A Core `dispose` duty can include an `ifFault` application. Surface’s declaration readers preserve its procedure and type arguments. Core admission decides whether the selected callback can fault while a resident is live. The existing Surface execution profiles define which source uses are supported. [Expected public declarations](../../core/bench/static-methods/conditional-duties.json)

A Core provider can use ordinary cached-key slice helpers with either disposable keys or explicit key settlement. It completes key disposal or settlement before moving residents and retains the original child order on projection, scratch-allocation or settlement refusal. These helpers add no Surface syntax or collection lowering. [Core cached-key calls](../../core/spec/SPEC.md#static-procedure-bindings)

A frontend emitting an ordinary Core storage call may omit the full type list when the declared actual slots determine every parameter consistently. A vacant output may determine a parameter. A parameter absent from all formals needs an explicit Core type argument. Surface source inference follows the rules below. [Core call rules](../../core/spec/SPEC.md#vc-007)

A Core provider can copy overlapping elements within one exclusive `word`, `f32` or `f64` buffer. It reads the original range, preserves floating-point bit patterns and checks both extents before a write. A Surface provider can keep using the existing operation interface. This edition adds no Surface collection expression for the copy. [Core scalar buffer copy](../../core/spec/SPEC.md#scalar-buffer-copy)

Core typed storage admits same-precision binary32 and binary64 square root. Surface scalar-0 has no floating square-root expression or automatic lowering for it. [Core arithmetic](../../core/spec/SPEC.md#vc-007)

Core can export checked storage procedures with word inputs, shared bytes or word spans, and word results directly to Rust. Surface lowering for borrowed views remains pending. [Core storage profile](../../core/spec/SPEC.md#vc-007)

Records are nominal products with private fields by default. A product owns its live fields together; a sum owns only its selected arm. A generic wrapper preserves the dependencies, mobility and terminal policies of its arguments. Partially initialized aggregates own exactly their initialized fields/elements and any staged temporary.

Record construction uses its type name with named field arguments. All fields must be supplied exactly once. Destructuring or moving a field must leave a state that the surrounding type's contract admits; arbitrary partial moves from custom protocols are not implicit. `match` is exhaustive over closed alternatives and cannot inspect inaccessible private representation.

`type Alias[T] = Existing[T];` is a transparent alias, not a new nominal type or permission to bypass a private field. A sum constructor is resolved from its qualified type (`Selected.Found(value)`) or an unambiguous expected sum. Matching an owned non-copy sum moves the selected payload; matching a view retains its declared loans. Payload bindings must still satisfy their terminal policies. An unqualified ambiguous constructor is rejected.

Rank-1 type parameters have explicit interface bounds. Calls infer their arguments from input and result context; S0 has no separate explicit type-argument expression syntax. An unresolved or inconsistent instance requires an annotation. A generic body is checked against its bounds, not against the accidental properties of one instantiation. Recursive instantiation growth and inference work have finite budgets.

The separate Core typed-storage target can grow an initialized word owner or sparse storage while preserving existing values. Added owner words are zero; added sparse slots are vacant. Refusal preserves the old storage, and active read loans prevent growth admission. These target operations do not add Surface container syntax or implement a resource/container connector. See [Core's storage rules](../../core/spec/SPEC.md#vc-007).

Core also accepts word literals at read-only call inputs and repeated live `word`, `f32` or `f64` inputs when every receiving position preserves the slot on both outcomes. The current scalar-0 shared-call emitter still creates distinct argument slots. A future Surface lowering may use the shorthand when its call satisfies the Core rule. [Core VC-007](../../core/spec/SPEC.md#vc-007)

A typed Core provider can read a visible word field from a record or a shared reference. It can pass `sample.key` to a read-only parameter or use `sample.key => dst` for a result on success. A Core provider must disambiguate an extent whose receiver names both a local record and a byte layout. Surface scalar-0 continues to emit its existing argument snapshots. [Core field reads](../../core/spec/SPEC.md#vc-007)

A lowered call can use Core's certificate for a scalar preserved across shared field or word reads, borrowed comparisons, or a supported primitive whose operands and destinations exclude that slot. It must satisfy the complete checked forwarding closure and both ordinary-exit rules. This widens Core admission without adding Surface syntax, a resource/reference connector, an implicit sharing policy or host authority.

Core's ordinary libraries also provide borrowed vector/deque/hash iterators, B-tree bounds/ranges/directional readers and checked packed-byte writing. Their exact-view, endpoint, scratch-allocation, refusal and visible-write rules remain those of [Core VC-007](../../core/spec/SPEC.md#vc-007). An explicitly copied map reader retains its exact map view, and a copied set-algebra cursor retains its ordered pair of views. Each copy advances independently of the original. Exhausted or empty readers can retain scratch until close, and the B-tree reader promises no diagnosis or repair of corrupted internal state. These APIs add no Surface loop, collection, resource or codec connector.

A Core provider can store same-type children in owned slots or buffers, including through a generic library record. Removing an occupied child transfers it to the caller. An unsuccessful take preserves the parent. A Core provider can dispose of the remaining descendants with bounded native stack use. Surface scalar-0 can call providers through its existing word bindings. Lowering a Surface recursive value itself still requires a collection connector. [Core recursive records](../../core/spec/SPEC.md#vc-007)

An imported Core collection can move an occupied run inside an exclusive sparse backing. The Core provider checks both ranges and refuses a move across a live resident loan. Surface gains no new expression for moving sparse storage. [Core VC-007](../../core/spec/SPEC.md#vc-007)

A Core provider can inspect a stored alternative through a shared reference. Any payload reference returned to another Core procedure retains the declared input root. Surface's scalar Result and provider connectors continue to use their existing outputs. Passing a borrowed variant payload through Surface requires a connector that carries its owner. [Core variant cases](../../core/spec/SPEC.md#vc-003)

A Core provider can replace an initialized buffer interval from a shared slice of the same element type when that type permits copying and forgetting. Appending into vacant space needs only copying. The interval must be in bounds and have the same length as the slice. A source borrowed from the destination prevents the required exclusive access. Refusal leaves the destination intact. [Core slice copy](../../core/spec/SPEC.md#scalar-buffer-copy-from)

A Core provider may compare two shared word slices, including overlapping views. Both remain tied to their original owners. This operation uses Core typed storage. The Surface scalar connector has no spelling for passing these views. [Core word-slice equality](../../core/spec/SPEC.md#shared-word-slice-equality)

Core ordered map and set iterators borrow one tree across reads from either end and across a checked clone. A Surface provider that exposes these iterators must retain the tree with every yielded key or pair, even after the iterator closes. [Core bounded set clone](../../core/spec/examples/ordered-iterator-clone.vive)

Core can split and trim a string using Unicode whitespace. A provider that exposes one of the resulting words or trimmed ranges must retain the original string, including when the byte range is empty. [Core Unicode example](../../core/spec/examples/unicode-whitespace.vive)

A Core provider can wrap an existing scoped position on the same immutable view without changing its owner. The wrapper retains that exact view, and packing or unpacking against another view is rejected. Ordered map key and value iterators use this rule. A returned reference keeps the map alive after either cursor closes. [Core adapter](../../core/spec/examples/same-owner-adapter.vive) · [Borrowed map value](../../core/spec/examples/projected-owned-value.vive)

A Core line iterator can be cloned and read from either end. Each yielded line retains the original string independently of both iterators. A Surface provider exposing a line must preserve that owner. [Core line example](../../core/spec/examples/utf8-lines.vive)

Core binary heap iterators retain the original heap independently of their positions. A provider exposing a yielded item must retain that same heap after the iterator closes. [Core heap item](../../core/spec/examples/shared-heap-resident.vive)

Core ASCII whitespace iterators and trims return views tied to the original string. A Surface provider that exposes either operation must carry that owner through every returned substring. [Checked Core traversal](../../core/spec/examples/utf8-ascii-whitespace.vive)

Core providers can own contiguous octets and borrow a typed slice from that owner. Converting a word into an octet can refuse; widening an octet preserves its value. Ordinary hash and ordered maps accept octet keys. The Surface scalar spelling and general Surface lowering remain open. [Core octet example](../../core/spec/examples/owned-octet-cell.vive)

Core can search the original octets of a borrowed string range without creating another byte buffer. Both scan directions keep positions relative to the selected range. The Core checker requires a typed octet needle. [Core subrange example](../../core/spec/examples/utf8-octet-search.vive)

Core’s owning UTF-8 string exposes a shared octet slice of the whole string or a validated subrange. Each slice keeps its original owner borrowed until its last use. [Checked Core example](../../core/spec/examples/utf8-owned-octets.vive)

Core literal match iterators retain both ordered inputs, while each yielded string view retains only its haystack. A Surface provider for this operation must preserve the two iterator loans and the separate result lifetime. [Core result lifetime](../../core/spec/examples/utf8-match-outlives-pattern.vive)

Core literal split iterators also retain both input views. A yielded segment requires only the haystack. A future Surface provider must preserve these lifetimes for omitted segments, empty patterns and bounded split counts. [Core split example](../../core/spec/examples/utf8-split-outlives-pattern.vive)

A library caller can also lend a logical byte range from initialized words. The projected bytes retain their source slice, and their byte order is most significant first within each word. A Surface provider would have to preserve these origins and bounds to pass such a view. [Core packed byte windows](../../core/spec/SPEC.md#packed-word-byte-windows)

A provider can also append an original scalar range into that buffer’s reserved tail. The Core operation requires exclusive access and checks the source bounds and spare capacity before extending the initialized prefix. Surface reaches it through a checked provider. [Core scalar buffer append](../../core/spec/SPEC.md#scalar-buffer-extend)

A Core provider can retain a pair of immutable typed slice descriptors during a generic join. The caller must keep those particular descriptor slots live in order. Surface's current external-binding transport accepts words. Passing a Surface slice or container to this provider requires a connector that preserves its roots. [Core VC-005](../../core/spec/SPEC.md#vc-005)

Core can query list and hash-table emptiness through a shared reference. Clearing a list requires disposable elements and preserves the list for later pushes. [Core ownership history](../../core/bench/linked-list/clear.vive)

Core's B-tree ordering operations admit `K:ord` projections while preserving payload duties. Duplicate `try_insert` calls return the incoming key, but occupied `btree_entry` disposes of it and requires a separate implicit disposer. On a hit, `btree_entry_recover_key` returns the incoming key and resident value while the occupied ticket keeps the resident key. On a miss the vacant ticket owns the incoming key. The hit can return three owners in Core. The experimental Surface binding still permits at most one owner result from a selected call. Ordering does not grant hashing or disposal. These are Core library contracts, not an implemented Surface collection connector. [Core VC-007](../../core/spec/SPEC.md#vc-007)

Core's `slots.mask dst cells start` reads up to 64 occupancy flags into a word, with bit zero at `start` and zero bits beyond capacity. It preserves storage and lends no resident; obtaining an element still requires a checked borrow. Core's typed hash-map iterator uses these groups, and B-tree sets now have shared double-ended bounded ranges. These are Core target operations and libraries; the current Surface collection and traversal lowering remains pending. [Core storage rules](../../core/spec/SPEC.md#vc-007)

A Core provider may declare named byte fields for an explicit binary encoding. Its declaration query exposes the extent and each field’s offset, width and byte order. Surface keeps nominal value domains, provider custody and host ABI declarations separate from this metadata. The source spelling and checked access rules belong to [Core VC-005](../../core/spec/SPEC.md#vc-005).

Core also provides an anchored shared LinkedList iterator and an owning front/back iterator with exact remaining length, original-arena recovery and empty-only release. Its `slots.find` instruction returns the first occupied index in a bounded range, or the caller's original limit without moving a resident; the map reader uses it while the set keeps its existing scan. The ordinary `bits_count_ones` library uses existing word operations. These are separate Core capabilities. Surface collection lowering remains pending, and the Surface owner profile retains its bounded opaque, unanchored scope. [Core storage rules](../../core/spec/SPEC.md#vc-007)

Core also supplies consuming ordered-map and ordered-set iterators as opaque resources. Front/back steps transfer original entries and their duties to the caller; named disposal requires ordinary disposers. Empty-only release requires that the iterator hold no entries, while already-transferred values may be settled or passed onward separately. These Core library APIs add no Surface iterator syntax, collection lowering or broader resource connector. [Core storage rules](../../core/spec/SPEC.md#vc-007)

`interface` declares callable contracts; `impl` supplies one coherent implementation for an interface/type pair. There is no implicit global instance search, user-defined operator overloading, higher-kinded inference or polymorphic recursion in S0. A backend may share compatible bodies or specialize within a budget; it must preserve all ownership and semantic contracts.

Interface calls use a qualified interface member and infer the coherent implementation from the closed argument/type context. Implementations preserve parameter modes, effects and outcomes. S0 has named functions and structured spawned bodies; general first-class closure values, user macros, generators and reflective evaluation are not part of this candidate grammar. They require explicit extensions rather than undocumented syntax.

## Tasks, observations and results

<a id="vc-008"></a>
### VC-008 - Scopes own child work

<a id="s-task-002"></a>
**S-TASK-002 - Disjoint mutable byte-window tasks.** S-TASK-001's terminal
one-child, foreground-call and immediate-await structure MAY use one original
incoming explicit edit Bytes parent through exactly two complementary writable
windows: the child takes input[split..extent] and the foreground takes
input[0..split]. A canonical prelude MUST bind `extent:Index := Index(input.len)`
from that same original parent. These identifiers are schematic; Index denotes
the selected exact numeric domain. The extent MUST NOT be written or shadowed
before dispatch. Both split occurrences MUST resolve to the same checked
original binding and current snapshot, not merely equal names or numeric values.
This is a bounded capture/worker-footprint exception, not a relaxation of the
incumbent readonly Bytes/Words path or a general interval solver.
Extra roots, host/resource captures, nested tasks, stored/escaping descriptors and
observations, mixed wider borrowing and additional independent spawns remain out.

The parent MUST have exactly one explicit edit Bytes formal; all other parent
formals are value-mode closed copyables. Each mutable worker/callee has one
explicit edit Bytes formal plus value-mode closed-copyable inputs and the
existing copyable result boundary. Bodies do not create windows/descriptors or
mix readonly and mutable roots. Parent setup may read the original root length
and otherwise compute closed copyables; the joined tail may access the original
edit root only after await. Existing explicit spawn authority, scalar/singleton-
zero parent Result, source order, snapshots and compiler budgets remain.

Every reachable writable worker operation MUST use only its admitted child
through the checked Source call graph; a signature alone cannot establish that
footprint. Mutable workers gain no provider/foreign, owning or other effect
permission. Copyable captures keep their independent physical snapshots;
writable descriptors MUST remain distinct checked children.

All selected capture scalar/domain and window geometry checks MUST precede launch.
The parent stays unavailable for conflicting access until the join. Opened child
windows MUST end on every joined continuation before Source result publication,
payload guards, returning parent authority or cleanup. Complete emitted Core MUST
admit the exact window/call graph; the Surface structural classifier is not a
native lifetime or aliasing proof. Existing Core disjoint-byte windows and five-
outcome parallel dispatch suffice without a new Core primitive or native ABI.

Ordinary Source Result Err remains initialized application data, including zero.
Worker Core trap/refusal follows the existing joined-trap policy; launch refusal
retains the existing unstarted/no-worker policy. Both workers MUST settle before
tail observation/propagation. Writes already made by either worker remain visible:
no rollback or automatic serial retry is introduced. Invalid prelaunch geometry
must execute no worker. The [dedicated qualification](../../surface/tests/concurrency/disjoint-byte-workers/QUALIFIED.md) distinguishes
eight independent main histories from a separate native launch-denial treatment;
only actual saved byte/canary/join observations establish their finite scope.
Earlier readonly-task and accumulated full pins stay separate. No global purity,
foreign-alias, general race-freedom, fault-quiescence, performance/size/token or
native-refinement theorem follows.

The separate [module/post-join study](../../surface/tests/concurrency/disjoint-byte-modules/QUALIFIED.md) records already admitted
public imported workers, exact public contract domains/private implementation
visibility and parent read/store after await. It reuses the original eight input
contexts with separately frozen post-join byte expectations; those are new
composition observations, not eight new independent inputs. The original
standalone packet retains its own pins and results. No new compiler permission,
API schema, Core or ABI contract is introduced by this qualification.

<a id="s-task-001"></a>
**S-TASK-001 - One joined copyable child.** The development connector admits one
terminal top-level `scope jobs` containing, in order: a fresh
`child := (spawn jobs { return child_fn(args...); })?;`, a fresh foreground
closed Source-call binding, one fresh `background := await child;`, and ordinary scalar
control flow. After await, scalar bindings/assignment, if, while, count loops,
break/continue and early returns use the ordinary lexical and loop rules. Every
function path MUST return; no synthetic final return is required when both arms
return. Tail bindings and transitive helpers remain closed scalars or the
scalar-payload outcomes or direct scalar-leaf records described below. The enclosing result MUST have scalar success and
an exact nominal error domain whose bounds are0..0. No error-type spelling is
special. Spawn authority follows S-EFFECT-001, including inferred private calls.

Both computations MUST call closed, effect-free Source helpers with
scalar or bare named known copyable record/outcome inputs, optionally one
exact incoming `view input:Bytes` or `view input:Words` root, and scalar,
direct scalar-leaf record or Source-defined copyable outcome outputs. Every
payload field MUST be a numeric domain, Bool or known Source copyable record
whose flattened leaves are scalar. This includes Result success/error payloads
and mixed named alternatives under existing logical-arity/leaf-width budgets.
Records retain exact nominal identity, recursive snapshots and declaration-order
leaves inside their active alternative. Replacing the original record or local
outcome after a saved copy MUST NOT alter the saved payload. Owning alternatives
and Core-backed variant mappings remain excluded. A direct record result MUST be the known Source record schema
with a nonempty flattened scalar-leaf layout. Nested records retain exact nominal
identity and independent snapshots under the existing record budgets. Ordinary
copyable construction, field projection/replacement and destructuring MAY compose
inside workers and the post-join tail. Mutation of an earlier point/frame MUST NOT
change a saved snapshot. No owning or Core-backed variant task actual is admitted. In S-TASK-001's original profile, the only view actuals admitted are the
bare incoming normal readonly Bytes/Words parameters described below.
S-TASK-002 separately admits exact complementary mutable byte-window captures. Empty variants
are ordinary values, never launch failure or unavailable worker output. Named
outcomes retain exact nominal identity, active-tag payload checks and zero padding
for inactive words. Exhaustive post-join matching uses the ordinary Source rules. Application Ok/Err is an ordinary worker
value: even Err0 does not mean launch refusal or Core trap. After await, exact
Outcome locals and exhaustive matching MAY select parent policy. Pure transitive
helpers may carry these copyable scalar outcomes under their existing contracts.
Inside these pure worker/helper bodies, existing postfix `?` MAY forward an
application error only when its nominal error contract exactly matches the
worker/helper return contract. It returns an ordinary initialized Result; it
does not become a Core trap or cancel the other computation. After immediate
await, the parent tail MAY also use existing postfix? on a settled copyable
Result, requiring the exact enclosing nominal error contract. The shared
singleton Fault0 contract deliberately permits application and launch errors to
have identical words; that is an explicit source policy, not an inferred phase
identity. Both workers MUST join before any tail propagation. A worker trap
therefore wins over an application error that the tail would otherwise forward.
Earlier tail guards retain their ordinary evaluation order. The task observation
MUST NOT be used as a Result. Before launch, ordinary pure setup MAY instead
propagate an application error whose nominal contract exactly matches the parent
Result error contract; this completes the parent before any child exists.
Root public/private functions and imported functions have identical worker
eligibility. Visibility MAY expose an ordinary Source API but MUST NOT replace
loaded-body purity checking or grant effects/provider access. Every reachable
body and declared/required effect remains checked; an API signature alone is
insufficient. Existing module freshness and canonical nominal identities apply.
Scalar names/literals and bare named known copyable record/outcome actuals are admitted;
constructor/field expressions at the capture site remain unsupported. Purity is checked transitively;
providers, owners, other views, host values, effectful declarations, nested spawning,
observation storage/escape/repeated await and loops around the scope are excluded.
Before the terminal scope, ordinary scalar or known copyable record/outcome
bindings, construction, field replacement/destructuring, assignment, branches and
loops MAY compute capture values. Exhaustive matching over known copyable Source
outcomes MAY select those values, including ordinary Err0 as application data.
Payload bindings remain arm-local; an explicitly assigned outer scalar or record
retains its normal snapshot semantics. A continuing arm rejoins before the terminal
scope. Ordinary early return and exact-error Result propagation MAY complete the
parent during this pure setup. Such a path MUST NOT attempt launch or create an
observation; an armed host refusal cannot replace its ordinary Ok/Err outcome.
Public spawn authority remains required for the function, including when selected
inputs take an early path: effects are capability bounds, not instruction counts.
A checked setup trap remains a trap, distinct from application or launch Err0.
Every path which actually launches work still MUST settle it through the selected
immediate await. This setup MUST remain closed and pure, with
no owner/host/provider access, other view capability, effectful helper or task
operation. Its guards execute before launch; a setup trap MUST NOT become launch
Err0 even when the host is armed to refuse a thread. The final scalar values
are snapshotted at the existing dispatch boundary. The observation has no copied word representation.

The normal readonly-byte profile MAY share its one exact incoming `view Bytes`
root between both computations. Its original binding MUST itself have readonly
Bytes type and explicit view access; converting an edit actual to a readonly
formal MUST NOT grant task authority. Source reader helpers, setup and joined
tail MAY use explicit-domain length/indexed-byte projections. Typed byte reads
retain existing bounds/domain guards. Pure transitive calls MUST remain closed
Source bodies with the same exact access restrictions. No host capture, window task actual, stored/returned descriptor, edit root or
escaping loan is admitted by this readonly profile. S-TASK-002's separate bounded
mutable-byte exception does not downgrade an edit root to readonly authority.
The enclosing synchronous caller MUST keep backing valid and unmodified until
join; this is the existing host lifetime obligation, not a new race theorem.

The normal Words profile MAY similarly lend its same exact incoming readonly
root to both computations, with explicit-domain word length/index projections.
Both calls MUST name that root. Scalar guards retain their normal order; no
whole-array element-domain guard is inserted before launch. A full-width word
narrows only when its selected read executes. Task windows, edits, stored views,
multiple roots and mixed host/resource capabilities remain excluded.

Words lowering MUST create two distinct readonly child spans in an outer checked
frame, call a dispatcher taking those spans as separate incoming formals, and
settle the child loans after the joined call. It MUST NOT duplicate a bare span
slot or admit direct local-span parallel captures. Both helpers retain incoming
views on both ordinary exits. An internal five-way status preserves both-success,
left-only, right-only, neither and unstarted outcomes. Only both-success exposes
worker result cells as Source values; normalized unavailable words are never
interpreted as results. Unstarted returns represented Launch0; worker or frame
refusal propagates the enclosing trap. Frame failure restores the common word
shape before that trap. Existing 128 generated task-helper, 256 slot and 8192 line
budgets include both new helpers and elaborated temporary/literal slots. Host
backing MUST remain valid and unmodified until join. No new Core operation,
span-mobility exception, public task ABI or native theorem is implied.

Source capture checking is child-first; each scalar argument occurrence becomes a
fresh physical Core slot, even for repeated names/literals. Every named record or outcome
capture similarly receives a distinct complete flattened snapshot before dispatch,
even when both computations name the same binding. Outcomes include their tag,
active payload and canonical inactive padding under existing Source schemas.
Source-known Result and named sum inputs may carry the already admitted scalar
and scalar-leaf record payloads; Core-backed or owning variants remain excluded.
Workers may replace their local outcomes or update local record copies under
ordinary value rules; earlier saved copies, the other arm's input and the parent's
original values MUST remain independent. Existing exact nominal
identity, leaf-type/layout budgets and Source purity checks remain mandatory.
The readonly Bytes
argument instead forwards the same incoming typed immutable descriptor without a
word copy. Existing Core admission permits this particular overlapping read;
it does not waive scalar snapshot or exclusive-custody rules. Both call modes emit
real worker procedures with initially vacant result words. A scalar result has
one cell; an outcome has a tag and its bounded payload cells. A scalar Result
has two cells; a named outcome with up to three scalar payloads has up to four.
Each normal worker
exit initializes its complete result, and Core refusal leaves every result cell
vacant. Direct records have only their declaration-order flattened leaf cells, without
a synthetic tag. Different worker result widths retain their separate complete cell lists. Core dispatch runs
the right child on a pthread and foreground work in the caller. All ordinary
worker outcomes join before selection. Both-success binds the exact foreground/
background results; either guard refusal propagates the enclosing trap after
restoring the common word frame across every result cell. Worker application
Err remains an initialized result selected only on the both-success Core edge;
it neither traps nor skips the other worker. A prelaunch parent-input trap starts
no worker.

Launch refusal leaves captures intact and returns represented Err0 immediately,
before foreground execution. It MUST NOT run the child serially or pretend a job
started. The public native failure/pointer-sentinel/value-root rules remain
unchanged. Native join/cancellation-disable failures remain fail-stop host
boundaries, not modeled recoverable Source errors. Two independently fallible
Source spawns need two launch gates and are not part of this slice.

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

**Core target available in this edition.** Typed storage can dispatch two named procedures. Custody transfers and joined view descriptors occupy distinct actual slots. Repeated Source scalar values and literals require distinct physical capture slots for every occurrence. Readonly certification does not waive Core parallel capture disjointness. Until the join, workers may borrow compatible live view parameters of the enclosing procedure: word spans, byte views, and shared references or slices of `word`, `f32`, or `f64`. A helper can read a slice and an element reference from the same vector. Its caller retains the backing. A generic Core helper infers the element requirement through its calls. Each required element binding at that join must provide `word`, `f32`, or `f64`. Overlapping readers are allowed, and a writable byte range must be disjoint from the other arm’s access. The caller selects a continuation from both ordinary worker outcomes or recovers its unchanged state on launch refusal. A Surface lowering to this target must establish the capture, custody and completion rules above. Surface S0 still has no public authoring or automatic lowering for that general worker form. D54’s bounded private operation bodies retain their existing admission. [Core worker rule](../../core/spec/SPEC.md#vc-008) · [Core library and real resource transfers](../../core/bench/concurrency/mobile-buffer/README.md)

## Cancellation and quiescence

<a id="vc-009"></a>
### VC-009 - Cancellation is a protocol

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
**S-MODULE-001 - Bounded pure modules.** The development compiler admits imports
of nominal domains and pure scalar/Result functions. The entry file's resolved
parent directory is the project root for this invocation. `import units;` loads
`units.vive`; `import math.units as u;` loads `math/units.vive` beneath that root
and binds `u`. An imported file MUST declare exactly the requested module path.
The entry's own filename need not equal its declared path. Nested imports use
this same root, not their containing directory. There is no network lookup,
automatic installation, implicit prelude or runtime module loader.

Imports MUST precede declarations. A qualifier is unique within its module;
`qualifier.member` may name a public domain, a public named outcome or a direct
public function.
Private declarations remain module-local even when another module has the same
spelling. Ordinary public function declarations MUST have explicit scalar, Bool or
S-OUTCOME-006 copyable or S-LIBRARY-005 explicit host input contracts and an explicit scalar, scalar-payload
Result or S-MODULE-002 named output. S-MODULE-004 forwarding declarations derive these closed contracts from
one imported public target. Every
nominal type in that public signature MUST itself be public. Private helpers retain bounded exact
monomorphic inference, including supported copyable Result parameters. All loaded
bodies are checked, including unused private functions and unused imports.

In a determined Result context, bare `Ok(x)` or `Err(x)` denotes the
corresponding constructor. Names in its scalar payload resolve in the defining
module, including functions or domains named `Ok` or `Err`. Explicitly qualified
calls retain their named target. An absent local scalar target MUST NOT capture
a same-named entry-module declaration. The [lexical regression corpus](../../docs/spec/results/surface-module-lexical.json)
checks these distinctions, including nested `Ok(Ok(n))`, with and without
unrelated entry helpers.

A domain's identity is its declared module path plus its name. Aliases, diamond
imports and moving the project directory MUST NOT change that identity. Equal
ranges in different modules remain distinct; crossing them requires the existing
explicit checked conversion. Each canonical file is loaded once. Conflicting
module identities, cycles, missing files, mismatched declarations and paths
escaping the root through symlinks MUST be rejected. The development limits are
32 files including the entry, a longest dependency path of 16 edges and 256 KiB
aggregate UTF-8 source. Each file retains the 64 KiB and existing lexical limits.
A previously loaded dependency still contributes its depth to each importer.

For example, `units.vive` can contain:

```vive
module units;
pub domain Count = 0..7;
step(n) -> Count { return n + 1; }
pub next(n:Count) -> Count { return step(n); }
```

An entry in the same project can use its closed public contract:

```vive
module client;
import units as u;
pub run(n:u.Count) -> u.Count { return u.next(n); }
```

Calling `u.step` is private-access misuse. Calling `u.next` with seven traps at
the imported addition; the trap retains its originating file and publishes no
callable result. Generated Core source maps and Surface diagnostics identify
relative originating files rather than concatenated synthetic line numbers.

The linked graph lowers through the existing scalar/Result Core paths and both
call strategies. Public API queries expose root exports and their closed
canonical domain contracts. They omit imported private implementation domains;
selected fingerprints ignore private body edits. Every query still checks the
whole graph. This is source composition, not separate compilation or a cache.

A source edit therefore MUST NOT use an API fingerprint as its freshness token.
The experimental [editor and context query](../EDITING.md) bind every loaded
source file, including private bodies, to a complete graph revision. Only the
entry file is atomically replaced; external writers can still race after the
last check. The source-only revision leaves compiler versions and external libraries unbound.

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

<a id="s-module-002"></a>
**S-MODULE-002 - Named outcomes across pure modules.** The development compiler
also admits public named sums with zero to three copyable scalar payloads per
alternative. The declared module path and sum name define nominal identity;
aliases, relocation and diamond imports preserve it. Equal alternatives or word
layouts in two modules MUST NOT erase that distinction.

Every public sum MUST expose only public numeric payload domains or Bool, even
if no function uses it. A public function accepting or returning a sum MUST name a public sum
with that closed payload contract. Public Result payload domains MUST also be
public. Private sums and helpers remain private. Explicit copyable outcome
inputs follow S-OUTCOME-006; nested outcome payloads, records and generic imports
remain unsupported. Private resources and Core bindings have the separate
S-MODULE-003 contract. Private copyable outcome inputs
retain the existing explicit or monomorphically inferred contracts.

Bare tags are interpreted under a determined outcome contract. Scalar expressions
inside their payloads resolve in the defining module; `Value(Value(n))` can pair
a constructor with a same-spelled scalar helper. An explicitly qualified call
retains its public function target. A helper whose name matches an alternative
of its own outcome return MUST be rejected before module qualification. In a
definite expression context, a known function supplies its declared return
contract for input inference, including a different named outcome. These contexts
include unannotated local initializers, assignment right-hand sides, scalar
operands, match inputs and postfix propagation operands. A replacement does not
establish an unannotated input's entry outcome contract. A determined expected outcome still takes constructor
priority. Unknown constructor-argument contexts MUST NOT invent an outcome
contract from a same-spelled function. An untyped bare constructor without a
determined outcome remains an inference error.

For example, an imported module can publish:

```vive
module reports;
pub domain Code = 0..7;
pub sum Report { Value(Code), Failed(Code), Both(Code,Code), Empty }
pub ready(n:Code) -> Report { return Value(n); }
```

A client can return `r.Report` from `r.ready(n)`, bind/copy that complete value,
and exhaustively match its alternatives after `import reports as r;`. Constructors
reset inactive payload words. Existing declaration-order tags and maximum-payload
word transport are unchanged; a trap publishes no caller output.

Whole-module APIs expose root-public sums and sums required by root-public
results, with their ordered alternatives and required scalar domains. Selected
APIs expose only the selected closed contract. Imported unused/private sums and
implementation-only domains MUST NOT leak into these responses. Private body
edits preserve fingerprints; alternative reordering changes the tag contract and
fingerprint. Source freshness still uses the complete graph revision separately.

The [independent corpus](../tests/modules/outcomes/README.md) and
[follow-up evidence](../../docs/spec/results/surface-module-outcomes.json) retain
both lowering strategies, Reference and native output, refused visibility/type
cases and an admitted payload-order mutation. This is finite evidence for pure
module composition, not a general native-correctness proof or resource connector.

<a id="s-module-004"></a>
**S-MODULE-004 - Static imported forwarding.** A module may declare a
private or public forwarding function by selecting one directly imported public
function and binding zero or more named scalar formals to literals. The separate
private provider form is specified by [S-OWNER-008](#s-owner-008); it does not
extend this imported value profile:

```vive
module client;
import policy;
pub run = policy.combine(success:0);
```

The target MUST have closed scalar, Bool or S-OUTCOME-006 copyable outcome inputs
and a supported scalar, Result or copyable named-outcome result. The bounded
byte extension below additionally admits an incoming read-only Bytes view. A
value-only target may itself be an imported forwarding
declaration. Target lookup preserves qualified visibility and canonical nominal
identity; private, missing, unqualified and non-function targets reject. This
profile also admits private resource implementations under S-MODULE-003 when
one explicit checked Core provider is supplied. Public inputs and results remain
values; private provider prototypes and finalizers cannot be forwarding targets.
Every loaded binding/body remains checked, including unused declarations. Calls
through forwarding declarations retain transitive acquisition restrictions: an
acquiring target cannot run while its caller holds an owner. No new owner, loan,
cleanup policy or host authority follows from the shorter declaration.

Each binding names exactly one existing target formal. Duplicate or unknown
names reject. Values MUST be integer or Bool literals, optionally parenthesized;
arithmetic expressions, names, calls and captures reject. The literal MUST match
the formal's scalar kind and domain. Bool and numeric literals are not
interchangeable. A forwarding name matching an alternative of its own result
contract rejects under the same rule as an ordinary function.

The derived parameters are exactly the unbound target formals, retaining their
names, order and nominal contracts. The result contract is unchanged. Bindings
may appear in any source order; the synthesized call MUST pass every actual in
the target's declaration order. Binding all formals creates a zero-argument
function. An unused unbound input still receives its complete public boundary guard,
including outcome tag, active domains and inactive padding. An outcome parameter
MUST remain unbound; scalar literals cannot supply its complete contract.
An ordinary trap publishes no output, including when a bound Bool selects a
permanently refused ordinary Result.

Within the normal S-MODULE-006 Bytes/count graph, an imported public defined
byte function MAY be forwarded with the same syntax. Its builtin Bytes input
MUST remain unbound with its existing view access. S-MODULE-007 additionally
admits forwarding in the exact mutable two-module graph, including without count
loops. There, derive the actual target's view or edit mode only for its builtin
Bytes formal. A type's spelling alone MUST NOT grant a capability. Scalar literal
bindings, canonical nominal contracts, formal order and result checks remain.
A literal cannot supply a root; owner/take/host access is not inferred.
Words access requires the separate bounded S-MODULE-008 contract.

The original preflight MUST derive eligibility from the actual public defined
target in complete current module/alias/public facts, without inventing a
placeholder signature or cached approval. Reconstruct and recheck complete
Linked partitions after elaboration. Only the qualified client may forward;
private/missing/prototype targets, operation units, root bindings and unsupported
graphs reject. In a mutable graph, a scalar-only target cannot gain this byte
forwarding exception. The library remains import-free. Existing pure-readonly
forwarding rules are unchanged; this adds no arbitrary chain or module graph.
The [mutable forwarding study](../tests/libraries/mutable-byte-forwarding/README.md)
keeps explicit controls, reused effects, local source counts and complete costs
separate. Static declarations retain no block-editor authority.

Elaboration creates an ordinary checked forwarding body, without a callable
value, closure allocation or new Core operation. The total work budget is 8,192
synthetic positions: each declaration contributes its full target argument
count plus its unbound parameter count. The compiler MUST reject before
constructing a body that would exceed that total, including unused declarations.
Existing module, source, acyclic-call and backend budgets remain in force.

The public API MUST equal the equivalent explicit wrapper's closed API. A target
formal change updates or invalidates that derived API; the compiler MUST NOT
retain an old copied signature. A target body edit may preserve the API but
changes the complete source-graph revision. Source maps identify both the
declaration and target body. Context retrieval shows the actual declaration and
resolved contract, and includes reached target bodies when requested. A body
editor MUST refuse the declaration without modifying any source because it has
no authored block.

The [independent forwarding corpus](../tests/modules/forwarders/README.md)
preserves the initial 33 cases and adds eleven later asymmetric peer holdouts.
The unchanged 192-case policy workload exercises both import spellings. At
`0454add4`, both native compilers pass 944 Reference and 2,832 native observations
each, both call strategies, located refusals and admitted literal/position
mutations. This is finite execution evidence; source-size counts and whole-agent
cost remain separate. No existing explicit wrapper requires migration.

The [private-resource extension](../tests/modules/resource-forwarders/README.md)
retains the original 42 physical-owner cases and a literal-binding holdout. At
`e7eda420`, Clang/GCC each pass 608 Reference and 1,824 native observations, seven
located refusals, absent-provider rejection, 40 host-grant refusals and four
admitted mutations. Actual public APIs and emitted Core/C equal the explicit
controls. This adds no new Core operation or native-refinement theorem.

<a id="s-module-003"></a>
**S-MODULE-003 - Encapsulated resource modules.** A bounded module graph may
contain private resource declarations and private scalar, acquisition, edit and
consuming-finalizer bindings to one explicitly supplied `--core-library FILE`.
That provider MUST pass the existing public Core query and binding checks.
Omitting it rejects the graph. All loaded declarations and bodies are checked,
including unused bindings. A public module function still accepts only scalar
or Bool inputs and returns a closed scalar, Result or copyable named outcome.
Resource types, owner parameters, owner results and provider prototypes MUST NOT
cross this closed-value boundary. S-MODULE-005 defines a separate bounded
resource-module interface; it does not widen host entries.

A resource's Surface identity is its declared module path plus its name.
`worker.Lease` and `mirror.Lease` remain distinct even when both use Core's
`Lease` representation. Import aliases MUST NOT alter either identity. The
original private prototype and resource spellings select the exact public Core
declarations for implicit bindings. S-LIBRARY-002 instead selects an explicit
physical target; it does not change the module-qualified Surface identity.
Both target forms remain separate from Surface qualification. The finalizer resolves in its defining Surface module before
qualification. Generated cleanup MUST call the validated provider procedure,
never an importer helper with the same spelling. Surface qualifiers confer
neither private Core access nor foreign authority. Native export still requires
the explicit grant for the provider's canonical declaring module.

For example, the [qualified resource fixture](../tests/modules/resources/README.md)
keeps `Lease`, its acquisitions and `finish` private inside `worker.vive`.
Its client needs only the public value contracts:

```vive
module application;
import worker as w;
pub run(flow:w.Flow,value:w.Value)->w.Report {
  return w.run(flow,value);
}
```

Linking preserves all existing custody rules: at most four directly acquired
live owners with strict LIFO consumption, at most one retained owner parameter
in a private helper, and refusal of a transitive acquiring helper while any
caller owner is live. Ordinary outcomes retain their explicit finalization
policy; modeled Surface traps run the selected cleanup continuations. Imported
owner-transition sums outside S-MODULE-012/013, unsupported public custody, borrowed or anchored owners, generic
providers and multiple Core providers remain unsupported. Arbitrary provider
faults and cancellation acquire no new guarantee.

Public APIs expose closed value contracts without private owner/provider
declarations. Read-only context may include private dependency source when
given an explicit checked provider. The source revision covers the complete
Surface graph, not the provider identity or its execution authority. The
root-only edit writer has no provider argument and MUST fail validation rather
than certify or apply edits to such a graph.

The [retained execution record](../../docs/spec/results/surface-resource-modules.json)
compares 42 unchanged literal cases across both roots, entries and call strategies:
336 Reference and 1,008 native observations per compiler, with Clang/GCC
O0/O2/ASan+UBSan. It retains located refusals, missing/wrong foreign grants and an
admitted wrong-physical-owner control. Existing Core operations, result transport
and review pins are unchanged. This is finite connector evidence, not native
refinement, general resource coverage or a measured token reduction.

<a id="s-module-012"></a>
**S-MODULE-012 - Private owning alternatives behind a value API.** An ordinary
resource module MAY keep a private named owning outcome and its private checked
provider bindings behind S-MODULE-003's closed scalar/copyable interface. Each
resource payload MUST name a private ordinary resource defined in that same
module, with its checked consuming finalizer. Each owning arm contains at most
one owner and one numeric-domain or Bool scalar. Other arms contain only the
existing bounded scalar payloads. Nested Result/sum payloads, record metadata,
pending duties and imported resource payloads remain refused. Public owning sums
require the separate S-MODULE-013 profile below.

A consuming stored-variant prototype MUST itself be private, with its named
result and every resource carrier private to that defining module. Linking
preserves qualified Source identities, exact Core carrier selection, per-exit
consumption, selected-arm guards and lexical finalizers. An equal physical
representation MUST NOT authorize another module's nominal policy. Unused
declarations and complete dependency/provider authority are still checked.

The public client API exposes only closed value contracts. It grants no native
owning entry, implicit settlement, new capability, foreign trust or inferred
error policy. Core refusal still bypasses cleanup of the consumed original;
pre-call narrowing and selected-result narrowing keep their distinct duties.
Both explicit call strategies use existing Core calls, variant storage and
cleanup. Automatic resource planning remains excluded.

[Independent module controls](../tests/modules/private-owning-variants/CONTRACT.md)
adapt the retained writer policy. This is informed reuse, not a new independent
resource-history cohort. Its [finite qualification](../tests/modules/private-owning-variants/QUALIFIED.json)
separates original/cleanup native file effects from the later scripted CloseErr7
score holdout. S-MODULE-013 separately admits public Source contracts; provider-
mutation coverage and complete agent costs remain separate gates.

<a id="s-module-013"></a>
**S-MODULE-013 - Public Source-only owning contracts.** A resource module MAY
publish a bounded named owning outcome and explicit checked provider operations.
Each owner payload MUST name a public ordinary resource declared in that same
module, with an explicit checked consuming finalizer. Each owning arm has at
most one owner and one numeric-domain or Bool scalar; other arms contain only
bounded scalar payloads. Every exposed payload type MUST satisfy public closure.
Private finalizers remain private to their defining module and MAY be selected
there for generated cleanup. A client cannot call them directly.

Binding authority MUST include resource payloads reached through a named result,
including a result whose provider takes no owner input. An importing module MUST
NOT bind another module's owner policy, even when its Core representation is
equal. Public provider targets remain explicit. The existing binder checks exact
Core types, input/exit masks and stored alternatives; no second authority is
inferred from public visibility or physical equality.

Clients MAY match these operation results, move stored outcomes once and settle
the selected owner through the published operations. Retry, discard, resolution
and error precedence remain authored policy. Incoming owning-sum parameters
require the separate private S-MODULE-015 or public S-MODULE-016 profile below. Explicit direct
Source-body returns and eligible zero-binding aliases require S-MODULE-014.
Inferred carrier results and broader forwarding aliases remain outside these
bounded profiles. Nested
Result/sum/record payloads, borrowed owners and pending duties remain excluded.
Direct-owner Source helpers retain their separately admitted access contracts.

Public owning operation APIs MUST expose their closed qualified resource/outcome
schemas and `surface_only` classification. Native owning entries remain refused;
clients with existing scalar entries use the unchanged Core calls, variants,
cleanup and host transport. Public Source visibility grants no native layout,
foreign execution authority, edit authority or automatic settlement.

The [independent contract controls](../tests/modules/public-owning-contracts/CONTRACT.md)
cover exact binding plans, closure, defining-module finalizers and authority
refusals. The [finite qualification](../tests/modules/public-owning-contracts/QUALIFIED.json)
separates informed runtime reuse, one independently specified client policy over
a retained stimulus, original/staged provider freshness and actual root-body
edit/native observations. Complete task costs remain open; admission alone
establishes no runtime or freshness guarantee. S-MODULE-012's private/private
contracts remain compatible. The former public-sum/private-owner refusal is
now a public-closure `S_VISIBILITY` diagnostic.

<a id="s-module-014"></a>
**S-MODULE-014 - Direct returned stored owning outcomes.** An explicitly typed
Source helper MAY return a checked public provider's existing stored named
owning outcome. The helper MUST have exactly one ordinary `take` resource
parameter; additional parameters MUST be scalar value contracts. Its declared
result MUST be the exact nominal provider result with an existing checked Core
carrier mapping. Equal layouts or arm spellings do not establish identity.

The final statement MUST directly return that public explicit provider call.
The actual in its consuming position MUST originate at the helper's resource
formal. Before this return, ordinary bindings and assignments MAY compute
copyable values. Existing elaboration checks types and the ownership checker
checks availability, prior consumption, transfer and cleanup; syntax eligibility
does not grant those facts. No new carrier representation is synthesized.

Caller arguments evaluate before transfer into the helper. A caller argument
trap leaves its original cleanup duty with the caller. After helper entry, a
pre-return trap selects the helper's exact input finalizer. The provider receives
the input only after its actuals evaluate. Ordinary Core refusal supplies no
carrier and MUST NOT cause a second cleanup of its consumed input. Successful
return transfers the selected owner and validates its payload before the outcome
escapes. An invalid payload selects that returned owner's finalizer, never the
old input's finalizer. Retry, discard and application-error policy remain authored.

Public helpers MUST satisfy the existing closed Source-only API rules; native
owning entry export remains `S_ENTRY`. Incoming owning-sum parameters use
the separate private S-MODULE-015 or public S-MODULE-016 profile. Inferred carrier results, bound/helper-chain
forwarding aliases, stored-name/constructor/nested owning
returns, multiple ordinary inputs, record/view extras and unmapped split-exit
carriers remain outside this profile. Private finalizers retain defining-module
origin and explicit provider binding authority is unchanged.

A zero-binding forwarding declaration, `relay = provider();`, MAY abbreviate
this exact helper when its immediate target is a public explicit provider.
Resolution MUST copy all parameter names, types and modes and the exact result,
then apply the same resolved S-MODULE-014 admission and cleanup checks. An empty
binding list forwards all formals; it does not invoke a zero-argument operation.
Bound arguments, authored-helper targets and alias chains remain excluded for
owning results. This abbreviation grants no provider or finalizer authority.

The [frozen return packet](../tests/modules/public-owning-returns/CONTRACT.md)
retains the earlier standalone refusal and independent transfer duties. Its
existing-package baseline separately observes Reference/native behavior and a
host counter that distinguishes helper entry from caller argument traps. That
baseline does not substitute for the new standalone emitter qualification.

<a id="s-module-015"></a>
**S-MODULE-015 - Private consumers of stored owning sums.** A private authored
Source helper MAY consume one already checked stored named owning sum. The
carrier parameter MUST have an explicit exact nominal type and `take` access.
Every alternative MUST contain exactly one ordinary resource with a checked
finalizer and at most one numeric-domain or Bool scalar. The carrier MUST already
have a checked provider mapping to a stored Core nominal. A generated lookalike,
physical layout equality or split-exit projection alone does not select this
convention. Existing public closure and defining-module authority still apply.
This all-owning-arm profile is retained; S-MODULE-017 separately extends the arm
shape to empty/scalar-only alternatives without relaxing the other conditions.

There MUST be exactly one such carrier input and no additional owning input.
Additional parameters MUST have explicit scalar value contracts. The declared
result MUST be scalar or `Result` with scalar success and error contracts. The
helper in S-MODULE-015 MUST have a private Source statement body. Public
consumers require the separate S-MODULE-016 profile; provider bindings,
incoming-carrier inference and native owning entries remain excluded.
Nested owning outcomes/products and borrowed/pending payloads remain excluded.
Exact private formal returns require the separate S-MODULE-018 profile. Existing product/Result consumers retain their
separate contract; this rule does not alter that profile.

```vive
finish(take report:w.WriteState)->Result[w.DoneValue,w.Code] {
  match report {
    Cleaned(clean) => { return w.close_clean(clean); }
    DirtyLeft(dirty,cause) => { return w.discard_dirty(dirty); }
    NoReceipt(unknown,cause) => { return w.release_unknown(unknown); }
  }
}
```

Arguments evaluate before transfer. A caller argument trap leaves the carrier
in caller custody. On helper entry the carrier's selected owner becomes the
helper's cleanup duty, including before scalar input/body guards. Destructive
matching consumes the envelope and opens only the selected payload duty. Every
normal arm MUST explicitly settle or transfer that duty. A trap selects the exact
active owner's declared finalizer once; it MUST NOT finalize both the envelope
and a payload already moved out. A terminal error still consumes its owner;
application-error precedence remains authored policy. A stored carrier MAY move
to one new binding; the old name cannot be reused, and no second consumption is
permitted. Equal Core carriers do not convert distinct Source nominals.

Private finalizers retain their defining-module origin and cannot be invoked by
an importing client. This profile grants neither provider rebinding authority nor
a native owning ABI; helper export remains `S_ENTRY`. Storing an opaque mapped
carrier does not destructure or refine its scalar payload. Selected scalar fields
are checked when destructuring binds them, before that match arm's body. An exact
formal-return helper can relay the envelope without exposing those fields.
The retained Code64 row therefore does not establish caller-before-helper
validation; see the [causal correction](../../docs/research/stored-payload-guard-correction.md).
Finite cleanup effects alone do not identify helper entry or guard timing.

The [frozen packet](../tests/modules/incoming-owning-sums/CONTRACT.md) separates
pre-implementation control/refusal receipts from implemented admission. The
finite gate at `c1db61819` (tools `7e9e230ad`) passes 52 Reference and 104 native
observations over 13 frozen contexts, both call strategies and native O0/O2.
All 288 commands have their expected statuses, including four missing-grant
refusals. The 65-test focused ownership/contract suite passes separately. These
are reused/additive contexts, not 156 independent histories; broader edit/task
costs, resource families and native refinement remain open.

<a id="s-module-016"></a>
**S-MODULE-016 - Public Source-only stored-sum policies.** A module MAY publish
an authored Source consumer of an already checked stored named owning sum.
This is the public counterpart of S-MODULE-015: it replaces only that profile's
private-visibility condition. Its exact stored provider mapping, one explicit
`take` carrier, one finalized ordinary owner per alternative, at most one
numeric-domain or Bool companion, explicit scalar value extras and scalar or
scalar-Result output requirements MUST still hold. S-MODULE-017 separately
extends the all-owning arm shape to optional ownership; all other conditions
remain. No new carrier is synthesized.

Every public parameter/result and exposed dependency MUST satisfy public closure.
An imported call MUST resolve to the original qualified policy and exact nominal
parameter contract. Equal layouts or scalar ranges do not establish conversion;
clients use existing explicit domain conversions when their contracts differ.
The same published policy MAY be called by separate scalar clients without
copying its settlement body. Evaluation, transfer, destructive match, linear move,
normal settlement and trap cleanup retain the S-MODULE-015 rules.

```vive
pub finish(take report:w.WriteState)->Result[w.DoneValue,w.Code] {
  match report {
    Cleaned(clean) => { return w.close_clean(clean); }
    DirtyLeft(dirty,cause) => { return w.discard_dirty(dirty); }
    NoReceipt(unknown,cause) => { return w.release_unknown(unknown); }
  }
}
```

The public API MUST expose the closed qualified resource/sum/domain schemas,
`take` access and `surface_only` classification. An owning policy entry remains
refused with `S_ENTRY`; scalar callers use their ordinary separate export path.
Private finalizers retain defining-module origin and remain unavailable to
importing source calls. Publishing an authored consumer grants no provider
rebinding, private-finalizer, forwarding-alias or native owning-ABI authority.
Incoming-carrier inference, extra owners, nested/borrowed/pending payloads and
carrier outputs remain outside this profile.

The [shared-policy packet](../tests/modules/public-owning-consumers/README.md)
retains equally factored take-Dirty and take-WriteState controls, two scalar
clients and the original writer effects. The 71-method focused admission/API
suite passes, including exact closure and ten authority/type/mode neighbors.
The separate public gate at `c4e3e97f0` / tools `876cc78d8` passes 590 expected
command statuses, 104 Reference / 208 full native observations over 13 reused
contexts, two clients, both call modes and O0/O2. Eight exact APIs, four checked
provider-bound contexts and distinct native-entry/grant refusals pass. These are
finite public-boundary results; private-profile receipts remain separate. A separate normal editor gate passes 39 expected statuses and replays four
actual saved candidate phases through 40 Reference / 80 native observations at
`35f39076e`, including stale refusal, A-only editing and restoration. A fresh
narrowed control has a distinct pre-flush argument-failure history. These finite
transactions do not establish general editor correctness or captured facts-basis
authority. No complete agent-cost, performance or native-refinement claim follows
from sharing the policy.

<a id="s-module-017"></a>
**S-MODULE-017 - Stored sums with optional ownership.** Private S-MODULE-015 and
closed public S-MODULE-016 consumers MAY additionally accept empty or scalar-only
alternatives. The named sum MUST have at least one alternative containing an
ordinary resource with a checked finalizer. Every alternative MUST contain at
most two direct fields and at most one such owner; all other fields MUST be
supported numeric-domain or Bool scalars. Entirely scalar sums retain their
copyable value convention and MUST NOT acquire an owning input convention.

The exact checked stored provider mapping, one explicit `take` input, explicit
scalar value extras, scalar/scalar-Result output and authored Source body remain
mandatory. The whole potentially owning envelope is linear even when its runtime
arm is empty: it moves or is destructively matched once, never implicitly copied.
A no-owner arm introduces no resource duty. Normal settlement and trap cleanup
MUST select only the active resources; an empty or scalar-only arm MUST NOT cause
an invented finalizer call. An owning arm retains its existing exact finalizer
and normal settlement obligations before or after destructive matching.

```vive
finish(take held:Delivery,number:Value)->Result[Value,Code] {
  match held {
    Empty => { return Ok(number); }
    Granted(ticket) => { return settle(ticket); }
    Denied(reason) => { return Ok(reason); }
  }
}
```

Selected scalar payloads still require their declared guards. A scalar-only
payload refinement trap publishes no result and has no selected resource to
finalize. Nominal identity, original finalizer origin, public closure and provider
binding authority are unchanged. This extension grants no nested/product/loan/
pending payload, extra owning input, carrier inference or constructor permission.
Unmapped lookalikes remain excluded; public owning entries still refuse `S_ENTRY`.
Exact private formal returns require separate S-MODULE-018; public carrier
returns are not granted. There is no new ABI, default, representation or automatic
normal-exit policy.

The [optional-owner packet](../tests/modules/optional-owning-consumers/README.md)
reuses the existing stored `Delivery` provider and matching control. The private
and explicit public-facade baselines retain their earlier candidate refusals.
The 20-method focused admission suite passes. The
[guarded receiver](../tests/modules/optional-owning-consumers/check.py) qualifies
at `87b71c89c` with tools `67ae26ef9`: 112 Reference and 224 native observations
across 32 private/public, control/candidate, placement/refinement and call-mode
cells, with native O0/O2. The 14 contexts repeat retained inputs and additive
guard/refinement controls; matrix repetitions are not independent histories.
All 206 commands have their expected statuses, including eight native-entry
`S_ENTRY` refusals. Reference observes both Result words and held0; native observes
words, sentinels and canaries. Neither measures exact native finalizer/free counts
or external OS close behavior. Zero held elements do not remove those limits.
No native theorem, whole-agent cost or performance gain is established.

<a id="s-module-018"></a>
**S-MODULE-018 - Exact private stored-envelope returns.** A private authored
helper MAY return its original explicitly taken stored named envelope. Both the
helper and result nominal MUST be private. The explicit result MUST be the exact
input Source nominal with an existing checked provider storage mapping. There
MUST be exactly one explicit `take` envelope input; extras MUST have explicit
scalar value contracts. S-MODULE-015/017 arm-shape and linearity rules still apply.

The final statement MUST be `return formal;`, naming that original input binding.
Preceding statements MAY only bind or assign scalar values under existing type,
range, effect and custody checks. The resolved return origin MUST be the formal;
an alias or equal physical carrier cannot substitute for that identity.

```vive
relay_delivery(take held:Delivery,gate:Guard)->Delivery {
  checked:Tiny := Tiny(gate);
  return held;
}
```

Successful return moves the complete active envelope into the caller's distinct
success-only output without destructuring, retagging, copying or finalizing it.
Caller arguments evaluate before transfer; a helper guard trap selects only its
active input cleanup and publishes no envelope. After successful return the
caller owns the returned envelope and its later trap/settlement obligations;
the old caller input and helper duty MUST NOT be finalized a second time.
Empty/scalar-only arms remain linear envelopes but introduce no resource duty.

S-MODULE-018 retains private helpers/private nominals; S-MODULE-020 separately
admits exact formal returns of public nominals. Inferred outputs, returned aliases,
constructors, additional owners and nested/pending payloads are not granted. Direct returned
private Source calls require the separate S-MODULE-019 extension. S-MODULE-014 public-provider returns and S-MODULE-016 public consumers
retain their separate conditions. Provider/finalizer authority and native owning
entry refusal remain unchanged; there is no new representation or ABI.

The [frozen packet](../tests/modules/private-envelope-returns/CONTRACT.md) retains
its earlier scalar-output refusal separately. The 23-method focused suite passes.
The finite gate at `df50ab3a5` / tools `f3ba2aeab` passes 36 Reference and 72 native
O0/O2 observations across four control/candidate and call-mode cells, repeating
nine normal/helper-guard/caller-guard contexts. All 26 commands exit0. Both Result
words, sentinels/canaries and Reference held0 are observed; exact native finalizer
counts and helper entry are not. No whole-agent cost, performance or native
refinement theorem follows from these repeated finite observations.

<a id="s-module-019"></a>
**S-MODULE-019 - Private returned-call composition.** A private stored-envelope
helper MAY end with `return callee(formal, ...);` instead of S-MODULE-018's direct
formal return. The explicit result and taken input MUST retain the same exact
private Source nominal and checked stored provider mapping. One explicit `take`,
scalar value extras and scalar bind/assign prefix conditions remain unchanged.
The actual in the callee's consuming position MUST be the original caller formal,
with its checked binding origin; a copied/aliased or equal-layout value is not
substitutable.

The target MUST resolve to a checked private authored Source function in the
same checked Source unit. Checked procedure identity, private name visibility,
exact signature/modes/result and one same-nominal take with scalar extras remain
mandatory. Same-unit eligibility alone grants no authority. Public targets,
provider/signature bindings and forwarding declarations do not qualify.

```vive
stage_middle(take held:Delivery,leaf_gate:Guard,wrapper_gate:Guard)->Delivery {
  checked:Tiny := Tiny(wrapper_gate);
  return stage_leaf(held,leaf_gate);
}
```

The callee is checked against its own admitted body/ownership rules; the caller
MUST NOT require a leaf callee or inspect its ending form. A callee MAY itself
return another checked Source call. Ordinary call validation continues rejecting
recursive components and enforces the existing computed call-height limit of 12;
this rule adds no graph algorithm or separate per-stage budget.

Existing argument evaluation, take transfer, consumed refusal, success-only typed
output and conditional cleanup rules apply at each call. A failed stage publishes
no carrier; successful composition transfers the complete selected envelope for
later caller matching. There is no implicit normal settlement or native owner ABI.
Public helper/result promotion remains outside S-MODULE-019; the separate
S-MODULE-022 profile covers bounded public-nominal Source call composition.
Output inference, returned aliases, constructors, extra owners and nested/pending
payloads remain excluded. S-MODULE-014 and product/Result returns retain their
separate boundaries.

The [additive packet](../tests/modules/private-envelope-call-returns/CONTRACT.md)
retains the earlier S-MODULE-018 returned-call refusal as historical evidence,
with independent direct and multi-stage controls. The 27-method focused
admission suite passes. The finite gate at `71188affb` / tools `bd7b613d8` passes
64 Reference and 128 native O0/O2 observations across eight cells; all 50 commands
exit0. Eight contexts repeat through two entries, treatments and call modes, not
192 independent histories. Exact native finalizer counts and helper entry remain
unobserved. No native theorem, whole-agent cost or performance claim follows.

<a id="s-module-020"></a>
**S-MODULE-020 - Exact formal returns of public stored nominals.** An authored
Source helper MAY return its original taken envelope when its explicit input and
result are the same public named owning sum with an existing checked provider
storage mapping. The helper MAY be private or public: function visibility controls
call availability and API publication, not custody authority. There MUST be one
explicit named `take` input, explicit scalar value extras and only scalar
bind/assign work before the final `return formal;`. Existing arm-shape, linearity,
exact Source type and formal-origin checks remain mandatory.

```vive
pub relay(take report:w.WriteState,gate:Guard)->w.WriteState {
  checked:Tiny := Tiny(gate);
  return report;
}
```

A scalar client MAY import this public policy, store its returned envelope and
later match or transfer it under the existing settlement rules. An importing
client MAY instead keep its own formal-return helper private. Such a helper does
not become importable. Published helper signatures MUST satisfy public closure;
selected APIs expose exact qualified sum/resource/domain schemas, `take` access
and `surface_only`. Private finalizers retain their defining-module origins and
remain unavailable to imported Source calls. Public owning entries still refuse
`S_ENTRY`; private entries may encounter visibility refusal first.

Declaration spelling only selects the pre-elaboration formal-return case; the
resolved exact nominal, provider map, original binding origin, modes and ordinary
ownership checks remain authority. Success transfers the complete envelope once;
a trap uses only the current selected cleanup and publishes no envelope. Empty
arms introduce no resource duty but do not make the carrier copyable.

S-MODULE-018/019 private-nominal profiles remain separate. S-MODULE-020 does not
itself admit public-nominal direct returned Source calls; those require the
separate S-MODULE-022 profile. Public helpers returning private nominals,
returned aliases, constructors, output inference, extra owners and nested/pending
payloads remain excluded. Existing direct public PROVIDER returns retain S-MODULE-014's distinct
authority. No provider rebinding, finalizer replacement, native owning ABI,
representation or new automatic settlement is granted.

The [qualification](../../docs/research/results/public-envelope-returns-linux-20261117.json)
retains the frozen packet, first failed harness run and corrected 33-method pass
separately. At `e7be1a941` / tools `9d5c39fa4`, the main two-client gate passes
104 Reference / 208 native observations; the separate private-client-helper subset
passes 6 Reference / 12 native observations. All 629 statuses are expected
(615 zero, ten trust refusals1, four public `S_ENTRY` refusals2). These repeat
retained contexts, not new independent histories. The writer actor observes finite
file/event/terminal counts; supplemented host canaries are checked. Independent
helper-entry timing, allocator counts and general native correctness remain
unproved. Full 2,856 methods pass at that qualification pin; the later ports-only
merge has a separate 33-method pass. No whole-agent cost or performance gain follows.
The [stored-payload causal correction](../../docs/research/stored-payload-guard-correction.md)
supersedes historical Code64-before-relay descriptions: opaque formal return
need not refine the scalar payload; the later selected match does. Frozen
publications, effects, statuses and counts are retained unchanged.

The separate [normal-editor follow-up](../tests/modules/public-envelope-returns/normal-tools/CONTRACT.md)
passes at `be4925d9a`: 39 expected statuses (37 zero, two `E_STALE` refusals2).
It narrows the imported policy Guard, preserves both client APIs, rejects old
revisions without file changes, publishes a fresh A-only body edit and restores
the original graph. The edit intentionally changes A's runtime guard policy.
Actual saved-phase replay at `0d0baf562` / tools `9d5c39fa4` passes 32 Reference /
64 native observations across 16 cells; 258 statuses are expected (242 zero,
16 trust refusals1). It consumes the four real snapshots, not an old unflushed
control or newly materialized substitute. All 16 publication values were frozen
before these targets. Their old-file revision is `7172ddcf0`, distinct from old
normal producer `9e6d4027c`; the additive
[provenance clarification](../tests/modules/public-envelope-returns/normal-tools/PROVENANCE.json)
preserves that distinction. These are finite saved-phase/editor observations,
not new histories, a fresh full suite, complete task cost or a native theorem.
Different guard failure locations still do not independently prove helper entry.

<a id="s-module-021"></a>
**S-MODULE-021 - Nested stored owning call arguments.** An ordinary checked
Source procedure call MAY supply a direct procedure-call result to an existing
explicit `take` parameter of the same exact stored named owning sum. The nested
result MUST have a checked stored provider mapping and the bounded shape admitted
by S-MODULE-015/016/017. Checked Source nominal identity and resolved producer
origin are required; equal physical layouts or an unresolved call are insufficient.
Existing signatures, visibility/public closure and defining-module finalizer
and provider authority remain binding.

Arguments MUST evaluate exactly once in authored left-to-right order. After a
nested call successfully returns its physical envelope, that argument acquires
an internal cleanup duty before any later argument evaluates. An inner refusal
publishes no result temporary. A later argument trap MUST clean only the current
selected owner and preserve its ordinary refusal, including when a consuming
cleanup terminal itself reports an error. Only after every argument completes
does the outer invocation transfer the temporary once to its `take` formal and
remove the caller's cleanup duty. The original consumed name cannot be reused.
Named bindings, matches and direct returns retain their existing custody paths;
this rule does not introduce a second duty for their results.

Opaque stored-envelope materialization MUST NOT add an eager scalar-payload
refinement. Selected scalar fields retain their existing checks on destructive
matching/binding; a relay may return the opaque envelope before those checks.
The [causal correction](../../docs/research/stored-payload-guard-correction.md)
also applies to malformed Code64 controls. Independent effect traces are needed
to establish evaluation order; terminal counts alone do not prove helper entry.

Only direct resolved procedure-call actuals in checked taking positions qualify.
Raw resources, constructors, split/Result/product results, borrowed or pending
payloads, additional-owner shapes and inferred ownership contracts remain outside
this extension. Existing loop restrictions, live-owner/selected-profile budgets,
callgraph depth/acyclicity and ordinary type/ownership checks still apply. It
changes neither the separate direct-return profiles nor native owning-entry
refusal (`S_ENTRY`); no new grammar, Core representation or native ABI is granted.

The [independent packet](../tests/modules/owning-call-arguments/CONTRACT.md)
freezes explicit-binding controls, writer publications and separate observable
ordering traces before target admission. Implementation is recorded at
`69fc44e9b`: all five tools build and 37 focused methods pass. The separate
receiver at `82150a15f` passes 1,034 expected statuses (1,006 success, 20 missing-trust
refusals1, eight owning-entry refusals2). Writer and chain cohorts each reuse
80 Reference / 160 native observations; the separate trace cohort adds
16 Reference / 32 native observations with exact native tag sequences and trap
prefixes. These are repetitions of ten reused writer contexts and four controlled
trace rows, not additional independent histories. Forty executables were retired
(1,261,568 allocated bytes). No fresh full suite, complete-task token benefit,
performance gain or general native theorem follows.

<a id="s-module-022"></a>
**S-MODULE-022 - Public-nominal returned Source calls.** A private or public
Source helper MAY directly return a checked Source procedure call that transfers
its original taken envelope. The helper MUST declare one explicit named `take`
input and the same exact public stored named sum result, with explicit scalar
value extras. The result MUST retain the existing bounded owner shape and
checked provider storage mapping. Only a final direct call after checked scalar
bind/assign work qualifies; arbitrary prefix control flow is not introduced.
Every prefix value MUST be scalar; this profile does not add copyable record
or outcome prefix work.

The callee MUST be either an ordinarily visible public Source function, including
an imported public function, or a private Source function in the caller's checked
unit. Original defining-module public visibility remains authoritative when
linking hides imported function declarations for emission. Path equality alone
is insufficient. The resolved procedure, full checked signature and modes MUST
agree; its one taking envelope input and result MUST have the caller's exact
Source nominal. The actual at that taking position MUST name the original caller
formal with its checked binding origin. All other callee inputs MUST be scalar
value contracts. Ordinary typing, prior-take/old-name checks and cleanup remain
mandatory; physical layout equality cannot supply authority.

A callee MAY itself return another checked Source call. Its ending form MUST NOT
be inspected to impose a leaf requirement. Existing callgraph validation rejects
cycles and enforces the ordinary call-height limit of 12. Each checked function remains
responsible for its own body, consumed input, refusal cleanup and success-only
stored result. Opaque returns do not add scalar payload refinement before the
existing selected match bindings. Public closure, private import visibility and
finalizer origins are unchanged. Public selected APIs retain exact qualified
nominals, explicit take access and `surface_only`.

S-MODULE-014's direct explicit-provider return, S-MODULE-019's private-nominal
composition and S-MODULE-020's original formal return remain separate profiles.
This rule grants no private-nominal public signature, returned alias, constructor,
output/ownership inference, additional owner, provider rebinding or private
finalizer invocation. Native owning entries still refuse `S_ENTRY`; no new ABI,
representation, grammar or implicit settlement is introduced. This linked Source
module profile does not qualify mixed-package public-return composition; package
visibility metadata requires its own admission evidence.

The [new packet](../tests/modules/public-envelope-call-returns/CONTRACT.md)
retains explicit controls and independent publications. The old S020
`public-source-call-return` [frozen refusal](../tests/modules/public-envelope-returns/NEGATIVES.json)
and its private-wrapper mutation are superseded only for admission by this
separate profile; their original bytes and receipts remain historical. New
additive tests check them without rewriting the old packet. Implementation and
tests are recorded at `5e3266e10`; all five tools build successfully in
34.974328577 seconds and 44 focused methods pass. The
[finite qualification](../../docs/research/results/public-envelope-call-returns-linux-20261117.json)
at `cd266a079` / tools `5e3266e10` records 48 Reference / 96 native observations
for the representative public-caller/imported-target profile only. All 310
statuses are expected (294 zero, eight trust refusals1, eight `S_ENTRY` refusals2).
Private/local/chain profiles have focused Source/API/Core coverage, not this
native-runtime credit. Six reused contexts repeat through two clients,
treatments, call modes and O0/O2; these are not new independent histories.
Complete actor/publication/sentinel and guarded-output comparisons pass; all
16 executable ELFs were retired (472256 logical / 512000 allocated bytes).
Full 2,867 methods pass at stable `cd266a079` in 386.214 unittest seconds
(389.211213277 supervised). Later FP integration is a separate checkpoint and
MUST NOT inherit these earlier receipts. No independent helper-entry timing,
whole-agent cost, performance gain or general native theorem follows.

<a id="s-module-006"></a>
**S-MODULE-006 - Bounded read-only byte libraries.** The normal Bytes/count
profile admits a two-module client-to-library graph through one supplied checked
Core provider. The client has exactly one import edge to an import-free library;
additional/transitive imports remain outside this slice. Both modules MUST
provide a public defined function with an incoming builtin Bytes view. The
client MAY instead derive that API through S-MODULE-004 from its actual public
defined library target; a bare unresolved placeholder is insufficient. Scalar-
only sides and private prototypes alone do not qualify. Public domain/outcome
identities remain canonical and nominal. Same-shaped local domains MUST NOT
silently unify with imported domains. Private helpers, prototypes and domains
remain inaccessible to clients; private Core bindings remain owned by their
Source defining module and map through the same provider.

Every byte function has at most one incoming read-only builtin Bytes root under
the existing S-LIBRARY-003 rules. Helper/window calls retain checked Core frames,
read-only access, synchronous nonescape and staged outcomes. Bytes cannot be
introduced in locals, results or other escaping positions. Builtin classification
MUST respect lexical declarations; a shadowing ordinary domain is not a view.
The complete graph, including unused declarations, excludes resources, host
objects, Words views, projection groups and operation units. Raw/internal fences
and ordinary scalar-only module behavior remain unchanged.

The loader supplies all recursively parsed groups. Both original preflight and
reconstructed Linked declaration partitions MUST retain required metadata,
public/alias relationships and graph-wide exclusions. Linked completeness is
checked against current declaration tables. These structural facts do not
cryptographically authenticate arbitrary hand-built declaration tables or source
text omitted from an invented metadata set. No caller boolean substitutes for
the actual loader/table authorities.

Normal API/context revisions continue to close over imported Source. Source
admission, runtime conformance, imported edit/stale-revision histories and whole-
agent cost are separate gates; a passing runtime does not imply those tool gates.
No new lowerer, Core operation, ABI or numeric default is introduced.
[Independent module gate](../tests/libraries/borrowed-bytes/modules/README.md)

<a id="s-module-007"></a>
**S-MODULE-007 - Bounded mutable byte libraries.** A normal graph containing an
actual lexical builtin edit Bytes formal MAY use the bounded two-module
profile: one client importing an import-free library. Ordinary Source-only
graphs MAY instead use S-MODULE-010. Each side MUST expose a public defined
function accepting one explicit builtin Bytes root. A scalar-only side, shadowing
ordinary Bytes domain or unresolved placeholder is insufficient. Pure-readonly
module/forwarding admission under S-MODULE-006 remains unchanged.

Client wrappers MUST have explicit Source bodies or checked S-MODULE-004 static
forwarding declarations. Bodyless Core prototypes do not become client wrappers.
The library owns its private provider
prototypes. Preserve canonical public domains/outcomes, private visibility and
exact explicit view/edit modes. The canonical private binding map MUST delegate
mutable prototypes to the existing exact retained mutbytes binder; no cached
approval flag grants a capability. Readonly calls retain S-LIBRARY-014's actual
bytes adapters/helper frames, including bare/nullary cases. Readonly provider
Result prototypes remain unsupported; Source bodies MAY translate outcomes.

Validate every original declaration, including unused members, and reconstruct
Linked partitions against the complete current tables. This MUST run without
count loops; missing, stale, overlapping or partial partitions and invalid
alias/public membership MUST reject. These structural facts do not authenticate
source omitted from hand-built declaration tables. Each function has at most one root;
existing descriptor nonescape, resource/record/host/Words/projection/operation
exclusions and extra/transitive-import fences remain. No new Core instruction,
ABI, numerical default or public descriptor value is introduced.

The [module study](../tests/libraries/mutable-byte-modules/README.md) explicitly
reuses the earlier reborrow histories and Core baseline. New client execution,
Source-only readonly variants, dependency/edit freshness and complete agent costs
remain separate gates. Neither code reuse nor shorter setup proves a cost win.

<a id="s-module-010"></a>
**S-MODULE-010 - Source-only byte module graphs.** Normal byte/count composition
MAY use a rooted acyclic graph of Source-defined byte, scalar/outcome and domain
modules within the existing loader/source/depth/call/slot budgets. This profile
requires actual bodies for every function, no static forwarding or Core targets,
and no resources, host/Words carriers, projections or operation units.
Record-bearing Source graphs require S-RECORD-005; the original record-free
profile remains unchanged.
The root MUST expose a public defined function with an explicit builtin Bytes
view/edit input. Value/domain-only dependencies need no artificial byte API.
The existing bound-Core and forwarding profiles retain their own topology/rules.

**Provider-leaf extension (S-LIBRARY-042).** A complete entry-rooted acyclic
byte graph MAY additionally contain exactly one import-free provider-owning
library whose external functions are private, explicitly typed, nongeneric
readonly-byte prototypes; every other function in the graph MUST be an
ordinary Source statement body. The library and the entry MUST each expose a
public defined function with an incoming builtin Bytes view/edit root;
records, resources, host carriers, Words carriers, projections, operations and
static forwarding stay excluded graph-wide, including unused declarations.
Module count is not a borrow capability: loader replay, private binding
locality, exact carrier matching, readonly prototype mapping and both-exit
descriptor retention remain enforced, and the legacy two-module and
Source-only diagnostics survive for graphs that do not qualify.

Original parsed groups and reconstructed Linked partitions MUST account for all
current functions, types, records, visibility and aliases. Module names are
unique; local aliases are unique and target loaded identities. The graph MUST
have one root and every module MUST be reachable from it; reject all cycles,
including a disconnected cycle beside an apparent root. A shared diamond is
valid. The loader remains entry-rooted, with its existing 32-module/depth-16
limits; no global path search, implicit fetch or package manager is introduced.

Each function retains its exact single-root capability, checked nominal values,
visibility and descriptor nonescape. Readonly calls retain their actual checked
reborrow adapters/frames. All declarations, including unused ones, are checked.
Ordinary errors and later traps preserve prior writes; no rollback or output
publication on trap is added. Missing/stale/overlapping partitions or cached
approval flags grant no authority. Structural checks do not authenticate source
omitted from hand-built declaration tables.

The [frozen graph contract](../tests/libraries/byte-module-dag/CONTRACT.md)
separates nineteen sibling/diamond value/effect histories from Source/Linked
refusals and later tool/edit or real-client gates. This extends Source admission
without a new Core instruction, operation, grammar or ABI. It establishes no
native theorem, full-language, token or performance result.

<a id="s-module-011"></a>
**S-MODULE-011 - Source-only readonly word window graphs.** Ordinary normal
Source-defined Words helper-window modules MAY compose as a rooted acyclic graph
under the existing 32-module, depth-16 and source/call/slot budgets. Every function
MUST have a Source body, with no forwarding, Core target or operation unit. The
root MUST expose a public defined builtin Words view function; domain/value-only
dependencies need no artificial view API. Each incoming Words formal is readonly;
existing single-root, descriptor nonescape, explicit numeric conversion and
checked half-open call-frame rules remain.

**Provider-leaf extension (S-LIBRARY-044).** A complete entry-rooted acyclic
Words graph MAY additionally contain exactly one import-free provider-owning
library whose external functions are private, explicitly typed, nongeneric,
effect-free prototypes with exactly one readonly builtin Words root (every
other parameter a value scalar); every other function in the graph MUST be an
ordinary Source statement body. The library and the entry MUST each expose a
public defined function with an incoming builtin Words root; records,
resources including resident declarations, Bytes carriers, host carriers,
projections, operations, static forwarding and Words outside bare incoming
parameters stay excluded graph-wide, including unused declarations. There is
no Words edit alternative. Count loops MAY compose over the leaf; the
owner-free, readonly and parameter-only exclusions and all existing count
semantics remain.

Original parsed groups and reconstructed Linked partitions MUST retain complete
current declarations, records, visibility and alias identities. One unique root
reaches every module; shared diamonds are valid, while connected/disconnected
cycles, duplicate aliases, omitted/overlapping partitions and unknown targets
reject. A cached approval flag grants no authority. All declarations are checked,
including unused ones. Public API closure retains canonical defining-module
identities and private visibility. Structural validation does not authenticate
source omitted from hand-built declaration tables.

Provider-bound and forwarding window profiles retain their separate topology.
Count/Words composition requires S-ITER-003. This rule adds no mutable/stored/escaping word views,
Bytes/host/record/resource mixture or implicit package search. Relative window
coordinates, argument order, parent restoration, trap cleanup and unchanged
backing memory use the existing checked Core frames. The
[frozen diamond contract](../tests/libraries/word-spans/module-dag/CONTRACT.md)
separates fourteen literal histories from Source/Linked refusals. No new Core
operation, grammar, ABI, native theorem or performance/whole-agent result follows.

<a id="s-module-008"></a>
**S-MODULE-008 - Whole-root readonly word aliases.** Existing static syntax MAY
select one direct public defined Source target with exactly one incoming builtin
Words/view root, for example `pub at_one = lib.read_helper(index:1);`. The root
MUST remain unbound. Inherit each remaining formal's name, order and canonical
contract, including the target's readonly root mode. Check numeric/Bool literal
bindings against existing scalar contracts; these kinds are not interchangeable.
Nominal domains named Words retain scalar behavior. An unrelated scalar alias
with an unused Words helper retains its existing scalar API and admission.
Prototype, forwarding-chain
and operation targets supply no authority. Provider-free targets remain eligible.

Require exactly two normal modules with one client alias edge and an import-free
library. Check complete original module/public/function/import facts before
linking and reconstruct current Linked partitions even without count or window
syntax. Missing or self-target alias maps cannot bypass validation by making a
selector unresolved. Public membership comes from the lexical group, independently
of post-link fn.public. Retained forwarding metadata MUST still select the current
public defined target and its exact unbound root. A synthesized body alone is not
approval: recheck inferred contracts/order, target and every generated argument
against that declaration. These facts do not authenticate arbitrary invented ASTs
or source omitted from them; normal graph construction remains trusted.

The original S-MODULE-008 qualification requires a window-free complete graph.
S-MODULE-009 separately extends admission to window libraries. Extra edges,
count loops, mixed Bytes/host/resources and stored/escaping views receive no new
admission. Existing scalar/Bytes forwarding and explicit whole-root wrappers stay
unchanged. The derived body uses ordinary checked calls and existing word/span
transport, including a root after scalar inputs; no Core operation or ABI changes.
The [alias comparison](../tests/libraries/word-spans/forwarding/README.md) keeps
alias/explicit and requested-emission comparisons of reused projected tapes
distinct from numerical holdouts or a new Core baseline. No Fault/native theorem,
performance, deployment-size or whole-agent efficiency result follows.

<a id="s-module-009"></a>
**S-MODULE-009 - Static aliases for readonly word window libraries.** Existing
S-MODULE-008 aliases MAY select the direct public ordinarily defined Source
Words/view targets of S-LIBRARY-017, including targets with provider/helper
windows and unused window bodies. Before aliases have synthesized signatures,
derive client eligibility from each actual current target. Require the same
complete two-module original/current Linked authority, exact canonical contracts,
formal order, readonly root and scalar literal bindings. The root MUST remain
unbound. Revalidate each retained declaration against its current target,
inferred signature and generated call/arguments. A cached signature or body
alone grants no authority. Public targets remain ordinarily defined; alias chains
and operation/prototype targets remain excluded.

Existing window lowering preserves geometry before later arguments, child
creation after them, relative coordinates, parent restoration, encoded outcomes
and ordinary trap cleanup. Reachable helper windows continue to select actual
shared frames even for inline requests. No stored/escaping view, count loop,
extra edge, root binding, mixed Bytes/host/resource graph, grammar, Core operation
or ABI is added. Scalar/Bytes and whole-root paths retain their contracts. The
[window alias gate](../tests/libraries/word-spans/window-forwarding/README.md)
freezes exact prior F13/R10 Sources as separately adopted positives and keeps
original refusal packets unchanged. Its alias/explicit comparisons explicitly
reuse earlier numerical histories and Core answers; they add no numerical
holdout, Core baseline run, Fault/native theorem or whole-agent result.

<a id="s-module-005"></a>
**S-MODULE-005 - Opaque resource interfaces.** A module MAY publish
`pub resource Name using finalizer;` when its defining module supplies an
explicit checked S-LIBRARY-002 terminal binding. That binding MUST consume the
sole owner on both ordinary exits. A resource name or same-layout Core type
alone MUST NOT grant construction, editing or disposal authority.

Public operations MAY acquire that resource through a declared Core instance,
retain it through an `edit` operation, or consume it through a `take` operation.
Their parameter and result contracts MUST be explicit and public. Only the
resource's defining module MAY bind a Core operation against it; an importer
MUST NOT regain a private operation by repeating an explicit or implicit Core
prototype, whether that prototype is public, private, used or unused. Importers
MAY write ordinary Surface helpers retaining one explicit `edit` input and call
the module's public operations. The selected finalizer may itself remain private:
generated trap cleanup uses the defining module's validated binding, while a
source call from an importer still requires public visibility.

The type identity remains its declaring module and resource name. Separate
modules with equal physical representations MUST NOT interchange owners; two
aliases of the same module MUST identify the same type. Existing constraints
remain: one owner per operation, at most four nested ordinary acquired owners, explicit
ordinary finalization, no ownership inferred into private parameters, no
owner-returning Surface bodies and no acquiring helper with a live caller owner.
A public retained-owner helper obeys S-OWNER-004's ordinary and trap custody rules.
Owner transitions, anchors, borrowed values, pending-operation finalizers and
multiple providers remain outside this module profile.

S-ITER-002 additionally admits count loops in ordinary retained-`edit` helpers
over canonical resource families, including helpers in importing modules.
This narrower composition requires one checked provider, at most one live Source
owner across the whole graph and exactly one explicit owner input per
count-bearing function. Distinct families may be acquired and consumed in sequence;
the ordinary module-only four-owner allowance does not extend to count graphs. Importers MAY define those helpers and call the family's public
operations; naming its type does not grant access to private bindings or cleanup.
Complete linked declaration partitions and ordinary custody,
visibility and unused-body checks remain mandatory.

Public module-only `take` bodies MAY factor complete consuming policies using
S-OWNER-004's transfer/settlement rules. Their resource and all signature types
MUST be public through ordinary closed-contract checking. An importer may call
the helper, but gains no private provider binding or finalizer access. Helper
source visibility MUST NOT grant a native owning entry. The earlier private-only
body refusal is superseded for this module profile; pending/view-duty, owning
result and count-bearing take-body exclusions remain unchanged.

The canonical source API lists public resources by qualified name and marks
resource-bearing operations `surface_only: true`, retaining parameter access
modes. Private finalizer names and physical Core targets stay outside that API.
Its fingerprint describes the public shape, not provider behavior or contents.
Selecting a resource-bearing operation as a standalone or callable native entry
MUST reject. Existing closed scalar/outcome APIs and their word ABI are unchanged.

The [qualification contract](../tests/collections/opaque/PROTOCOL.md) retains the
original vector oracle, the provider-scope forgery, private-finalizer trap paths,
and the independently authored [larger-of-two client](../tests/collections/opaque/peer/README.md).
The [local receiver record](../../docs/spec/results/surface-opaque-resource-modules.json)
at `7d5a76c4` contains vector/guarded-client and independent-client Reference,
native and sanitizer observations. The separate `2361978b` opacity receiver
executes the old private prototype and checks the corrected source refusal.
Failures in two initial harness attempts remain recorded separately. These
finite checks establish no token-efficiency, runtime or deployment improvement.

Public signatures describe value meanings, access, escaping dependencies, result ownership, mobility, effects and representation facts on which callers rely. Routine private slots and cleanup labels are excluded. Changes to a public fact invalidate its semantic dependents even if its machine layout stays unchanged.

Core lets a declaring module mark a private record field `read` for scoped immutable projection by callers. The grant is per field and per projection; it does not expose nested private fields, packing, mutation or returned references. This Core declaration does not add Surface field syntax or implement a resource/reference connector. Core also admits an `order` field marker and a borrowed `T:ord` bound. These select comparison fields while preserving unselected payloads. Surface S0 has no corresponding declaration or connector.

Core's [checked declaration query](../../core/spec/SPEC.md#vc-012) exposes resolved formal types and declaration order, entry and both ordinary-exit occupancies, returned-loan origins and the selected public or lexical visibility view. Its loader uses entry-first, depth-first first-visit module order. A Surface adapter must preserve these facts; querying Core adds no Surface imports, resource lowering or generated cleanup. An exit mask does not settle trapping/cancellation policy, and `resource: false` does not establish disposability. A frontend must select the library's finalizer explicitly and submit the complete lowered client to Core. Query access grants no authority to execute a foreign leaf or establish protocol completion.

The projection also preserves a nominal's nullable declared `anchor`, its required slot type `anchorView` when singly anchored, and each scoped formal's `loanFrom` source name, including resolved aliases and generic type arguments. A returned loan with several declared origins instead reports their source names in `loanFromAny`, with `loanFrom` null; a single origin retains its `loanFrom` string. These describe all possible dependencies, not a runtime origin selection. A matching root type alone does not authorize replacing one live view with another. A paired formal instead reports ordered source names in `pairedFrom`, with `loanFrom` null and `loanFromAny` omitted. The nominal's ordered `pairedRoots` types remain distinct from `pairedFields`, which are visible only where packing/unpacking is allowed. A null `anchor` alone does not rule out a scoped dependency. The query-only wrapper exposes these associations without implementing a Surface borrowed-result or scoped-record connector; the complete generated client must still satisfy Core's dependency and exact-view checks.

Core can certify word literals and repeated live scalar actuals through checked Vive helpers, including recursion, when every reached receiving formal preserves exact value and occupancy on both ordinary exits and stays outside byte-window descriptor positions. Writing a selected scalar rejects this body certification. A checked forwarding path may reach a trusted foreign leaf only through by-value word occurrences retained on both ordinary exits; floating or consumed foreign inputs remain ineligible, and the original lexical grant remains required. Public declaration types and exit masks do not establish it by themselves; the complete lowered client remains subject to Core admission. This adds no Surface syntax or automatic scalar-sharing policy.

Shared reads and borrowed comparisons use their known writes in that body review. For other supported primitives without a write summary, it requires the selected slot to be absent from the explicit operands and destinations. An unchanged public signature cannot replace the review or authorize an otherwise ineligible forwarding path. The foreign leaf supplies its declared word-retention boundary, not a checked provider body or new authority.

The same body review may certify an unchanged scalar across `pack` or `unpack` only when it lies outside the record and every field slot. Actual selected-input writes remain ineligible. Surface's scalar snapshots, parameter modes, lowering policy and public ABI remain unchanged.

A direct trusted C leaf has the separate word-only retention admission in [Core VC-007](../../core/spec/SPEC.md#vc-007): every selected live input must survive both ordinary exits. It supplies no checked Vive body or provider authority.

The query-only Surface tool `./surface/vive core-api FILE [--within] [--lake PATH]` now invokes this checked projection. It preserves Core's JSON fields, nested types and list order; the default is the public view. Tool failure, malformed output or an invalid linked program yields no usable summary. Query inspection may display types that Surface cannot yet lower. The [independent query replay](../../docs/spec/results/surface-query.json) covers visibility, both ordinary exits, loans and later record-wrapper/source-edit controls. It is separate from generated source/resource admission and grants no host execution authority.

Dependency and mobility facts omitted from source must be derived into a finite, closed interface summary from the typed body and admitted library contracts before callers are checked separately. Underconstrained facts are rejected. A bodyless host/interface binding supplies them through its checked adapter contract. A scope-dependent observation can therefore retain its scope identity without pretending to borrow that scope's memory. Absence of a source annotation never grants unrestricted escape or sharing.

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
checked acyclic call graph; an explicit private annotation is an upper bound.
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
exactly the alternatives `Ok` and `Err`. Each named alternative contains zero
to three admitted numeric-domain or Bool fields. Public prototypes, inferred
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
Reference diagnostic message. Existing checking, call-depth, lexical and emission
budgets remain explicit refusals. S-OWNER-001 and owner-transition profiles keep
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
**S-LIBRARY-003 - Synchronous read-only byte inputs.** Normal Source MAY declare
one explicit `view input:Bytes` parameter per function without selecting a Core
provider. `Bytes` is builtin only when no domain, sum or resource declaration
resolves that spelling. Declared identities, qualified member lookup and module
visibility take precedence. A selected value-only API retains `scalar-0`; an API
exposing a builtin view uses `scalar-0-readonly-bytes` and records `view` access.
No default integer representation, new source numeric domain or host authority
is inferred from that profile. S-LIBRARY-019 separately admits explicit guarded
scalar reads/counts without making the root a Source value.

```vive
module byte_bridge;
pub domain N=0..9;
pub sum Reply { Err(N), Ok(N) }
probe(last:N,view input:Bytes,first:N)->Reply;
pub run(view input:Bytes,first:N,last:N)->Reply {
  return probe(last,input[first..last],first);
}
```

The prototype requires an explicit checked provider with a public `probe`.
There MUST be exactly one unborrowed Core `bytes` formal, live on entry and
retained on both ordinary exits; every other formal MUST meet S-LIBRARY-001's
ordinary-word, arity and accounting rules. Generic, mutable, loan-dependent,
returned-view or private targets reject. The prototype MUST be private with an
explicit named `Ok`/`Err` result containing zero to three scalar fields per exit. A Source-defined
wrapper MAY expose that closed result publicly through a bounded module graph.
Source parameter order determines evaluation; names determine Core placement.

An incoming root MUST NOT be rebound, copied into a local, returned, stored in an
outcome, converted, retained or mixed with Source resources in this profile.
Source helpers receive a whole named root or a call-local half-open
`input[first..last]` through explicit view signatures. A window MAY be passed
to a checked Core prototype or an acyclic Source helper. It MUST refer to the
callee's immediate incoming view, with the parent descriptor restored after
each nested call on both ordinary outcomes. The development compiler uses
checked Core procedures for reachable helper-window callers in both requested
emission routes, including `--calls inline`; that option does not promise body
substitution. Unrelated entries retain their existing lowering. This adds no
stored, returned, mutable or additional-root capability.
A standalone owner-free module MAY combine these incoming byte signatures with
S-ITER-001 count loops. The count still snapshots its guarded endpoint and uses
an immutable index and dedicated latch. Neither the count nor index proves a
window exists: all endpoint arithmetic, parent-extent, provider and selected
payload checks MUST remain. Normal byte access/root checks also cover unused
helpers. The [independent composition packet](../tests/count-iteration/bytes/CONTRACT.md)
and [explicit adoption](../tests/count-iteration/bytes/adoption.json) retain the
original unused-Bytes-helper refusal separately. Imported Bytes, Words,
resource/host/projection mixtures and escaping views remain outside this slice.
This source admission has no new Core operation, call-window rule or ABI.
In normal Source, a syntactic integer literal at either endpoint denotes an
exact byte position in `0..18446744073709551615`; parentheses preserve this
classification. A larger literal MUST reject with `S_CONSTANT` before emission.
The existing parsing budget still applies. This contextual operand creates no
Source numeric type or default, and does not constrain the other endpoint’s
domain. Each nonliteral endpoint requires its own determined numeric domain.
Its inference, intermediate arithmetic/conversion guards and ordinary scalar-0
literal budget remain unchanged. An unresolved expression does not acquire a
domain from a literal endpoint. Raw/internal byte controls retain their earlier
rules. The former normal `untyped-window-bounds` refusal is explicitly
[superseded](../tests/libraries/borrowed-bytes/syntax/position-adoption.json);
historical receipts remain unchanged.
The former normal `window-to-source-helper` and `helper-window` refusals are
separately [superseded](../tests/libraries/borrowed-bytes/helpers/adoption.json).
Their raw/internal refusals and original corpora remain unchanged. The
helper-window extension is implemented in the development checker. Its
[bounded qualification](../tests/libraries/borrowed-bytes/helpers/README.md)
records separate Source, Core, Reference/native and editor checks; it does not
establish general resource or native correctness.
Evaluate and snapshot bounds in order, check `first <= last <= input extent`,
then derive the Core count before evaluating later arguments. Logical range
failure remains a runtime refusal, including descending representable literals;
it does not move preceding effects. Constant-invalid domain expressions still
reject during checking. Empty windows, including at the end, are allowed.
An unused root imposes no window constraint on unrelated numeric parameters.

The bridge passes a call-scoped view without copying its bytes. Selected payload
domains, inactive zero padding, independent scalar snapshots and ignored-result
checks remain mandatory. A payload may describe a size beyond available input;
the language adds no packet-completion condition. Before-entry window refusal
MUST NOT invent a provider error payload. The private success-only adapter above
preserves that distinction. Ordinary provider `Err`, Source traps and Core Fault
keep their existing paths; native false publishes no result words.

The callable C entry preserves Source parameter order, replacing its view with
a pointer and byte count. Result words follow the parameters. They MUST be valid, aligned, writable and
disjoint from one another and from every nonempty input range. Empty views may
use a null pointer or overlap a result; nonempty null or overflowing ranges
refuse before entry. Core's existing target admission and exact declaring-module
foreign grants still apply. Provider effects and trusted foreign lifetime/
no-unwind promises remain Core/host obligations, not properties of an API hash.
The host MUST keep the input storage live for the complete synchronous call;
address-range checks do not establish allocation liveness.

Normal check/API/context, inline/shared emission and body editors share this
Source selection. Complete dependency revisions and atomic edit obligations are
unchanged. Standalone byte entries and the current pure export-group tool
reject. Raw `Checked`/`Parser` controls and the historical internal byte mode
retain their explicit defaults. The [normal tool and host gates](../tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md)
pass at their recorded normal-profile revisions; the earlier private evidence
remains finite and separate. No
Core implementation, ABI, grant or theorem change is required.


<a id="s-library-004"></a>
**S-LIBRARY-004 - Synchronous read-only word carriers.** The normal development
profile MAY declare an explicit `view input:Words` parameter without selecting
a Core provider. An unshadowed `Words` denotes an incoming whole-root Core span
of unsigned 64-bit carrier words, counted in elements. It is not a general
collection, semantic-domain span, numeric default or alias for `Bytes`.
Declared domains, sums, resources and qualified imported types resolve before
builtin recognition; `Words` MUST NOT become a reserved identifier.

```vive
module word_bridge;
pub domain Index=0..4294967295;
pub domain Value=0..255;
pub sum Reply { Err, Ok(Value) }
read_at(view words:Words,index:Index)->Reply;
pub run(view words:Words,index:Index)->Reply{return read_at(words,index);}
```

Each function MUST have at most one incoming root, an explicit `Words` type and
`view` access. An acyclic helper MAY forward the same whole root. Storing,
returning, rebinding, mutating or converting the view to a scalar is forbidden.
Explicit scalar element/count projections use S-LIBRARY-018; they do not convert
the view itself or promise a domain for every element.
Provider windows require S-LIBRARY-015 and Source helper windows S-LIBRARY-016.
Resource mixtures, inferred view parameters and generic Source admission remain excluded. The first profile rejects
both builtin Bytes and Words anywhere in the checked Source module graph,
including imported/unreachable functions and prototypes. Nominal names and
unselected neighboring Core declarations MUST NOT count as builtin mixtures.

A selected API containing a word carrier uses `scalar-0-readonly-words` and
records `view` access. An unrelated scalar selection retains `scalar-0` even
when the complete check includes an unused Words declaration. Existing scalar
and Bytes API contracts, fingerprints and raw/internal byte gates are unchanged.
Standalone execution/build targets reject these span entries. Normal readonly
export groups MAY admit them under S-EXPORT-002; that does not execute Core admission.

Private named-outcome prototypes MUST bind one exact nongeneric Core `span`
input, retained on entry and both ordinary exits, with no returned loan origin.
All other inputs are ordinary words; selected vacant outputs match the declared
zero-to-three scalar fields of each `Ok`/`Err` alternative. Binding MUST preserve
the physical span kind, formal names and exit occupancies. Byte or scalar
metadata cannot supply span authority.

Input elements have no narrower application-domain promise. Source numeric-
domain bounds follow S-NUMERIC-001 separately. Scalar entry guards run before body
effects; every selected returned payload runs its declared guard after provider
effects, including ignored success/error fields. For raw `[7,256]`, selecting
seven under a `0..255` result contract may succeed while selecting 256 traps.
Inspecting the second word and returning seven is valid. No whole-input scan or
host domain certification is implied. Internal error fields must be captured
inside the checked caller before host publication; direct Core host refusal
publishes no words and is not a Source ordinary error encoding.

The existing callable C boundary passes `const uint64_t *` and a `size_t`
element count, followed by staged word outputs. Core's count/range, nonempty
input-alignment and overlap checks apply. The host supplies initialized, live
readable words and aligned writable outputs; numerical guards do not prove
liveness, writability or output alignment. The Source adapter additionally
requires host/provider aliases not to mutate the input during the synchronous
call. Const/occupancy metadata alone does not establish that temporal duty.
Empty input may use a null pointer. Native false publishes no result fields;
Reference Fault diagnostics have no equivalent in that Boolean ABI.

The [bounded qualification](../tests/libraries/word-spans/README.md) separately
records Source admission, emitted-Core checking, Reference/native outcomes and
effects, physical host checks, normal editors/freshness and admitted wrong
translations. Its frozen independent contracts and failed receiver attempts
retain their own revisions. This finite evidence does not freeze production
syntax or prove general native correctness, no-copy or efficiency. Core's
existing span interfaces, ABI and proof boundaries are unchanged.

<a id="s-library-015"></a>
**S-LIBRARY-015 - Provider readonly word windows.** In one normal standalone
Source graph, or the bounded module composition in S-LIBRARY-017,
`input[first..last]` MAY fill an exact retained Core span provider's
Words formal. Require the explicit incoming readonly builtin Words root, one per
function. Existing whole-root helper admission and nominal Words identities stay.
Source helper window actuals require S-LIBRARY-016. Stored/returned/rebound/mutable
views, extra roots, imports outside S-LIBRARY-017 and Bytes/resource/host mixtures
remain excluded.

Snapshot first, then last, with existing numeric-domain guards and contextual
unsigned literals through 2^64-1. Check first <= last <= span.len(parent), in
elements, before later arguments. Subtract only after geometry succeeds. Invalid
geometry traps before provider entry or later effects; endpoint errors retain
exact propagation, including zero. Evaluate remaining arguments before creating
a child, so their early return or trap leaves no live child.

A private retained outcome adapter MUST use local span.open, an ordinary child
span call and drop on every ordinary post-open exit before payload guards or
publication. Core bracket call operands remain byte-only. Require exact provider
retention on both exits; bytes/scalar/changed-origin metadata cannot grant span
authority. Open failure takes the adapter's trap edge without a child or invented
provider error. Preserve the parent extent and existing host liveness/alignment/
readonly-alias duties. Raw elements stay unsigned64; no element scan is implied.

The provider-only study retained the historical window-on-Words helper refusal;
S-LIBRARY-016 deliberately adopts that exact source separately. The provider
derivative remains an informed new case. The [window study](../tests/libraries/word-spans/windows/README.md)
separates Core-only open refusal, Source histories, reused controls, native NULL-
empty and normal tools. Ordinary cleanup is distinct from Fault unwinding. No
Core source/ABI/default change, general lifetime/Fault-finalization/native theorem
or performance/whole-agent claim follows.

<a id="s-library-016"></a>
**S-LIBRARY-016 - Checked readonly word helper windows.** In the same single-root
readonly Words graph, with module boundaries governed by S-LIBRARY-017,
a window actual MAY fill an explicit view-Words
formal of an ordinary acyclic Source helper. Preserve S-LIBRARY-015 endpoint
snapshots, geometry checks and argument order. Each nested window is relative
to its immediate parent. Source-only helpers need no Core provider when their
bodies require none. Existing nonescape, nominal and mixed-profile exclusions
remain; the window is not a storable Source value.

A reachable helper window MUST lower through actual checked shared procedures,
including when inline emission was requested. After all arguments finish, a
private frame opens the child, calls the helper with its existing flattened
copyable inputs and output carriers, then drops the child on both ordinary
helper exits before propagating the same edge. Private helper outputs remain
live on success and trap. The frame MUST NOT decode or relabel outcomes: an
encoded Result.Err is ordinary helper success, while a helper domain failure
takes its trap edge. An unsuccessful open has no child and traps. Parent reuse
after a completed call retains the original extent and authority.

Helper frames share provider adapters' name reservations, aggregate adapter,
slot and line limits, and source mappings. Unaffected entries retain their
existing emission route. The [helper qualification](../tests/libraries/word-spans/helpers/README.md)
keeps exact historical adoption, provider-free and reused whole-root controls
separate from new histories. Core uses existing span.open/call/drop operations;
no grammar, Core ABI or reviewed interface changes. Ordinary trap cleanup does
not establish Fault finalization, general lifetimes or native refinement.

<a id="s-library-017"></a>
**S-LIBRARY-017 - Bounded readonly word libraries.** The bounded two-module
profile admits Words windows through one client importing an import-free
library through one alias. Source-only graphs MAY instead use S-MODULE-011.
Both modules in this two-module profile MUST expose actual public defined
functions with one explicit builtin Words/view input. Public Words prototypes,
private-only APIs MUST NOT satisfy this requirement. Shorthand forwarding
requires the separate actual-target validation of S-MODULE-009.
Existing imported whole-root calls remain governed by their earlier rules;
an unused import alone does not grant window composition.

Check original parsed groups before linking or projection expansion, then
reconstruct current Linked partitions even without count loops. Require complete
module, declared/public/function, import/alias and projection facts. Module names
must be distinct; function keys match their names; public names belong to current
declarations/functions; aliases name the other module and agree exactly with
imports. Within this two-module profile, projections, extra edges, forwarding
declarations outside S-MODULE-009,
operation units and builtin Bytes/host/resource mixtures remain excluded. Count loops receive no new
permission. Existing one-root, view-only and nonescape checks still apply.

Public imported types preserve canonical module identities; a same-shaped local
domain is not interchangeable. Nominal types spelled Words remain nominal.
Private helper/provider/type members stay inaccessible to clients. Public wrappers
MAY call private helpers and exact span providers through existing bindings.
Provider/helper window lowering, relative geometry, ordinary outcomes, trap
cleanup and physical host transport remain unchanged. The [module gate](../tests/libraries/word-spans/modules/README.md)
labels reused numerical histories/Core baselines separately from new module
integration observations. No Core operation, ABI, grammar, general lifetime or
Fault/native-refinement theorem follows from this bounded composition.

<a id="s-library-018"></a>
**S-LIBRARY-018 - Direct checked word projections.** In the normal development
profile, an exact incoming builtin Words/view binding MAY supply
`Value(input[index])` or `Count(input.len)`, where Value and Count are declared
numeric domains. The explicit conversion MUST guard the actual loaded word or
element count against that domain. Raw projections are not standalone Source
values. This introduces no default numeric domain, element scan, semantic-domain
span, mutable access or permission to store/return a view. Shadowing nominal
types named Words and other carriers MUST NOT select this rule.

An index MUST be a direct nonnegative word literal or an independently typed
numeric expression. Literals exceeding unsigned word transport MUST reject;
literal positions introduce no public numeric default. Evaluate a dynamic index
once, checking its own domain before the load. A failed bound check or selected
domain guard is an ordinary modeled Source trap with unpublished outputs, not an
ordinary Err payload. Unselected elements receive no narrower-domain promise.
Maximal words MAY be read into an explicitly full-word domain.

Lower to existing `span.load`/`span.len` and scalar guards, preserving ordinary
operand order and preceding effects. Existing helper-window rules MAY supply
a helper's incoming root; reads use coordinates relative to that root. Child
cleanup and parent reuse remain governed by S-LIBRARY-016. Direct window values,
chained indexing, arbitrary fields, extra roots/imports and escape receive no
new permission. The [frozen contract](../tests/libraries/word-spans/values/CONTRACT.md)
and [literal histories](../tests/libraries/word-spans/values/CASES.json) distinguish
finite executable evidence from performance, whole-agent and native-proof gates.
Core source, ABI, grammar and reviewed interface remain compatible unchanged.

The [provider-free search policy](../tests/algorithms/word-search/README.md)
is a separate composition example using this rule, ordinary helpers/while loops
and named outcomes. Its sorted-input precondition is a workload promise, not an
additional type guarantee or admission rule.

<a id="s-library-019"></a>
**S-LIBRARY-019 - Direct checked byte projections.** In the normal Source profile,
an exact incoming builtin `view input:Bytes` or `edit input:Bytes` binding MAY
supply `Byte(input[index])` or `Count(input.len)`, with explicit declared numeric
domains. Check the selected loaded byte or byte count against that domain; do
not scan other bytes or infer an element-domain promise. Bare projections remain
non-values. Require a direct nonnegative unsigned-word position literal or an
independently typed numeric index expression, evaluated once and guarded before
the load. Out-of-bounds and selected-domain failures take the modeled Source
trap edge without output publication. Literals introduce no numeric default.

Select normal-profile authority and exact builtin byte identity together. The
older raw/internal byte experiments and general host/read-only carriers MUST NOT
authorize these projections. Declared nominal Bytes/Words, scalar/record `len`
fields and existing Words projections retain their separate identities/contracts.
No arbitrary member, chained index, returned/stored/escaping descriptor, implicit
readonly loan, extra root/module graph or capability is introduced.

A direct read of an edit root produces a scalar snapshot. A later read observes
current bytes, while previous snapshots keep their values. A readonly root MUST
NOT fill an edit formal. Existing helper/window/reborrow rules retain their own
exact authority and both-exit cleanup. Lower to existing `bytes.load`/`bytes.len`
on the original bytes/mutbytes carrier and scalar result guards; no descriptor
conversion or new Core operation/ABI is needed. Provider ordinary errors remain
separate from Source traps: a refused store does not write; write-then-Err keeps
its write, including Err(0); a later trap does not roll back earlier writes.
Preserve named Change Refused0/Changed1 and builtin Result Ok0/Err1 independently.

The [frozen byte gate](../tests/libraries/byte-values/CONTRACT.md) separates its
32 manual byte/effect histories, 19 manual APIs and 12 refusal policies from
normal-tool follow-ups and old Words Core/API compatibility. The latter compares
exact old emissions, not a fresh Core numerical baseline. Core source, grammar,
ABI and reviewed lock remain unchanged. No rollback, universal copy-elision,
general lifetime/native/Fault theorem, performance or whole-agent claim follows.

<a id="s-library-044"></a>
**S-LIBRARY-044 - Provider-backed search queries.** The ordinary search
facade MAY bind private named-sum prototypes `lower_bound(view
data:Words,key:Value)->BoundReply`, `upper_bound(view data:Words,key:Value)->BoundReply`
and `binary_search(view data:Words,key:Value)->Search` to the checked
`lower_bound`, `upper_bound` and `binary_search` Core span procedures (the
std.utf8 prototype pattern), with public Source members composing over them.
lower and upper return the span-relative bound with a documented unreachable
Err arm returning the zero index; find returns the flat Search outcome whose
reachable Err carries the insertion index (the Core binary_search publishes
the position on both edges); bounds composes over the provider-backed
lower and upper and retains its Missing/Found contract. lower and upper are
single-exit total queries over readonly spans; the selected sorted unsigned
span precondition and span-relative indices remain unchanged.
Checking any module that imports std.search MUST supply the search provider,
admitted through the S-MODULE-011 provider-leaf extension.

The existing bounds, window and count contracts remain unchanged. No public
loan, new provider adapter shape or Core ABI change is introduced; no
sortedness proof, native refinement theorem or performance claim follows.
See the [qualification](../tests/stdlib/search-provider/QUALIFIED.md) for
the reused-history replay and the provider-adoption evidence.

<a id="s-library-043"></a>
**S-LIBRARY-043 - Checked hashmap entry procedures.** The ordinary hashmap
facade MAY bind `remove_entry(edit map:Map,query:Key)->Removal` and
`take_entry(edit map:Map,key:Key)->Removal` to the checked
`map_remove_entry[word,word]` and `map_take_entry[word,word]` frames, where
`Removal` is the flat named outcome `Ok(Key,Value)` first and `Err(Empty)`
second. Mapping MUST retain the exact Map on both ordinary exits and the
scalar snapshots; the Ok edge publishes the stored key and value as two fresh
words in formal order; refusal reconstructs the declared `Empty(0)`
singleton. remove_entry adapts one copied scalar value argument onto one
loan-free `ref<word>` entry formal that is retained on both exits: the
binding requires an explicit provider declaration, exactly one edit owner
plus one copied value scalar, at most one adapted reference, and neither edge
MAY project the reference; the emitter copies the value into a call-scoped
home, opens the reference around the invocation, and closes reference and
home on both edges before any Source arm or guard runs. take_entry binds
through the plain word-input path without the adapter. Neither procedure
allocates, and the map is retained on refusal.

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
provider, admitted through the S-MODULE-010 provider-leaf extension.

The fill and reverse contracts remain unchanged. No public loan, new
provider adapter shape or Core ABI change is introduced. See the
[qualification](../tests/stdlib/bytes-comparison/QUALIFIED.md) for the
finite identical, differing-prefix, length-order, empty-pair and boundary
evidence.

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
finite lifecycle, wrapped-chain, filled-capacity, boundary, refusal,
growth-rehash evidence.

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
hit, miss, collision-chain, reinsertion, and allocation-refusal evidence.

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
no Source fields, owning host entry or additional resource authority. The module
adds no clear, iterator, indexed/escaping reference or generic/owning-element API.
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
global one-owner budget constraining two-owner clients. S-ITER-005 now scopes
only that restrictive budget to actual counted bodies; global lexical count
restrictions remain, and full per-function profile selection is future work.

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
profile admits `view input:host Record` through exactly one checked Core
provider. `host` is contextual in a type expression; an ordinary Source domain
named `Record` and `host Record` remain distinct. Public functions and private
helpers with authored parameter lists MUST declare every host parameter and its
`view` access explicitly. S-CATALOG-001 separately permits private bodyless
signatures derived from selected checked provider declarations.
Call-site host-input inference, host construction, ordinary local storage, rebinding,
returns and host payloads in outcomes are unsupported. S-LIBRARY-006 through S-LIBRARY-008 separately
admit bounded scalar and Bool field reads;S-LIBRARY-010 adds explicit internal
function captures; other projections/conversions remain
unsupported.

Each function admits at most two whole incoming host roots. A call MUST name
the incoming bindings directly and MUST NOT repeat one binding for two host
formals. Windows and derived views are unsupported. The complete loaded Source
graph, including unreachable imports and prototypes, MUST exclude builtin
`Bytes`, builtin `Words` and resource declarations when host roots occur.
Ordinary declared domains with those names remain ordinary domains. This is a
bounded-profile restriction, not the general S0 composition rule.

Every root and transitive host-record schema MUST carry exact checked JSON
Boolean `hostView: true`, be nongeneric, and expose its complete available public
fields. Missing, false or malformed old-tool markers MUST NOT grant authority.
Ordinary or opaque nominals do not become host records through structural
matching. Supported fields are Core word, Bool, text, host records and read-only
slices of text or host records. Field and provider declaration order are kept.
Neither `constructible` nor the host marker alone grants Source packing or
field access; S-LIBRARY-006 requires an actual incoming binding and checked schema. Metadata validation does not authenticate an arbitrary forged reply.

A private exact-name provider prototype may return a named scalar `Ok`/`Err`
outcome with zero to three payloads on each exit. Host input names and exact
Core host-record kinds MUST match its checked formals. Each host formal MUST
have `valueInput: true`, remain present on entry and both ordinary exits, and
have no loan or paired-origin annotation. Generics, explicit Core instances and
nominal variant-provider results are outside this first host binding. Other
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
mutation and resource/byte/word-span mixtures remain unsupported. S-LIBRARY-007 admits nested paths; S-LIBRARY-008 separately adds bounded indexed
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

Paths consume the existing semantic expression-depth budget: surrounding depth
plus field steps MUST NOT exceed 64, with a fused domain conversion charged for
its child. Count the finite spine before allocating its descriptor or temporary
slots. Existing token/slot/line budgets still apply. Complete recursive borrowed
schemas may authorize finite paths; do not impose by-value record acyclicity or
recursively expand a layout. Missing transitive authority still rejects. The
recursive-schema controls are Source-only and establish no cyclic native input.

S-LIBRARY-008 separately admits bounded slice lengths and indexed scalar leaves.
Text values, aliases, escaping children, mutation and resource mixtures remain
excluded. No Core operation, ABI, general lifetime/native theorem,
physical-load or performance/token-efficiency guarantee is added. The
[independent path corpus](../tests/host-fields/paths/README.md) separates explicitly
reused one-hop histories, additive asymmetric/deep cases and native-only callback
traces; both lowering strategies pass actual Core/Reference/native checks.

**S-LIBRARY-008 - Checked host slice scalar paths.** An incoming-root path may
observe the length of a checked host slice or index at most one slice of exact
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
separately admits leading field-only internal capture bindings. More than one host-record index in a single path, mutation, aliases,
storage/escape and resource/Bytes/Words-root mixtures remain unsupported.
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

The existing total semantic depth 64 includes fused path/index-expression work;
slot, token and line budgets remain unchanged. Core typed field/get/len/clear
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
Each operand may contain at most one host-record slice index and one optional
terminal text-element index. Ordinary scalar paths retain S-LIBRARY-008's
text-extraction and second-host-index exclusions.

```vive
pub domain N = 0..63;
pub same(view order:host Order,view index:host Index,i:N,j:N)->Bool {
  return order.conditions[i].fields[0] == index.fields[j].name;
}
```

Every root, field and element MUST retain exact checked public schema authority.
Both operands MUST be text paths; mixing text with a word or Bool is a type error.
This admits no public Text type, Source string literal, stored/returned text,
alias, helper actual, ordered comparison, mutation, escaping view or resource
mixture. Existing literal-position, numeric-index and depth/slot/line rules apply.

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
outside this rule. S-LIBRARY-011 separately extends this field-only profile with one checked record
index and partial-initialization settlement. No annotation, bare-name copy,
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
Existing UTF-8, domain, path index and semantic/slot/token/line budgets still apply.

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
function-leading capture prefix may additionally select one host-record element
in an initializer, with checked field steps before or after that selection:

```vive
view row := store.rows[position(n)];
view names := order.conditions[position(n)].fields;
```

The borrowed receiver MUST start at an actual explicit incoming HostType. Final
kind MUST be an exact host record or host slice, including slice.str. A second
record index, text element/capture, capture-rooted receiver, bare copy, nested or
interleaved declaration remains unsupported. An ordinary scalar index may read
an earlier capture through existing scalar paths; this grants no borrowed-root,
helper-actual or escape authority. Validate each index once after resolving exact
schema shapes. Existing contextual u64 literal, numeric-domain index, depth,
slot, line and token budgets continue to apply.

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

<a id="s-library-012"></a>
**S-LIBRARY-012 - Whole-root mutable bytes.** Normal Source MAY declare
`edit input:Bytes` for one incoming writable descriptor. The implementation MUST
keep a distinct mutable capability; a readonly Bytes value MUST NOT satisfy it.
The selected API/context spells `Bytes` with `edit` access and reports
`scalar-0-mutable-bytes`. Existing readonly types, APIs and fingerprints remain
unchanged. An ordinary declared domain named Bytes remains an ordinary domain.

This bounded profile admits a standalone module or an S-MODULE-007/S-MODULE-010
library graph, scalar domains/Bool/copyable
outcomes and acyclic helpers/control flow, including checked count iteration.
Every byte formal MUST name its explicit root, at most one per function.
Call-local mutable windows require S-LIBRARY-013; readonly loans require
S-LIBRARY-014. Imports follow S-MODULE-007/S-MODULE-010 or S-RECORD-005; mutable graph forwarders, multiple
roots and host/Words/resource mixtures remain unsupported. Standalone Source
copyable records require S-RECORD-004, with Source-only module graphs under
S-RECORD-005; other record mixtures remain unsupported.
Descriptors MUST NOT become locals, values, returned fields or escaping results.
Both original graph admission and subsequent checking inspect unused declarations.
Raw/internal controls receive no writable capability. S-LIBRARY-019 separately
admits explicit guarded scalar snapshots from this exact incoming edit root.

Private Core leaves require one explicit checked provider and a closed Ok/Err
scalar outcome contract. The actual formal MUST be exactly `mutbytes`, occupied
and retained on both ordinary exits, with the declared scalar formals/results.
A compatible-looking readonly carrier or incomplete retention contract MUST NOT
bind. Ordinary Source bodies may return their existing scalar/copyable outcomes;
this adds no function values, allocator, Core instruction or mandatory runtime.

Calls preserve left-to-right evaluation, descriptor identity/extent and actual
byte effects. A checked Core byte store validates index/value before writing;
a provider that writes and then refuses still leaves that write visible. Later
Source domain/arithmetic traps preserve earlier writes while publishing no result
words. Ordinary Err is distinct from trap and retains its exact error, including
zero. Builtin Result keeps its existing Ok0/Err1 transport; named sums retain
their declaration-order tags. Neither ordinary refusal nor failed result
publication implies rollback.

Emission uses Core's existing mutable byte carrier and writable pointer/count
export. Core's selected range/alias checks apply before effects; an empty extent
may share storage where the host contract permits it. Native C, providers and the
host/compiler boundary remain trusted. The [finite mutable-byte gate](../tests/libraries/mutable-bytes/README.md)
separates original/informed transport, byte behavior, native-only misuse and
normal tool histories. It establishes no general resource/async/native proof,
performance/deployment result or whole-agent token gate.

<a id="s-library-013"></a>
**S-LIBRARY-013 - Call-local mutable windows.** Within S-LIBRARY-012, an
argument `input[first..last]` MAY supply a checked mutable provider or Source
helper's edit Bytes formal. The backing MUST be its exact incoming mutable root;
this grants no stored/returned/captured descriptor, extra root, import or mixed
resource/host authority. S-LIBRARY-014 separately admits readonly loans. Existing unsigned literal-position and
numeric endpoint rules apply without a numeric default.

Evaluate endpoints once, left to right, preserving effects and ordinary error
propagation. Snapshot before checking `first <= last <= parent extent`. Invalid
geometry traps before provider entry; later operands MUST NOT run after failure.
Domain/endpoint failures preserve earlier writes. A provider Err remains an
ordinary exact error, including zero; neither path implies rollback.

A helper receives a checked window frame with child-relative bounds. On either
ordinary exit the immediate parent descriptor/extent is restored, with writes
retained in its backing. Nested windows use that immediate parent. Source helper
window calls MUST use existing Core frames rather than inline descriptor
substitution; both requested routes MAY share the same admitted graph. Valid
empty and null-backed zero-length windows follow existing Core host/range rules.

This deliberately extends the earlier whole-root-only gate. The original
S03-mutable-window refusal stays frozen; its separate
[adoption record](../tests/libraries/mutable-bytes/windows/ADOPTION.json) selects
that one positive without relaxing other historical refusals. The
[finite window study](../tests/libraries/mutable-bytes/windows/README.md) separates
14 main histories, one loop composition, native-only null extent and normal
tools. It establishes no general reference/async/native proof or cost advantage.

<a id="s-library-014"></a>
**S-LIBRARY-014 - One-call readonly byte reborrows.** Within the bounded normal
standalone byte graph or the S-MODULE-007 library graph, functions MAY declare
one explicit view or edit Bytes
root. An edit root MAY supply a readonly provider or Source helper, as a whole
root or an existing half-open call-local window. Only that actual argument gets
a fresh readonly type fact; its parent binding MUST retain its distinct mutable
capability. A view root MUST NOT satisfy an edit formal. Stored, returned,
captured or escaping descriptors, extra roots and the existing mixed-profile
exclusions remain unsupported.

Every mutable-to-readonly provider call MUST cross a real bytes-typed adapter,
including bare roots and nullary Err outcomes. Every Source-helper downgrade
MUST use a checked readonly Core frame, including whole-root arguments; inline
descriptor substitution is insufficient. Final Core admission MUST reject an
adapter calling an actual mutbytes provider even if captured metadata claimed
bytes. Metadata shape is not execution authority. Existing readonly provider
binding supports named scalar Ok/Err outcomes; this rule does not add readonly
Result prototypes. Source helpers MAY translate outcomes explicitly. Builtin
Result remains Ok0/Err1 and named sums retain declaration-order tags.

Evaluate endpoints and other arguments in existing order before entry. Readonly
access does not snapshot the backing bytes. On either ordinary exit, restore the
parent descriptor/extent and edit access. Prior writes survive ordinary Err and
later traps; exact provider errors are preserved. Invalid windows trap before
provider entry and publish no result. Existing null/empty host rules apply.

The original S14 and count R04 mixed-declaration refusals are preserved and explicitly adopted
in the [independent packet](../tests/libraries/byte-reborrows/ADOPTION.json).
Its [finite study](../tests/libraries/byte-reborrows/README.md) keeps behavior,
native-only boundaries, Source/provider admission and public-tool gates separate.
No new Core ABI, general lifetime system, native theorem or cost win follows.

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
Source authority, exact builtin identity and explicit view access. Mutable,
host/captured carriers, Core providers, owners and operation units remain excluded.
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

Scalar-0 automatically lowers direct exports to the word-only part of Core's typed C entry: one output for a scalar, tag/payload outputs for an admitted scalar Result, or tag and bounded scalar payload words for a named outcome. It preserves Surface domains and traps under the callable conventions above. This connector does not accept resources, outcome-valued inputs or borrowed host views.

Core's ordinary `i64_to_f64` helper interprets a full two's-complement word as signed and rounds to binary64 nearest-even, including `INT64_MIN` and positive zero. Narrower signed values require sign extension; `fp.of_word` remains unsigned. This library helper adds no Surface signed domain, floating literal, numeric default or host type.

Core's certified scalar forwarding expands internal checked-call admission while retaining this host ABI. Direct trusted C leaves separately accept word literals or repeated live words retained on both exits. Neither rule introduces Surface floating literals or host types or authorizes a provider. The experimental word-library bridge retains its named input mapping, value snapshots and both-exit payload guards; its dependency, privacy and foreign-grant limits remain as stated in S-LIBRARY-001.

Core's foreign-output proof concerns which original formal indices its wrapper writes on a declared exit, their order and lack of duplicate indices. Its separate constructed word-return model restores retained caller inputs, including repeated occurrences, for either ordinary status. Ordinary and opaque reference execution continue to reject foreign leaves; this is not a theorem about arbitrary provider execution. It does not prove a provider initializes those values or establish pointer aliasing and lifetime guarantees. Those remain host obligations; this proof adds no Surface foreign connector.

Core's opt-in `nativeC export-local` packages already admitted typed-storage entries into one C translation unit with internal wrappers and distinct private names. Each source group retains its own declaring-module grants; combined emission rejects duplicate wrappers, provider capture and incompatible provider declarations before producing C. Before the first file, a host can repeat `--inline-root C_SYMBOL` to select private Core entry workers by wrapper name. It can place `--host-prototypes` before, between or after those selections. Core rejects an unknown selection before writing C. This is a host-build choice with no Surface syntax. The optional `--host-prototypes` mode requires prior host declarations and checks their function-pointer types during C compilation without granting additional authority. The existing word/view ABI, ordinary outcomes, visible writes and host/provider obligations remain. This packaging option does not change scalar-0 emission or implement a Surface resource, cleanup or foreign connector.

The separate Core package build profile consumes checked Core declarations and native workers. Surface's existing export commands continue to use their documented Core entry points. A Surface package publisher would need to export its declarations and retain their custody and failure contracts. [Core package profile](../../core/design/packages.md)

Core package placement may group a private worker with its sole concrete
caller while keeping shared/required native definitions linkable. This does
not change ordinary Surface provider queries, inline marked inputs, shared
private snapshots, Result word transport or declaring-module grants. Surface
publishing through that package profile remains a separate connector and
qualification task; object grouping is not a new source default or permission.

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

Rust bindings borrow shared or exclusive byte inputs. A typed slice and its attached Core position stay inside the checked worker. [Core host admission](../../core/spec/SPEC.md#vc-013)

Core rejects C11 keywords as both foreign C symbols and granted host destructor symbols. Native emission also reserves exactly `vv_slots_find`; another spelling still needs ordinary foreign admission, declaring-module authority and a matching provider ABI. These checks add no Surface foreign or owning-host grant and preserve existing valid symbols and transport. [Core VC-013](../../core/spec/SPEC.md#vc-013)

That Core target adds checked Rust `Slot<T>` companions with explicit live/vacant states and both-exit occupancy recovery, alongside the existing by-value API. Invalid occupancy performs no C call or transfer; ordinary refusal may consume an input. Its private typed storage placement retains separate analysis, aliasing and address-observer/provider limits. These are host capabilities described in [Core's owning boundary](../../core/spec/SPEC.md#vc-013), not generated Surface cleanup or a proof that arbitrary Rust-value traces are preserved.

## Traversal and parallel work

<a id="vc-014"></a>
### VC-014 - Structured traversal preserves access and indices

A separate [bounded serial composition](../tests/libraries/scoped-byte-traversal/QUALIFIED.json)
uses existing Source count loops, private edit helpers and one-byte windows.
Its eight histories check original logical indices, completed-prefix retention,
write-before-error, parent re-edit and post-write traps through checked Core,
Reference and native output. Native canaries are observed; callback event counts
remain unobserved. This composition does not bind the generic traversal Plan or
implement the proposed parallel form below. Core contracts and ABI are unchanged.

`parallel for edit item, index in values { ... }` requests an admitted traversal of disjoint mutable elements. It preserves original logical indices, exact visitation under the plan's normal-completion assumptions and the callback's permitted access. The parent cannot use conflicting authority while children run. Captures must satisfy access and mobility contracts.

A backend may select a serial threshold or fall back after a refused spawn only under the traversal contract, without skipping or duplicating completed work. Host panic, cancellation, allocation and spawn failures retain their stated boundaries. Core's `Vive.ScopedTraversal` Plan API is the current target; its ordinary source parser does not yet produce this plan.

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

Pure kernels require no scheduler, dynamic type registry, garbage collector or networking runtime merely to use Surface syntax. Features with genuine runtime work declare their dependencies and costs. Deployment accounting includes required libraries, metadata, host runtimes and sidecars. A source-level token saving does not establish smaller or faster native artifacts.

Each target advertises supported numeric families, layouts, foreign capabilities and resource/async features. A Wasm numeric control does not imply Wasm support for all Core profiles. Unsupported target features are diagnosed before native emission. Implementation limits are documented, deterministic and distinct from language arithmetic semantics.

## Diagnostics and tooling

<a id="vc-018"></a>
### VC-018 - Errors retain the source cause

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

Inference, generic instantiation, effects, progress analysis and optional proof/optimization search have finite documented budgets. Independent bodies may be checked in parallel, but worker/cache choices must preserve accepted programs, diagnostics and interface hashes. Public invalidation and corrupt-cache rejection are part of conformance.

Surface targets at least 2x token efficiency versus idiomatic direct Core authoring: matched-source and whole-task token ratios at most 0.50 are the minimum gate, with continued improvement beyond it. Both ratios remain unmeasured. [TOKENS.md](../TOKENS.md) requires matched semantics, independent success, setup/API/schema/tool/repair/failure accounting, failure-inclusive cost per accepted task and compiler/runtime guardrails. Character count and expanded generated Core are not substitutes for that study.

## Compatibility and editions

<a id="vc-020"></a>
### VC-020 - Both layers evolve under one contract

This specification, its Core companion and the shared compatibility manifest form one reviewed edition. A change to meaning, outcomes, access, custody, ABI, admission or supported lowering updates both sides in the same logical change. A change affecting one side only records why the companion contract remains compatible. No implementation may claim an unavailable connector on the strength of matching document versions.

Stable rule IDs are retained or explicitly superseded. Breaking changes require an edition/contract revision, migration notes and updated positive/rejection fixtures. Generated HTML is rebuilt from Markdown; it is not edited independently. Relevant Core interface source changes require review of the source lock. See the [maintenance commands and change policy](../../docs/spec/README.md).

<!-- compatibility:start -->
| Contract | Surface | Core target / current boundary | Connector |
| --- | --- | --- | --- |
| [VC-001](../../core/spec/SPEC.md#vc-001) - Meaning and representation | scalar-0-subset | wrapping Core words; typed explicit-width signed operations and binary32/64 arithmetic; scalar-0 emits integer range guards; full-u64 bitwise OR in checked Core procedures. A private single-parameter float family checks both f32 and f64 at definition and selects a concrete body at each call. Typed storage reads the upper word of unsigned multiplication with mulhi. Explicit unsigned full-word Surface arithmetic and packed byte projections lower to native Core operations. | scalar-0-only |
| [VC-002](../../core/spec/SPEC.md#vc-002) - Evaluation and control | scalar-0-subset | linked checked procedures with named operands, private by-value words, ownership, protocol grants and ordinary success/refusal exits; bounded structured scalar lowering Certified repeated/literal scalar inputs also close through immutable host field/get/text-equality operations; actual non-val writebacks remain excluded. A framed condition can transfer to a loop, label or exit on the same line. | scalar-0-only |
| [VC-003](../../core/spec/SPEC.md#vc-003) - Every outcome has a contract | scalar-and-stored-nominal-outcomes | checked outcome contexts; ordinary refusal propagation without implicit cleanup; owning-host no-transfer and separate worker live sets. A joined storage scope distinguishes four ordinary worker outcome combinations and retains its entire incoming state on launch refusal. A direct unwindowed call to a resolved nonempty local body with no ordinary refusal omits its unreachable refusal continuation during custody checking. Fault and byte-window preflight retain their own paths. Typed storage can explicitly discard a vacant scalar returned only on success. Checked storage producers can stage fresh success-only scalar outputs in private slots until successful return. An ordinary call may name one continuation for both outcomes. Each edge contributes its own checked state at the join. A trusted ordinary C provider can stage a fresh record of words on success. A refusal publishes none of its fields. Named alternatives carry the same checked payloads in storage and direct call matches. Borrowed cases retain the variant on both exits and lend payloads on a hit. Local, imported and foreign logical calls retain ordered results on both exits through lowering. | word-and-nominal-variant-results |
| [VC-004](../../core/spec/SPEC.md#vc-004) - Custody survives every path | bounded-synchronous-and-view-dependent-owners | System receipts, typed-storage ownership checks and explicit nominal host disposal grants. For a whole word buffer at a foreign leaf, success changes custody and refusal preserves entry occupancy. Checked buffer contraction preserves every initialized element owner on either exit and retains the original backing on refusal. A mobile whole buffer may change worker or enter a capacity-one queue. A refused send retains its original descriptor and payload. A framed refusal handler lowers to checked branches through the active lexical handlers. | bounded-owners-and-private-typed-units |
| [VC-005](../../core/spec/SPEC.md#vc-005) - Loans refer to actual backing | private-incoming-view-duty-and-operation-continuations | common partitions, typed word/byte views, collection-rooted reference results and checked call-scoped byte windows with disjoint literal or matching-cut prefix/suffix sibling loans; private-field read grants; owning-host synchronous shared bytes and receiver-rooted resident loans; exact-view anchored local records and borrowed collection iterators preserve their declared parent on both ordinary exits; a private one-field scoped wrapper may retain the identical immutable view; a wrapper declared via a field requires a direct projection of that exact field from the exact outer view; joins may forget field identity for ordinary reads; shared-reference and typed-slice results may retain multiple declared input origins; local read-loan joins retain every possible parent, with exact-view scoped records and single-receiver owning-host limits unchanged; private paired positions retain two ordered exact views through packing, movement, calls and returns; alternative-origin items remain independent of the position; typed slices of owned or shared compaction cursors borrow only their unread elements. Single private positions can bind an exact slice descriptor. Equal ranges in distinct slots cannot substitute, and double-ended library windows retain the original backing. A synchronous split lends two distinct mutable child ranges over the initialized buffer and restores the one owner on either ordinary exit. A live resident loan excludes buffer contraction because the backing may relocate. Typed-storage joins use distinct slots for custody transfers and borrowed views. Workers may borrow incoming word spans, compatible byte views, and shared references or slices of word, f32, or f64 until both arms join. Direct local captures and typed views of resources remain excluded. A generic joined reader infers the scalar element requirement and passes it to its callers. A mutable byte parent can share a call with its own literal zero-count window in either argument order. The offset still has to fit the parent. An immutable byte descriptor can anchor a private position. Its exact bare root must cross every call where the position enters or leaves. The rule applies to both roots of a pair. An ordinary typed-storage call can borrow the exact bytes of a quoted argument synchronously. A mutable formal rejects the literal. A private synchronous noescape foreign provider may borrow shared or exclusive byte views. The caller keeps each descriptor on both exits. A writable range must be disjoint from all other active ranges. A private position can retain two ordered immutable typed slice descriptor slots. Each remains live on both ordinary exits. A private position can bind one exact mutable byte descriptor. Calls transfer its exclusive position before changing the bytes. A mutable child may swap two indices inside that child. An active destination loan excludes a disjoint scalar slice copy. Reversing an initialized interval or an exclusive child preserves every resident and requires exclusive access. A shared view of a scoped mutable child borrows its root buffer until the view and derived references end. A nested split checks its cut against the selected parent and lends two disjoint descendants of the original backing. Scoped resident edits check child-relative indices and restore the current element and state on each ordinary exit. A statically bound method may borrow one mutable child or two distinct children. Each keeps its relative bounds and returns to the caller on either ordinary exit. Rotating two adjacent occupied runs requires exclusive sparse storage and checks both bounds and occupancy before any write. Two runtime-selected disjoint ranges lend their exact windows of one buffer or live child in request order. Projected places track partial moves, field conflicts and edge-local loan ends. Checked byte windows retain the backing and declared extent on success. Borrowed variant payloads retain the declared input root through their last use. Indexed byte windows validate complete signed-pitch layouts. An incoming mutable position can lend a byte window rooted in its exact descriptor. Byte planes distinguish logical width from readable padding. Byte and bit cursors anchor two-ended reads and trial commits to one descriptor. | private-typed-unit-only |
| [VC-006](../../core/spec/SPEC.md#vc-006) - Liveness is not validity | specified-candidate | retained-reference, arena and generation models; integration scoped | pending |
| [VC-007](../../core/spec/SPEC.md#vc-007) - Values compose their duties | stored-nominal-payload-custody | generic typed storage with explicit binary32/64 scalars, checked sparse-gap growth, positioned double-ended cursor compaction, explicit resources, structural keys and borrowed ordering by selected fields, stable key sorting and borrowed PackedBytes lookup; separate from concurrent System programs; certified literal and repeated read-only scalar call inputs through checked recursive Vive helpers; concrete opaque host values with no source representation or key operations; typed clz/ctz word operations and certified fresh literal puts; borrowed vector/deque/hash iteration, B-tree bounds/ranges/directional readers and checked packed-byte writing under explicit library invariants; bounded occupied-slot search, shared/consuming LinkedList iteration and ordinary word population count; direct trusted C word leaves admit literals/repeated inputs only when each selected live word survives both ordinary exits; 64-bit occupancy masks on owned/shared sparse storage and shared double-ended BTreeSet ranges; checked resident borrowing remains separate; unrelated scalars remain certifiable across shared field/word reads, borrowed comparisons and other supported primitives using known writes where available or disjoint explicit operands and destinations otherwise, subject to both-exit forwarding and byte-window exclusions; ordered-map/set consuming resource iterators with named ordinary disposal, explicit settlement and empty-only release; unchanged scalars remain certifiable across disjoint record pack/unpack footprints; B-tree map/set ordering admits projected K:ord keys while retaining payload duties and API-specific disposer requirements; private paired scoped records and lazy ordered-set union, intersection, difference and symmetric difference; independent copies of map readers and set-algebra cursors retain their views, and allocation refusal preserves the original without returning a copy; retained by-value foreign word leaves may close a certified ordinary forwarding path; ordinary i64_to_f64 interprets full signed words with nearest-even binary64 rounding; explicit live-word inputs give checked procedure bodies writable local copies and retain each caller word on both ordinary exits, including exact six-byte unsigned fields in either byte order; owned and shared compaction cursors expose their unread element count as a word; read-only storage leaves can expose words and shared bytes directly to Rust. A slice position can hold an affine file obligation. Its declared refusal can return the position for a retry. Typed storage admits unary same-precision binary32 and binary64 square root with existing arithmetic NaN observations. An ordinary generic call can infer its whole type list from consistent declared slot types, including vacant outputs. An owning buffer may contract to a capacity bounded below by its initialized prefix, including when the elements themselves own storage. Generic concurrent transports accept a common mobile element type. Successive protocol phases can choose different element layouts. An exclusive word, f32 or f64 buffer can copy an overlapping range from its original contents. Invalid extents preserve all residents. A private record may anchor its fields to an immutable bytes descriptor and retain that dependency on either ordinary exit. An exclusive sparse backing can move an occupied run, including overlapping ranges, into vacant newly covered cells without duplicating or releasing a resident. An exclusive word, f32 or f64 buffer can append original elements into its reserved tail without allocating. Invalid bounds or insufficient capacity preserve the buffer. An exclusive word, f32 or f64 buffer can replace an initialized interval from a disjoint shared slice of the same length. A mutable child can exchange two residents without duplicating their duties. A visible word field may supply a scalar snapshot before an ordinary call transfers its inputs. Direct field arguments require a read-only formal on both ordinary exits. In a scalar read, a local record and a byte layout with the same name make the qualified extent ambiguous. A checked buffer reversal validates the complete interval before moving its elements. A record may own descendants through fixed-size storage and generic wrappers when the reachable specializations are finite. A transferred child retains its own duties. Native disposal traverses recursive stores without allocation or stack growth proportional to the live depth. A nominal policy can bind a generic method to one checked concrete procedure per type tuple. Calls infer ordinary type arguments and specialize directly. The slice comparator returns a private nominal Ordering with three library constructors. Scoped mutable children can lend their exact range to ordinary shared-slice helpers. A nested callback restores its parent on both ordinary exits and preserves completed edits and outstanding disposal duties. Ordinary cached-key slice sorting requires only K:ord, projects at most once per resident and finishes disposal or explicit settlement of every acquired key before moving residents. Projection, scratch-allocation and settlement refusal preserve the original child order. A bound child procedure must match the authored child types and both exit dispositions. Declaration queries retain the authored formals and concrete policy tuples. Occupied-run rotation preserves the original residents and changes only their order. A shared view of one checked split child may stay live across a bounded edit, reversal or nested split of its sibling. The checker rejects overlapping and whole-backing mutations. The checked pair restores its parent on both outcomes and preserves earlier visitor edits. Checked generic requirements propagate key, ordering, disposal, worker transfer, shared-element and static-binding obligations through calls. Static copy and forget permissions derive through opted-in records and alternatives. Generic callers inherit only the required permissions. Copying a buffer element into vacant storage requires copy. Replacing a resident also requires forget. | checked-variant-case-transfer |
| [VC-008](../../core/spec/SPEC.md#vc-008) - Scopes own child work | specified-candidate | System binary fork/join and typed storage dispatch of two checked procedures with distinct slots for whole mobile transfers and borrowed views. Certified scalar inputs may use repeated words or literals. Workers may borrow compatible incoming word spans, byte views, and shared references or slices of word, f32, or f64 until the join. Overlapping reads are allowed and writable byte ranges must be disjoint from other accesses. Ordinary and recursive calls propagate scalar-element and custody-transfer requirements separately. Four ordinary outcome combinations and an unchanged launch-refusal state are checked. General observation collections remain open. A synchronous noescape provider cannot be reached from a parallel worker. The same live incoming immutable bytes formal can supply several worker reads within or across arms. Each capture has its own logical slot. | pending |
| [VC-009](../../core/spec/SPEC.md#vc-009) - Cancellation is a protocol | specified-candidate | Transaction and named I/O/reactor models, plus native typed storage dispatch that defers pthread cancellation until workers join and ownership is restored. General device cancellation remains scoped to its model or provider contract. | pending |
| [VC-010](../../core/spec/SPEC.md#vc-010) - Protocol safety and progress are distinct | specified-candidate | Linked System resources, the bounded network-progress API and ordinary storage channel libraries. Capacity-one source endpoints transport a whole mobile buffer with exact custody on success or refusal. Liveness depends on peers and the provider. | pending |
| [VC-011](../../core/spec/SPEC.md#vc-011) - Libraries declare the protocol once | specified-candidate | Unique explicit frame layouts and nominal phases. In ordinary typed storage a source library declares a phase tag, exact element type and tail for each endpoint. Successful use advances the endpoint, refusal preserves its phase, and ordinary finish requires the end phase. A construction library can bind a publisher that returns the unfinished owner on refusal and a disposer that consumes it on either ordinary exit. | pending |
| [VC-012](../../core/spec/SPEC.md#vc-012) - Public contracts are closed | bounded-value-and-opaque-resource-modules | module/frame privacy, scoped field grants and eligible derived keys; opaque host bindings require their exact declaring module; raw IR has no source visibility; checked public/lexical typed declaration projections retain source names, readable fields and ordinary-exit masks; scalar-call preservation is certified from the complete checked Vive body graph; nullable nominal anchor types and scoped-formal loanFrom associations remain distinct from caller view identity and export authority; direct foreign retention is a separate declared word-ABI boundary, without a checked Vive body; projected wrappers expose anchorField only to a caller allowed to pack/unpack, independently of the public outer anchor; shared-read and comparison write footprints and the disjoint operand check for other supported primitives depend on complete bodies, independently of public signatures or exit masks; record pack/unpack footprints include the record and every field slot, independently of public signatures; multiple returned origins are reported as loanFromAny source names with loanFrom null, preserving the single-origin loanFrom and exact scoped-view association; pairedFrom records ordered source names with loanFrom null and loanFromAny omitted; nominal pairedRoots exposes ordered root types while pairedFields retains lexical construction visibility; null anchor does not rule out scoped dependencies; checked declaration queries identify marked word inputs under their declared names. The nominal query exposes the required slot type of a single anchor in anchorView. The public declaration query hides private float families. In the defining module, each authored family has a finiteDomains entry for its two permitted precisions. Mobile nominal and concurrent foreign contracts are declared by the owning module. Private source wrappers can expose typed endpoints while retaining their raw provider grants. A checked provider snapshot returns the public interface and its exact ordered source texts. A source-only query returns the same source identity without checking procedure bodies. Actual borrowed host declarations, including unused/empty schemas, report optional hostView:true; ordinary/resource/opaque rows remain unchanged. This checked classification preserves order, field filtering and constructible facts without granting packing or host execution. A framed module may expose a trusted C binding to direct importers with pub extern c. The declaring module owns its grant. Native batch and embedded exports can select public roots by prefix and report transitive sources, worker origins and provider declarations. Batch exports can generate matching ABI headers. | closed-values-and-opaque-resource-modules |
| [VC-013](../../core/spec/SPEC.md#vc-013) - The selected host path must admit the values | scalar-0-subset | C-backed Rust bindings for synchronous borrows, mutable byte views and exit-specific scalar payloads; typed C named words/spans/byte views, module-authorized native assembly, binary32/64 ambient operations and single-expression contraction, and foreign leaves and checked local C packaging with per-group grants; typed floating-control admission; separate experimental nominal owning-host export with synchronous shared bytes and explicit provider obligations; additive occupancy-checked Rust Slot companions with separate typed-placement and address-observer limits; internal scalar-forwarding admission retains the existing ABI and foreign boundary; owning-host admission refuses freestanding anchored records, including word-only disposable representations; exact sparse-search provider reservation and C11-safe foreign/destructor symbols; typed C exports may have zero results and use void for an empty parameter list; hidden owning receiver qualification requires whole-graph classification and disjoint live backing; exact occupancy-mask provider reservation; projected scoped wrappers retain the owning-export refusal; paired positions retain the freestanding owning-export refusal and existing host ABI; public monomorphic Values entries borrow Rust byte or word slices for one call, may call checked helpers, including recursive ones, and return the declared scalar results for either exit in declaration order. A direct slice anchor stays outside standalone C, Rust borrowing bindings and owning-host value transport. Local C packages can repeat --inline-root before the first file and mix it with --host-prototypes. Individually granted private C leaves may move initialized owned word buffers by value or return them through staged success-only outputs. Reachable typed square root uses Core native floating-control admission and reserves its two libm names in rendered C. Concurrent trusted leaves require an explicit threadsafe or transfer contract. The generic transfer ABI stages vacant outputs and keeps the original descriptor on refusal. Joined scopes are excluded from owning-host export. A byte-view position may be used locally inside a typed C word export and cannot be returned as a freestanding host value. A granted private noescape C declaration admits shared or writable byte views and words. Each view crosses as its original pointer and byte length. Writes to a mutable range remain visible on refusal. The provider must stay within each extent, preserve read-only bytes, return without unwinding and release access without retaining the pointer. Typed C word exports may select a C11 struct carrier with status and declaration-order result words; false returns zero result words while retaining existing input-view admission and visible prior writes. Opt-in Rust bindings for typed C value roots use call-scoped Rust slices and return the same C-layout status and word fields. An export with a reachable foreign provider requires an unsafe Rust call and its declaring-module grant. The external C batch admits one consistent signature per provider and reserves every public export name against provider aliases. Banked/copied-owner C wrapper symbols reserve vive_allocation_policy; pure allocation-policy and output-publication contracts remain unchanged when unused bank frames are omitted. Concrete Rust bindings may declare typed member projections. Target-library loads and layout specialization preserve the same borrowed objects and exit payloads. Private ambient expressions add exact bits/select/math calls and private scalar call policies; explicit region arithmetic admits mixed inputs and ordered scalar or memory recurrences in a checked loop with shape-only geometry preflight and original-worker fallback; other policies, scoped compiler settings and reserved math C symbols remain. Typed positional conversions keep one consistent source kind per consecutive input index, guard integer32 word representations before conversion, and permit mixed private helper parameters. Shared Core ambient header parsing adds checked logical call notation without changing public word transport or Source resource authority. Native-call expressions may return several floating or normalized predicate results through one private aggregate. Checked floating-to-unsigned-word conversion admits exactly the finite operands with representable integer parts. Framed procedures read nominal host fields and index borrowed slices. C exports map those fields to application members, check their declared borrow ranges and track callback invalidation through checked calls. | scalar-0-only |
| [VC-014](../../core/spec/SPEC.md#vc-014) - Structured traversal preserves access and indices | specified-candidate | admitted traversal Plan and Rust adapter; serial byte maps with copied word or borrowed read-only byte contexts, forward/reverse forms and finite layout families; Surface connector pending | pending |
| [VC-015](../../core/spec/SPEC.md#vc-015) - Surface must justify its translation | scalar-0-subset | common graph admission and model theorems; profile trust limits. The per-step phase-erasure and receive-phase alignment theorems assume admitted payloads and a serialized capacity-one queue. | scalar-0-only |
| [VC-016](../../core/spec/SPEC.md#vc-016) - Profiles preserve semantics | scalar-0-subset | native analyses, proved call-site workers, word tables with quoted u8 byte sequences and byte maps with synchronous read-only captures; certified scalar input preservation and distinct C scalar objects; opaque logical custody observations and finite owning-host component evidence, with native/provider trust boundaries retained; finite-prefix vacancy and checked shift-loop results; remaining-byte extent certificates on reachable reference histories, with native and placement refinement separate; remaining-byte certificates propagate measured upper bounds through copies/comparison edges, with the same source outcomes and native trust boundary; closed measured-minimum certificates for literal byte accesses discharge extent checks only; conditional foreign word-ABI return/restoration model and finite-trace hidden-receiver access model retain complete-footprint, pointer-origin and provider premises; closed compared-word upper bounds separately discharge justified store value-width tests while retaining independent address checks; closed signed-byte/halfword facts justify a representable int32 product with exact full-word reference behavior, while renderer/toolchain refinement remains separate; local comparison initialization/restoration preserves outside caller slots on ordinary returns, separately from full key-lowering and native refinement; low-word local representation and guarded read-only counted loops on speed-optimized x86-64 GCC, with scalar refusal fallback and separate per-step/schedule versus native trust boundaries; checked record movement preserves slots outside its footprint; guarded directional byte scans retain scalar propagation/refusal fallback and final byte/cursor/count results, with local memory proofs separate from native refinement; local join-retention and universal origin-coverage proofs retain slot-table premises and do not establish full checker/native refinement; origin unions add no runtime tag or host ABI; paired dependency identity and separate bounded closed-jobs/FIFO model evidence retain their assumptions and native trust boundaries, including six-byte field maps; complete checked equality spans can use Rust slice equality, with scalar execution for partial bounds and separate native trust. Borrowed Rust helpers restore parent byte views and observable word arguments on both ordinary returns. Reordered control-flow edges preserve their destinations, with compiled behavior checked separately. Whole-buffer staging selection is proved against the declared exit, with separate physical pthread/pipe provider evidence. Integer floor, midpoint and decoded-grid lemmas cover the square-root reference, with native libm agreement tested separately. Region planning tracks descriptor stability on continuing edges and effects on every observable prefix. Grouped record stores preserve borrowed windows and writes before refusal. | scalar-0-only |
| [VC-017](../../core/spec/SPEC.md#vc-017) - Runtime roots are explicit | specified-candidate | profile-specific native/runtime/target and interpreter limits. Typed storage launches two joined pthread workers on the supported native path. Queue serialization, wakeup and correct foreign disposal are provider obligations. | pending |
| [VC-018](../../core/spec/SPEC.md#vc-018) - Errors retain the source cause | scalar-0-subset | source-aware Core diagnostics and scalar source mappings; richer cross-layer mappings pending. The signature query reports visible calls, parameter modes, both result lists and example call forms. | scalar-0-only |
| [VC-019](../../core/spec/SPEC.md#vc-019) - Checking is bounded and reproducible | scalar-0-subset | bounded inference, generic checks and table evaluation. Declaration queries use the whole-program check and its name scope. Core checks joined worker captures and each exit state. Running the compiler’s own declaration checks in parallel remains a scalability goal. Generic requirement inference computes a least reachable set with checked substitutions. Declaration queries expose residual duties and lexical origins. | scalar-0-only |
| [VC-020](../../core/spec/SPEC.md#vc-020) - Both layers evolve under one contract | scalar-0-subset | paired specs, reviewed Git source inventory and executable conformance records | scalar-0-only |
| [VC-003](../../core/spec/SPEC.md#vc-003) - Every outcome has a contract | scalar-and-stored-nominal-outcomes | checked outcome contexts; ordinary refusal propagation without implicit cleanup; owning-host no-transfer and separate worker live sets. A joined storage scope distinguishes four ordinary worker outcome combinations and retains its entire incoming state on launch refusal. A direct unwindowed call to a resolved nonempty local body with no ordinary refusal omits its unreachable refusal continuation during custody checking. Fault and byte-window preflight retain their own paths. Typed storage can explicitly discard a vacant scalar returned only on success. Checked storage producers can stage fresh success-only scalar outputs in private slots until successful return. An ordinary call may name one continuation for both outcomes. Each edge contributes its own checked state at the join. A trusted ordinary C provider can stage a fresh record of words on success. A refusal publishes none of its fields. Named alternatives carry the same checked payloads in storage and direct call matches. Borrowed cases retain the variant on both exits and lend payloads on a hit. Local, imported and foreign logical calls retain ordered results on both exits through lowering. | word-and-nominal-variant-results |
| [VC-004](../../core/spec/SPEC.md#vc-004) - Custody survives every path | bounded-synchronous-and-view-dependent-owners | System receipts, typed-storage ownership checks and explicit nominal host disposal grants. For a whole word buffer at a foreign leaf, success changes custody and refusal preserves entry occupancy. Checked buffer contraction preserves every initialized element owner on either exit and retains the original backing on refusal. A mobile whole buffer may change worker or enter a capacity-one queue. A refused send retains its original descriptor and payload. A framed refusal handler lowers to checked branches through the active lexical handlers. | bounded-owners-and-private-typed-units |
| [VC-012](../../core/spec/SPEC.md#vc-012) - Public contracts are closed | bounded-value-and-opaque-resource-modules | module/frame privacy, scoped field grants and eligible derived keys; opaque host bindings require their exact declaring module; raw IR has no source visibility; checked public/lexical typed declaration projections retain source names, readable fields and ordinary-exit masks; scalar-call preservation is certified from the complete checked Vive body graph; nullable nominal anchor types and scoped-formal loanFrom associations remain distinct from caller view identity and export authority; direct foreign retention is a separate declared word-ABI boundary, without a checked Vive body; projected wrappers expose anchorField only to a caller allowed to pack/unpack, independently of the public outer anchor; shared-read and comparison write footprints and the disjoint operand check for other supported primitives depend on complete bodies, independently of public signatures or exit masks; record pack/unpack footprints include the record and every field slot, independently of public signatures; multiple returned origins are reported as loanFromAny source names with loanFrom null, preserving the single-origin loanFrom and exact scoped-view association; pairedFrom records ordered source names with loanFrom null and loanFromAny omitted; nominal pairedRoots exposes ordered root types while pairedFields retains lexical construction visibility; null anchor does not rule out scoped dependencies; checked declaration queries identify marked word inputs under their declared names. The nominal query exposes the required slot type of a single anchor in anchorView. The public declaration query hides private float families. In the defining module, each authored family has a finiteDomains entry for its two permitted precisions. Mobile nominal and concurrent foreign contracts are declared by the owning module. Private source wrappers can expose typed endpoints while retaining their raw provider grants. A checked provider snapshot returns the public interface and its exact ordered source texts. A source-only query returns the same source identity without checking procedure bodies. Actual borrowed host declarations, including unused/empty schemas, report optional hostView:true; ordinary/resource/opaque rows remain unchanged. This checked classification preserves order, field filtering and constructible facts without granting packing or host execution. A framed module may expose a trusted C binding to direct importers with pub extern c. The declaring module owns its grant. Native batch and embedded exports can select public roots by prefix and report transitive sources, worker origins and provider declarations. Batch exports can generate matching ABI headers. | closed-values-and-opaque-resource-modules |
| [VC-013](../../core/spec/SPEC.md#vc-013) - The selected host path must admit the values | scalar-0-subset | C-backed Rust bindings for synchronous borrows, mutable byte views and exit-specific scalar payloads; typed C named words/spans/byte views, module-authorized native assembly, binary32/64 ambient operations and single-expression contraction, and foreign leaves and checked local C packaging with per-group grants; typed floating-control admission; separate experimental nominal owning-host export with synchronous shared bytes and explicit provider obligations; additive occupancy-checked Rust Slot companions with separate typed-placement and address-observer limits; internal scalar-forwarding admission retains the existing ABI and foreign boundary; owning-host admission refuses freestanding anchored records, including word-only disposable representations; exact sparse-search provider reservation and C11-safe foreign/destructor symbols; typed C exports may have zero results and use void for an empty parameter list; hidden owning receiver qualification requires whole-graph classification and disjoint live backing; exact occupancy-mask provider reservation; projected scoped wrappers retain the owning-export refusal; paired positions retain the freestanding owning-export refusal and existing host ABI; public monomorphic Values entries borrow Rust byte or word slices for one call, may call checked helpers, including recursive ones, and return the declared scalar results for either exit in declaration order. A direct slice anchor stays outside standalone C, Rust borrowing bindings and owning-host value transport. Local C packages can repeat --inline-root before the first file and mix it with --host-prototypes. Individually granted private C leaves may move initialized owned word buffers by value or return them through staged success-only outputs. Reachable typed square root uses Core native floating-control admission and reserves its two libm names in rendered C. Concurrent trusted leaves require an explicit threadsafe or transfer contract. The generic transfer ABI stages vacant outputs and keeps the original descriptor on refusal. Joined scopes are excluded from owning-host export. A byte-view position may be used locally inside a typed C word export and cannot be returned as a freestanding host value. A granted private noescape C declaration admits shared or writable byte views and words. Each view crosses as its original pointer and byte length. Writes to a mutable range remain visible on refusal. The provider must stay within each extent, preserve read-only bytes, return without unwinding and release access without retaining the pointer. Typed C word exports may select a C11 struct carrier with status and declaration-order result words; false returns zero result words while retaining existing input-view admission and visible prior writes. Opt-in Rust bindings for typed C value roots use call-scoped Rust slices and return the same C-layout status and word fields. An export with a reachable foreign provider requires an unsafe Rust call and its declaring-module grant. The external C batch admits one consistent signature per provider and reserves every public export name against provider aliases. Banked/copied-owner C wrapper symbols reserve vive_allocation_policy; pure allocation-policy and output-publication contracts remain unchanged when unused bank frames are omitted. Concrete Rust bindings may declare typed member projections. Target-library loads and layout specialization preserve the same borrowed objects and exit payloads. Private ambient expressions add exact bits/select/math calls and private scalar call policies; explicit region arithmetic admits mixed inputs and ordered scalar or memory recurrences in a checked loop with shape-only geometry preflight and original-worker fallback; other policies, scoped compiler settings and reserved math C symbols remain. Typed positional conversions keep one consistent source kind per consecutive input index, guard integer32 word representations before conversion, and permit mixed private helper parameters. Shared Core ambient header parsing adds checked logical call notation without changing public word transport or Source resource authority. Native-call expressions may return several floating or normalized predicate results through one private aggregate. Checked floating-to-unsigned-word conversion admits exactly the finite operands with representable integer parts. Framed procedures read nominal host fields and index borrowed slices. C exports map those fields to application members, check their declared borrow ranges and track callback invalidation through checked calls. | scalar-0-only |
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
| SF-012 - Scope owns jobs; observations can live in ordinary scoped collections | [VC-008](#vc-008) | [recovered-ancestry](../FEATURES.md) |
| SF-013 - Linear task results require explicit join or recovery | [VC-008](#vc-008) | [core-model-and-recovered-design](../FEATURES.md) |
| SF-014 - Cancellation request, acknowledgement and target quiescence are distinct | [VC-009](#vc-009) | [separate-model-proofs](../FEATURES.md) |
| SF-015 - Publication needs matching release/acquire and valid generations | [VC-010](#vc-010) | [core-and-separate-model-proofs](../FEATURES.md) |
| SF-016 - Actual backing identity differs from pointer or close-token identity | [VC-005](#vc-005) | [recovered-design-and-model-evidence](../FEATURES.md) |
| SF-017 - Prefix safety plus explicit bounded session/network progress | [VC-010](#vc-010), [VC-015](#vc-015) | [core-model-proofs](../FEATURES.md) |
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

S0 source examples have grammar and document checks. The scalar-0 compiler has independent source/rejection tests and full-flow reference/native tests; broader S0 lowering, resource adapters and the held-out agent study remain open. Hand-authored Core fixtures still establish only their separate declared profile evidence. The contract manifest records these boundaries rather than treating paired documentation as general parity evidence.

Open experiments include alternative spellings/structured authoring, numeric extensions and representation, the implementation language, inference/generalization budgets, specialization/sharing and wider host/target support. They may evolve this draft. Any change must retain recovered guarantees or record an explicit, reviewed disposition.

For the existing executable control, read [numeric-domain frontend 0.2](../../docs/vive/18-domain-frontend.md). For current fundamental operations and their actual admission paths, read the [Core specification](../../core/spec/SPEC.md). The [research and editorial notes](../../docs/spec/RESEARCH.md) explain the reference-manual practices used here.

## Qualification notes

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


This document defines **Surface S0**, a complete candidate for discussion and conformance work. The **scalar-0** development compiler implements the bounded subset below through checked Core; the broader grammar remains a candidate, not a production syntax freeze. The root numeric frontend remains a separate executable research control. Core's implemented profiles are specified in the [companion Core specification](../../core/spec/SPEC.md).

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
