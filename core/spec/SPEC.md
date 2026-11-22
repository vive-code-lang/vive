# Vive Core specification

The checked foundation for values, control flow and resource responsibility.

<!-- edition:start -->
> **Paired edition 0.1-draft.340 / contract 352.** Surface S0 is a candidate; scalar-0 implements a bounded subset through Core. Core C0 describes the recorded profiles. Interface source reviewed at `d0ec409937ffc2cfe3e7e001c408c73b30db6770`; broader Surface connectors remain pending.
<!-- edition:end -->

Core represents programs as procedure graphs with explicit input and result contexts. Admission checks every possible modeled continuation. A successful dynamic bounds check and an ordinary failure are both typed behavior; a raw machine fault is a different event.

Start with [scope, status and notation](#scope-status-and-notation) to identify the profile a rule applies to, then read the [ordinary program](#a-complete-ordinary-program) and [source grammar](#ordinary-source-and-grammar). Shared `VC-` rules connect this reference to Surface; `C-` rules describe Core details. The [qualification notes](#qualification-notes) record bounded studies and do not extend those rules.

## Scope, status and notation

**MUST**, **MUST NOT**, **SHOULD** and **MAY** express the requirements of a conforming implementation of the named profile. Stable `VC-` identifiers match the companion Surface rule. `C-` identifiers define Core-specific details. Examples are executable only when listed as such in the conformance manifest. A library/model theorem applies under its stated assumptions; it is not a theorem about arbitrary generated native code.

The reference separates source syntax, validation, execution, libraries and implementation boundaries. The [source lock](../../docs/spec/sources.lock.json) records inspected interface files. The [maintenance guide](../../docs/spec/README.md) specifies paired updates and executable checks.

| Profile | Entry | Values and current boundary |
| --- | --- | --- |
| Core procedures and protocol libraries | `vive check`, `Vive.Compiler.check`, `Vive.Compiler.load` | Named slots, declared exits and protocol grants in one checked graph. The scheduler certificate covers representable word-bank programs. |
| Typed storage | Core source with typed storage slots | Nominal resources, generic buffers, scoped loans and joined workers share procedure admission and lowering. |
| Rust host binding | `nativeC bind-rust FILE OUT_DIR PROCEDURE SYMBOL` | Borrowed inputs and checked exit payloads through the native C worker |
| Experimental owning Rust host | `nativeOwn SOURCE API HOST_METADATA OUTPUT`; `Native.HostOwning.bundle` | Explicit nominal host grants, ordinary native owners, receiver-rooted resident loans and synchronous incoming bytes; target/provider admission in VC-013 |
| Scoped traversal | `Vive.ScopedTraversal` Plan API | Admitted chunk/index/loan traversal and a Rust adapter; not produced by the ordinary source parser |
| Additional formal studies | Named Lean APIs/models | Retained references, sockets, reactor/device states, queue pools and other models; availability is per API, not implied ordinary source syntax |

Core resolves ordinary procedures in one linked module graph. Each declaration supplies named slots, any protocol grants, and the states of its success and refusal exits. A bare input slot starts vacant and its type follows its declared exits and checked uses, defaulting to word. A typed input is live unless marked vacant. The frontend checks private names, frame brands, argument types, loan origins and held grants at their points of use. Protocol operations require a file-local library import. The requested host entry determines the executable or export ABI.

The Core checker represents ordinary scalars as SSA values and records typed places, block occupancy and fault cleanup. A fallible call has distinct word results on success and refusal. A window that refuses before entering the callee preserves its incoming arguments. The optimizer transforms this checked graph and records bounds decisions at the original instruction positions. Native lowering uses the resulting procedure plans to choose each C frame. A procedure can receive read-only inputs by value and receive writable or owned slots by address. It also receives bank addresses when its own operations or a callee require them. Services and host exports call workers produced by the same C emitter. A copied-word-buffer host links the Core runtime for allocator admission and disposal. The scheduler certificate used by formal studies describes a projection of the checked graph. [Frame lowering](../Vive/Core/Native/Lowering.lean) · [Worker emission](../Vive/Core/Native/WorkerBody.lean)

## A complete ordinary program

```vive
proc main in buffer value ok value:word err -
  alloc buffer 2 else failed
  views buffer fork (write 0 1 store 0 7) (write 1 1 store 0 11) else drop
  load value buffer 1 else drop
  release buffer
  return ok
drop:
  release buffer
failed:
  return err
end
```

The buffer remains one allocation. The view program gives the children disjoint editable subranges, and the parent reads after they complete. Both returning outcomes release the owner. The [retained source example](../examples/split-view.vive) is checked through the public frontend.

## Ordinary source and grammar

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

<a id="c-lex-001"></a>
**C-LEX-001 - Lines and names.** Ordinary source is line-oriented UTF-8 text. A `#` starts a comment through the end of its line. Inside a quoted typed-storage call argument it is a byte of the argument. Whitespace separates tokens; the tokenizer also separates `(` and `)`. It does not insert separators around other punctuation. Each declaration header, instruction and `end` occupies a line. A label may precede the instruction on the same line.

Names begin with a character satisfying Lean's `Char.isAlpha` or `_`; subsequent characters satisfy `Char.isAlphanum` or are `_` or `-`. Case is significant. The actual predicate, rather than a broader Unicode-identifier standard, defines the accepted class. Qualified library operation names and capability markers have the productions below. The System profile uses names and word operands. Typed-storage calls also accept [quoted byte arguments](#quoted-byte-arguments).

`NAT` denotes a nonnegative decimal token accepted by `String.toNat?`. A word operand literal must be below `2^64`; physical indices/length literals in view syntax are natural numbers. Import path tokens contain no whitespace or quoting. `NL` is a line boundary after comments and empty lines are removed. The grammar leaves primitive-specific arity to the operation table.

```ebnf
document = { import-line }, { frame | procedure } ;
import-line = "import", ( library | PATH | "proc", NAME ), NL ;
library = "channel" | "publication" | "transaction" ;
frame = "frame", NAME, field, { field }, NL, { frame-clause }, "end", NL ;
frame-clause = ( "expose", { NAME } | "state", NAME, { NAME } ), NL ;
field = NAME, [ ":", kind ] ;
kind = "vacant" | "word" | "owner" ;
frame-ref = "%", NAME, [ ".", NAME ] ;
capability = "@tx" | "@rx" | "@pub:", PUBSTATE | "@txn:", TXNSTATE ;
signature-list = "-" | ( field | frame-ref | capability ), { field | frame-ref | capability } ;
exit-list = "=" | signature-list ;
procedure = [ "private" ], "proc", NAME, [ "cold" ], "in", signature-list,
            "ok", exit-list, "err", exit-list, NL, { line }, "end", NL ;
line = [ NAME, ":" ], [ instruction ], NL ;
instruction = primitive, [ edges ]
            | "jump", NAME | "branch", NAME, NAME | "return", ( "ok" | "err" )
            | "call", NAME, [ "with", cut ], [ edges ] | "tail", NAME
            | "fork", NAME, NAME, "with", cut, [ edges ]
            | "dispatch", NAME, "in", NAME, { NAME }, "with", cut,
              "->", NAME, NAME, [ NAME ]
            | "taildispatch", NAME, "in", NAME, { NAME }, "->", NAME ;
edges = "else", NAME | "->", NAME, NAME ;
cut = "-" | ( NAME | frame-ref | CUT-CAPABILITY ), { NAME | frame-ref | CUT-CAPABILITY } ;
operand = NAME | NAT ;
primitive = SYSTEM-OP | LIBRARY-OP | "views", NAME, view-program ;
view-program = "skip" | "load", NAT | "store", NAT, NAT
             | "seq", "(", view-program, ")", "(", view-program, ")"
             | "fork", "(", access, NAT, NAT, view-program, ")",
                       "(", access, NAT, NAT, view-program, ")" ;
access = "read" | "write" ;
```

Punctuation inside slot/frame/capability tokens is joined in actual source: `x:word`, `%Vector.live`, `@txn:fresh`. `PUBSTATE`, `TXNSTATE`, `CUT-CAPABILITY`, `SYSTEM-OP` and `LIBRARY-OP` are the finite vocabularies defined below. A document must contain a procedure to compile. Each procedure has a nonempty body, each label names an actual instruction, and names of slots, procedures and labels must satisfy their respective uniqueness checks.

Imports precede declarations. A token ending in `.vive` or containing `/` denotes a file dependency; other import tokens must name an admitted built-in library. Relative dependencies resolve against the importing file and are loaded once by real path, including cycles. Procedure names share the linked name table; built-in import scope remains file-local. Filesystem/read failures are tool errors, not typed program outcomes.

## Physical values and arithmetic

<a id="vc-001"></a>
### VC-001 - Meaning and representation

Ordinary System slots have kind `vacant`, `word` or `owner`. A bare slot name in a header denotes a vacant local. A word is an unsigned 64-bit scalar; an owner denotes custody of a modeled allocation. Equal bit width does not make the ownership judgments interchangeable.

`add`, `sub` and `mul` compute modulo `2^64`. `lt` and `le` compare unsigned values. `and`, `or` and `xor` are bitwise; `or` sets each result bit when either input bit is set. `shl` and `shr` use the shift count modulo 64. `ctz 0` is 64. The System profile supplies no division, general signed arithmetic, floating operation or automatic narrow storage. Typed storage has the separate explicit numeric operations in VC-007. A Surface bounded integer therefore needs guards or proof that its checked arithmetic agrees with these operations.

Typed storage also uses wrapping words. Rust-host words render as `u64` with wrapping operations. This does not settle Surface's numeric defaults or expose host layout as a wire codec. The source and native ABI of each profile remain distinct contracts.

In typed storage, `private proc name<T:float>` declares an ordinary private procedure with one type parameter ranging over exactly `f32` and `f64`. Core substitutes each precision into its formals, locals and call type arguments, including nested storage types. Both concrete bodies must pass the ordinary instruction, exit and ownership checks even when neither is called. Within its defining module, a call selects one precision directly or forwards the parameter of another such family. Each native export lowers the bodies reachable from its concrete entry. [Finite float example](../bench/declarations/finite-float.vive)

In typed storage, `mulhi dst a b` reads both unsigned 64-bit word operands and writes the upper word of their mathematical product to `dst`. The result is `floor((a * b) / 2^64)` and is defined for every pair of words. The ordinary `mul` instruction supplies the lower word. The standard library's `product` procedure returns both. For example, squaring `0xffffffffffffffff` gives `0xfffffffffffffffe` in the high word and `1` in the low word. [Word product library](../std/word_product.vive) · [Executable example](examples/storage-word-product.vive)

## Procedures, contexts and control

<a id="vc-002"></a>
### VC-002 - Evaluation and control

Surface S-RECORD-001's private scalar products use existing word slots and private
multiword calls, without a sum tag, heap object or native record ABI. Source
nominal identity and snapshot semantics are checked before lowering; equal Core
word shapes do not authorize Source conversion. Imported libraries may use
private products behind scalar wrappers, including bounded flattened nested
products. Source qualification, visibility, acyclic layout dependencies and
complete declaration partitions are checked before Core admission. Public scalar
entries remain unchanged. Surface may infer exact private record input types
before ordinary checking from calls or closed contexts; that adds no Core
inference, transport change or public signature inference. Core typed record
storage is a separate capability, not implicitly selected by this product connector. Public Source copyable record contracts may
share these internal word calls across Surface modules; their record-valued
helpers use Source's separate entry rules. S-RECORD-006 adds pure public plain
record entries through declaration-order flattened word formals, using this
existing Core ABI rather than Core application-record transport. Source's
factored logical field offsets and Core formal mapping must agree with emitted
entries; both renderers check that association. Record-bearing outcomes and
resource/provider/view/host mixtures remain Source-only at this new boundary.
Core-generated value-root headers retain status plus fresh words, with zero
payload on false. Bare pointer roots publish no result on false and may have no
generated header; reviewed authored test headers are not generated artifacts.
Standalone Surface JSON remains scalar-only. No Core operation, source lock,
foreign grant or native theorem changes. The [new packet](../../surface/tests/records/native/CONTRACT.md)
passes at `948344a7d`:17 original histories34 Reference/68 pointer/68 value-root
observations, with four informed histories and misuse/reuse/mutation controls
separate. Its299-member [retention](../../docs/research/results/native-record-linux.json)
verifies exact restore; no broader native correctness or performance follows.
Surface S-RECORD-007 separately admits pure scalar/Bool-input public producers
of copyable record-bearing Result/named outcomes. The frontend closes its public
record/domain schemas, normalizes each alternative and emits the existing word
carrier: declaration-ordered tag, active flattened leaves, then zero padding to
the maximum arm width. Inactive words are not values of inactive nominal types.
Ordinary Source Err0 and all-zero success remain distinct from Core false; pointer
nonpublication/value-header zero-on-false rules are unchanged. The single Surface
layout plan includes records in either result arm. Pure copyable inputs/composition require S-RECORD-008; mixed-authority profiles
and standalone compound JSON remain excluded. The
[frozen producer packet](../../surface/tests/records/native-outcomes/CONTRACT.md)
has a separate finite connector gate at `c471d2e11`:8 original histories,
16Reference/32pointer/32value observations with refusal/fault actors separate.
That is not a Core source/ABI/default change or native correctness theorem. The historical reviewed interface lock remains unchanged.

Surface S-RECORD-008 composes pure copyable scalar/record/outcome parameters and
results when a boundary contains a record. Its one normalized word plan includes
full parameter widths and record closure from all incoming/outgoing alternatives.
The existing exported-entry guard checks each tag, selected active leaf and zero
padding before body work, even for unused parameters. Padding is not interpreted
as an inactive nominal value. Ordinary Err0/all-zero Empty retain true status;
invalid input takes the existing false/nonpublication path. Source visibility,
nominality, snapshots, budgets and authority exclusions still apply. This is a
frontend layout/admission extension over existing checked word procedures, not a
Core object/calling-model change. The [frozen input packet](../../surface/tests/records/native-outcome-inputs/CONTRACT.md)
has its own pending connector qualification; Source/interface review does not
prove C/OS/native refinement. No Core operation, ABI/default or historical
source-lock change follows.

Irrefutable Surface record bindings evaluate their RHS once and copy the selected
scalar/child snapshots through existing word operations, preserving ordinary
call custody and trap behavior. Private Surface outcomes may carry a single
copyable record payload through the existing guarded tag/word carrier; matching
and propagation retain complete snapshots and exact scalar errors. Closed public
Surface module contracts may share these compound values through Source helpers
while native record-bearing entry transport remains excluded. Scalar Result
entries in record-bearing programs retain the existing word ABI. Private mixed
record/scalar alternatives use cumulative checked leaf intervals under the same
word budget; logical payload arity does not define storage offsets. Closed
public Source module contracts may share these mixed values without native
record-bearing entries. Copyable record-valued Result errors use complete active
fault intervals and destination padding through the same checked word carrier;
scalar-error ABI and owning acquisition errors are unchanged. Copyable record
payload bindings reuse ordinary checked match/word snapshots; terminal scope
and resource exclusions remain Source admission obligations. These Source extensions add
no Core operation, schema or calling convention and establish no native-refinement
theorem.

A program is a finite procedure table. Each procedure declares an entry context, success context and failure context. Its instructions form a finite graph with labeled successors. Calls and loops may recurse without a static language depth limit; actual execution is subject to storage and tool limits.

The Core package build profile admits a client against checked provider declarations. Entry and exit occupancy, returned-loan origins, required grants, method obligations and any callee facts used to admit a call are mandatory. Optional effect summaries and concrete body imports can improve generated code. An opaque compiled worker carries the same partial writes, refusal and fault behavior. New generic instances require a checked definition. [Package format and build profile](../design/packages.md)

Package native placement can group a private worker with its sole concrete
caller. Public/exported workers and workers required by other callers or native
objects retain linkable definitions. Archive placement uses producer-wide
caller information, including generic, method and resident references.
`objectCalls` and `archiveWorkers` carry native closure and producer-ownership
information; they are not optional effect summaries. Keep the package driver
and compiler protocol paired. Placement preserves the declared exits,
writebacks, faults and grants; native rendering and linking remain trusted.

#### File-authored procedures

The file loader supports ordinary Core declarations, complete Surface modules and Surface bodies within a Core declaration. File imports resolve relative to the declaring file. Packages resolve logical module imports through their shared interfaces. Value-oriented Surface bodies use the Lean expression parser and elaborator. Physical frame modules and bodies name places and exits explicitly. Both routes feed located declarations to ordinary Core admission. [Source and Core entry points](../../surface/CORE_INTERFACE.md#boundary-and-entry-paths)

```vive
proc packet_word in src:bytes pos:word out?:word ok = out err =
surface {
  return Word(src.u32be[pos]);
}
end
```

A `frame module` names the physical places and both continuation signatures in Surface source. In a mixed file, `surface frame {` introduces this body grammar inside an existing Core `proc`. The frame can declare type parameters, ownership transfers, borrows and several outputs on either exit. Its lowered slots and operations undergo the same specialization, control-flow checking and loan checks as handwritten Core. See [physical frame procedures](../../surface/spec/SPEC.md#physical-frame-procedures) for a success/failure example.

The Core declaration owns the physical parameters, visibility, symbol and exits. The body can read words and views. `return expression;` initializes the fresh word on success. `return;` takes the refusal exit with the result vacant. A body marked `surface -> place {` instead returns into a writable word already live at entry. That word receives its new value on success and keeps its original value on refusal. Other incoming scalar parameters are copied into the Surface function's bindings. The implicit `Word` domain covers the unsigned 64-bit carrier. Complete Surface packages can declare additional nominal types and shared call contracts. Both body forms enter the normal Core checker, optimizer and native emitter. A Surface expression may call another value-returning procedure declared in the same file. The callee may appear later or be private. A refused call follows the caller's failure exit. Word arguments are evaluated into value temporaries, while borrowed reads retain their view and extent. The checker resolves only the referenced signatures. Calls involving multiple incoming views or other exit layouts continue to use their supported shared interfaces or authored Core bodies.

Logical signatures retain the input modes and ordered results for both
exits alongside the physical frame. An imported call uses the declaring
module's signature, including the order of a returned taken input among
the results. Specialization substitutes the concrete types and the
caller's places for formal loan origins. The lowered call passes all
physical places in frame order. Core checks each actual's type and
authority, the two exit contexts and any live loans at the call.
[Surface call form](../../surface/spec/SPEC.md#resolved-frame-calls)

Surface lowers a scoped refusal handler to ordinary branches in this
graph. It reassembles records opened after registration before entering
the handler. The handler's fallthrough and its propagated refusals target
the enclosing continuation. Core checks ownership and loans at these
joins, including the state of outputs written before refusal.
[Scoped handler](../../surface/spec/SPEC.md#framed-refusal-cleanup)

Surface storage-property reads resolve after Core type admission. The receiver selects the existing length or capacity operation, including the sparse store's live count and the extent of an exclusive child. A nominal record reads its declared field with the ordinary visibility and copy requirements.

An ordinary call binds its operands to the callee’s named formals in declaration order. The caller can supply explicit operands, including reordered locations or projected byte windows. Omitting the operand list selects the first caller formals. A `val` word initializes a private binding, so mutations are local and the caller retains its original word on both exits. A call also passes the declared grants and returns their resulting states. Nested calls and joined workers follow the same rules. [Linked calls and FIFO service](../../core/tests/integration/linked_calls/)

Slots occur in the physical order of the `in` list. An exit list declares the live slots at that return; every other slot is vacant. `-` denotes an empty list. `=` reuses the input slot types and capabilities. A slot in an exit must already exist in the frame. Frame and capability expansion precede graph inference.

In typed storage, a marked word input retains its entry value on both ordinary exits. Its body works on a local copy under the rules in [VC-007](#vc-007).

`jump` transfers to a label. `branch yes no` is an external choice, unlike a word comparison. A primitive without a suffix continues to the next instruction. `else no` uses fallthrough for success and a label for failure. `-> yes no` explicitly names both. The final instruction requires an explicit successor or return.

The checker infers contexts at instructions from signatures and incoming edges. Ordinary incoming contexts must agree exactly. Missing possible outcome edges, unreachable instructions, wrong input contexts or mismatched returns are rejected. An operation whose inferred rule permits both outcomes needs an explicit `else` or `->`, even if the author expects only one at runtime.

## Operations and outcome edges

<a id="vc-003"></a>
### VC-003 - Every outcome has a contract

Surface S-OUTCOME-014 permits one explicit return instead of a block after a
Source match-arm arrow. The frontend preserves the same one-statement arm,
logical scope/depth and authored return site, then uses existing type, return and
ownership checks and lowering. An empty return retains ordinary refusal and
output-publication semantics. Core continues admitting the same call/outcome and
selected cleanup graph; no Core instruction, frame grammar, ABI or provider grant
changes. Finite scalar and owner-transfer composition gates pass at `0999ace92`
with tools `e6ffd9486`; no general frontend/native correspondence is established.
[Surface arm rule](../../surface/spec/SPEC.md#s-outcome-014).

Surface S-OUTCOME-015 separately normalizes a complete `return match` statement
into the same match and ordinary per-arm returns. Mandatory arm and outer
semicolons, distinct derived arrow sites, original marker provenance and normal
logical arm depth are frontend obligations. Existing exact return/effect/custody
checks, single scrutinee evaluation, selected-expression traps and output
publication remain unchanged. Core needs no instruction, representation, frame
syntax, ABI, grant or theorem extension. Finite Source qualification does not
establish general frontend/native correspondence or admit a new owning profile.
[Surface returned-match rule](../../surface/spec/SPEC.md#s-outcome-015).

Surface S-OUTCOME-016 separately adds a known-context scalar match value.
The frontend checks an exact numeric-domain/Bool result and scalar-payload
outcome, checks every arm in its payload scope, evaluates one scrutinee and only
the selected dynamic arm, and lowers through an initially vacant word result
place written on that arm. No default domain value is invented; selected traps
refuse before publication. Conservative bounds are restored across the join.
Existing checked dispatch, guards, moves, labels and jumps suffice; Core needs
no instruction, frame syntax, representation, ABI, grant or theorem extension.
Initial resource/owner/private-carrier contexts remain excluded except for
the preserved duty-free helpers in S-OUTCOME-017 and bounded unchanged-duty
expression sites in S-OUTCOME-018 and the already-admitted ordinary-list
extension in S-OUTCOME-019. Host/view/text and task
contexts remain excluded. S-INFER-003 separately permits the pure scalar-payload Result slice
inside numeric templates, with unchanged exact scalar result and template
signatures. Other template outcomes remain excluded. This is not a general
custody-neutral or native refinement proof. [Surface scalar match rule](../../surface/spec/SPEC.md#s-outcome-016).
S-OUTCOME-021 separately extends ordinary resource-free word joins to checked
copyable record results/payloads; existing resource-site certificates stay scalar.

Surface [S-OUTCOME-017](../../surface/spec/SPEC.md#s-outcome-017) records the
whole ordinary pure scalar helper cohort inside an admitted resource graph.
S-OUTCOME-018 supersedes its function-only eligibility mechanism with exact
expression-site proof while preserving this cohort and its original pins.
Its scalar value parameters/result and complete scalar/Result Source closure
carry no resource/provider/effect authority. The mandatory resource checker
derives the certificate from checked functions, then validates empty incoming,
post-scrutinee and per-arm duty states with exact arm-local payload metadata.
Typed closed generated instances also receive that walk. Raw untyped metadata
and resource-empty mapping-only environments do not authorize the expression.

Owner-type/private-carrier maps may describe ordinary resource and acquisition
representations; their presence is not proof that a helper touches an owner.
Shared physical storage grants no Source nominal equivalence. Actual producer
input/exit/output plans and designated finalizers remain authoritative. The
owning caller uses its existing call/refusal cleanup boundary; the helper reuses
ordinary scalar dispatch, guards, moves and jumps. No owner state is joined by
the scalar emitter by this original helper profile. Direct owning-caller sites
require S-OUTCOME-018; no owning return ABI, grant, instruction or theorem is added.

At implementation/tools `8f85ea5ea`, the all-five build exits 0 in 78.670562 seconds and the explicit unchecked/mapping-only Lean check exits 0 in 0.969260 seconds. Two original 63-method focused attempts fail at provider control admission: first the input formal, then a missing refusal word. The exact additive correction at `a212f2181` uses the actual `x` formal and `Result[Tiny,Tiny]` singleton refusal contract; corrected 63 methods exit 0 (2.350 unittest / 2.473971 supervised seconds). At runtime source `a1211442e` with these tools and frozen packet `444a77a2c`, all 47 commands exit 0, with 8 Reference and 16 native observations over two independent success/trap histories, both call modes and O0/O2. Eight owned executables retire 125536 logical / 131072 allocated bytes. Separate Source/API and actual Core composition at `4f604408c` with the same tools passes one method (exit 0 / 0.232 unittest seconds): a scalar_join[T] closes one exact Tiny instance from the result context inside the owning caller, and both emitted Core call modes admit. This is no additional Reference/native generic-runtime qualification. The completed 2946-test full regression remains at earlier source `5b8a7974d` / tools `e0d146031`; it is not a fresh full-suite pass after this resource-composition change.
Finite observations include no physical C finalizer event trace, general native
refinement or performance/whole-agent gain.
[Qualification](../../surface/tests/resources/independent-scalar-match/QUALIFIED.md).

Surface [S-OUTCOME-018](../../surface/spec/SPEC.md#s-outcome-018) records the
zero/one-duty pure scalar match cohort in an otherwise resource-producing caller.
S-OUTCOME-019 extends the same exact proof to already-admitted ordinary lists.
The caller has value-only scalar/Result contracts without owning inputs/results.
The checker derives exact function/site certificates from all typed subtree
nodes, arms and nested matches, resolves actual procedure callees and validates
their complete pure Source scalar/Result closure. The caller's unrelated
resource operations remain separately checked. Owner references, propagation
and provider/view/host/task authority receive no subtree permission.

For that original cohort, zero or one local ordinary finalizable duty MUST remain exactly unchanged
across the scrutinee and every arm. Ordered Source equality preserves duty and
nominal identities, retained/policy facts and operand identity. Nonempty scoped,
retained, pending, temporary and product/envelope states remain excluded.
Multiple-duty lists require the separate S-OUTCOME-019 permission below. Actual producer physical exit masks and nominal/finalizer origins
are still required; Source equality is not physical carrier equivalence.

The common scalar lowering snapshots, compares and restores the three cleanup
fields around each evaluation/arm/join, restores common bounds per arm and joins
conservatively. It keeps generated instructions, fresh storage and refusal-use
facts. Selected traps take the caller's current cleanup edge; post-settlement
traps must not finalize a consumed owner. This adds no Core instruction,
owner-return ABI, provider grant or formal theorem. The same site machinery
admits the preserved S-OUTCOME-017 helpers and checked closed instances.

The first build at `c28579b95` exits 1 in 20.925957 seconds on Lean record-update layout; that original receipt remains. The formatting-only correction/tools `1c4b5de7b` builds all five tools with exit 0 in 84.188957 seconds. At source `5d6f0ef61` with these tools, 84 focused methods exit 0 (9.317 unittest / 9.496155 supervised seconds); the explicit unchecked/mapping-only Lean check exits 0 in 0.919890 seconds. At runtime source `ced3c9b11` with the same tools and frozen packet `79c769a22`, all 91 commands exit 0, with 16 Reference observations (8 true / 8 false), 32 native observations (16 true / 16 false), 8 treatment/context/call-mode cells and 16 owned executables retired and absent (250880 logical / 262144 allocated bytes). The same two literal input recipes are exercised in two Source cleanup contexts: four contextual cases, not four unrelated input discoveries. Both call modes and O0/O2 are covered. The earlier completed 2946-test full regression remains at source `5b8a7974d` / tools `e0d146031`; it is not a fresh full pass after this change or the later Core integration.
Reference publication/held0 and native publication/sentinel/canary checks are
finite; the pure provider has no physical C lifecycle observer. No finalizer
event-count/order, general native refinement, performance or whole-agent claim
follows. [Qualification](../../surface/tests/resources/unchanged-scalar-match/QUALIFIED.md).

Surface [S-OUTCOME-019](../../surface/spec/SPEC.md#s-outcome-019) removes only
the scalar match's additional zero/one count fence. Every duty in the complete
already-admitted ordered list must be an ordinary locally acquired finalizable
resource, without retained/scoped/pending/temporary/product/envelope permission
from S019 alone. S-OUTCOME-020 separately composes existing checked failure scopes.
The actual surrounding owner limits, LIFO and call rules remain unchanged,
including the prior count-four adoption. This is not unbounded acquisition.

The existing typed site-purity certificate and full pure Source callee closure
exclude resource operations from the subtree. The mandatory checker compares
exact ordered Source state before/after the scrutinee and every arm; the common
emitter retains complete cleanup-map/list/continuation compatibility and bounds
restoration. Core still checks actual concrete frames, nominal producer origins
and both exits. No Core instruction, emitter change, owner ABI, foreign grant or
formal theorem is added. Settled owners must not reappear in trap cleanup.

The eight-file packet at `11702a171` passes its 16-status old-tools baseline. Implementation/tools `7cc997c4c` passes the all-five build and explicit unchecked/mapping-only rejection. The corrected 94-method focused run at `20445bb86` exits 0 after recognizing the earlier count-four adoption; its original failed expectation remains preserved. At source `e51c7eb42` / tools `7cc997c4c`, the runtime exits 0 with 132 commands: 131 admissions/executions and one required missing-foreign-grant refusal. Across the same eight contextual histories, both treatments and call modes produce 32 Reference and 64 native observations at O0/O2. Complete frozen values, trap raw sentinels, ordered close events, finalization counts and live arrays agree. All eight owned ELFs are retired and absent. Two earlier receiver failures remain separate: a module-wide API query against a selected-entry literal, then duplicate private generated variants when importing independently emitted modules together. Receiver-only fixes query each exact entry and export each independently admitted module without rewriting generated code or output oracles. The earlier 2964-method full pass at source `f456bc5b3` / tools `99d3ae6a1` predates this feature, lazy header collection and the later Core integration; it is not a fresh full pass for ordinary duty-list matches.
The exact stack-four callbacks can observe physical file closure when actually
run; their reuse does not itself qualify this extension or strengthen older
publication-only evidence. [Qualification](../../surface/tests/resources/ordinary-duty-matches/QUALIFIED.md) preserves the
separate native boundary, historical row adoption and earlier count correction.

Surface [S-OUTCOME-020](../../surface/spec/SPEC.md#s-outcome-020) separately
admits existing checked `keep`/`replace` duties at the same pure scalar sites.
The complete Source failure-scope profile validates the enclosing graph first;
its uniform per-function policies, private resources, error/terminal contracts
and actual acquisition/count/loop/pattern limits remain. The successor does not
infer a policy or alter mixed-policy, pending, retained, temporary, product,
owner-input/output or transfer permission.

Exact ordered Source equality includes policy identity. The pure subtree and
actual pure callee closure cannot perform resource/provider/scope/propagation
operations. Existing emitter snapshots compare and restore all cleanup scopes,
parent links and failure continuations around the scrutinee, every arm and join.
Core still checks concrete frames, producer/finalizer origins and both exits.
No instruction, emitter, owner ABI, provider grant or theorem changes.

Ordinary `Err` settlement uses guarded policy-sensitive terminal calls: keep
retains the primary error and replace selects the last failing finalizer in
reverse acquisition order. Already-selected guard traps use the existing raw
cleanup chain, ignore returned raw payload domains and remain traps with no
caller publication. A terminal's consumed owner cannot be resurrected by a
payload guard, and a post-settlement trap cannot finalize it again. These are
existing distinct paths; a pure expression join grants no conversion between them.

The frozen packet at `40490188b` passes all 16 expected pre-change statuses. Compiler/tools `fd1922a73` passes the all-five build; 129 focused/profile tests and unchecked controls exit 0 at `ddf03372e`. Runtime source `4adfe177f` / tools `fd1922a73` exits 0 with 242 expected commands: 241 successes and one required missing-grant refusal. Across twelve frozen contexts, both treatments and call modes yield 48 Reference / 96 native observations at O0/O2, with 40 checked source maps. Complete values, raw trap sentinels, actual file-finalization order/counts and live flags match. All eight owned ELFs are retired and absent. Receiver preparation/source-map corrections remain separate from compiler behavior; frozen expectations and provider bytes are unchanged. See the qualification guide for exact pins and original receipts.

The earlier 2,964-method full at source `f456bc5b3` / tools `99d3ae6a1` predates this successor and retains its original scope. No fresh full pass is claimed here.

The [twelve-case packet](../../surface/tests/resources/scoped-duty-matches/CASES.json)
and [qualification](../../surface/tests/resources/scoped-duty-matches/QUALIFIED.md) retain exact ordinary-error, malformed
payload, raw-trap and physical observer boundaries. Previous S018/S019 cohorts
and named adoptions retain their own pins; no broader native refinement,
resource protocol, performance or whole-agent result follows.

Surface [S-OUTCOME-021](../../surface/spec/SPEC.md#s-outcome-021) admits
known exact copyable record match results and scalar/record outcome payloads
only when Source resources, owner mappings and private carriers are absent.
S-OUTCOME-022 may derive that same exact result context from ground arms; all
S021 shape and layout requirements remain unchanged.
The checked record-width table must contain a positive width at most256 words,
and the type must have no physical owning carrier. Outcome-valued results need
the separate S-OUTCOME-023 shape permission. S024 separately permits only a
certified record result beside at most one ordinary policy-free local owner.
S025 separately permits a copyable outcome result at the same bounded certified
site. S026 separately preserves already-admitted ordered policy-free duties
within the actual caller limit; other resource-graph profiles stay excluded.
Original S021 pins remain.

The frontend allocates all result words fresh, checks exact operand arities,
recursively guards the selected complete record and assigns every lane before
continuation. Existing snapshots preserve record payloads and overlapping
sources. Static arm checking, nominality, scope, selected evaluation, cleanup
state and conservative bounds remain. Core admission verifies ordinary word
initialization and flow; no new variant, instruction, ABI, grant or theorem is
introduced by this Source join.

Existing provider-free flat record native ABI admission is unchanged. Existing
provider-bound and unsupported compound-entry gates also remain. A Source
record expression neither disables an admitted export nor grants unsupported
transport. The [correction](../../surface/tests/record-match-value/ADOPTION-CORRECTION.json)
preserves the original mistaken blanket refusal expectation separately.
The [qualification](../../surface/tests/record-match-value/QUALIFIED.md) separates actual Core admission,
reference values and native callback/publication observations. Actual Core, 132 focused tests, full regression and 48 Reference / 96 native observations qualify the selected closed-record profile at their recorded pins. Exact effect traces, trap sentinel, snapshots and 24 maps match; existing ABI gates remain.
No broader resource, native refinement or performance claim follows.

Surface [S-OUTCOME-022](../../surface/spec/SPEC.md#s-outcome-022) separately
selects an exact match result type when the existing context cell is ungrounded.
After one scrutinee check, a bounded arm-root scan reads actual ground local or
payload types, explicit record/domain constructors, non-template helper result
signatures and builtin Bool literals. S-INFER-007 adds lookup of checked
fixed-Bool predicate metadata without requesting an instance. Payload names
shadow outer names in their
actual arm. Numeric literals, recursive speculation, generic requests and later
uses cannot supply a nominal default. Ground conflicts refuse S_TYPE; absence
refuses S_INFERENCE. Every arm then passes ordinary checking once against the
chosen exact type, independent of arm order.

The existing known-context path, scalar/record layouts, fresh join words, guards,
full cleanup state and resource purity/custody checks remain. Lookup of a helper
result grants no effect or host authority. Source inference does not change
Core instructions, checked frames, initialization, call ABI, native record
admission or provider grants. Existing provider-free flat record exports and
actual provider-bound/unsupported compound gates retain their prior behavior.

The [qualification](../../surface/tests/match-result-inference/QUALIFIED.md) preserves the exact old record
annotation-only cohort and separates the new scalar/Bool/order probes. The corrected baseline, all-five build, 136 focused methods and unchecked controls pass at their exact pins. The runtime passes 514 expected commands, 104 Reference / 208 native observations and 52 maps over 26 contextual histories; all 80 owned ELFs are retired.
Earlier runtime/full results keep their own pins; no native refinement theorem,
performance or whole-agent result follows from this annotation inference.

Surface [S-OUTCOME-023](../../surface/spec/SPEC.md#s-outcome-023) adds closed
copyable Result/named-outcome match results only in resource/owner/private-carrier-
free graphs. S025 separately extends only its internally certified one-owner
policy-free site. Existing scalar/validated-record payload fields remain; each result
alternative is checked before computing its tagged width 1..256. Nested outcome
payloads and physical owner carriers receive no permission. Known context or the
existing exact S022 anchor may provide the result type; bare tags cannot.

The frontend shares one result predicate across elaboration, aggregate emission
and guarding. It uses the existing full vacant word-vector join, exact arities,
canonical tagged constructors and active-alternative recursive guard. Active
fields retain nominal contracts; inactive zero padding is checked independently.
All arms are statically checked, one dynamic arm executes, snapshots retain all
words and traps publish no caller outputs. Core still admits the same concrete
word initialization, moves, calls and control flow. No instruction, owner ABI,
provider grant or theorem changes.

Existing provider-free flat record-bearing producers can expose the full tag/
payload/padding vector under their admitted ABI. Scalar wrapper totals alone
cannot establish canonical inactive words. The [qualification](../../surface/tests/outcome-match-value/QUALIFIED.md)
separates pre-change control observations from expression-candidate results and
pointer exports from the unrun value-root route. The corrected baseline, all-five build, 164 focused methods and corrected raw checks pass at their exact pins. The 92-command runtime passes 32 Reference / 64 native pointer observations, 16 maps and all 16 owned ELF retirements over eight manual histories. Full regression passes 2,981 methods with zero failures, errors or skips. Generated value-root behavior remains unrun.
All prior native gates, resource certificates and S022 inference semantics stay;
no native refinement or performance/whole-agent claim follows.

Surface [S-OUTCOME-024](../../surface/spec/SPEC.md#s-outcome-024) separates a
structural finite copyable record shape from mandatory checked resource-site
authority. A record result may preserve at most one ordinary policy-free local
owner in its original cohort; S026 separately extends only eligible ordered
duties. Scalar caller/scrutinee/helper boundaries and the default numeric-template
pure closure remain. Every typed node and projected base is checked, exact
ordered custody stays unchanged, and raw/mapping-only metadata is insufficient.

Core reuses the same concrete frames, calls, word-vector guards and complete
cleanup state. Actual producer masks and Source nominal/finalizer origins retain
authority; a shared carrier establishes no nominal equivalence. Existing scalar
multi-owner/policy admission is unchanged. S025 separately adds only a copyable
outcome result under the same one-owner policy-free certificate. Scoped record
and outcome outside S027, multiple-owner compound joins beyond S026 and other ownership-
profile expansions remain excluded. No instruction, ABI, grant
or theorem changes. [Qualification](../../surface/tests/resources/record-match-sites/QUALIFIED.md) separates modeled
outputs from actual file closure/liveness. The old-gate baseline, all-five build, corrected 15-method targeted run and all 72 integration commands pass at their exact pins. The four frozen contexts have 16 Reference / 32 native observations and eight maps; actual cleanup and all eight ELF retirements pass. Original fixture/environment setup failures remain preserved. Full/archive refresh is deferred.

Surface [S-OUTCOME-025](../../surface/spec/SPEC.md#s-outcome-025) extends only
the S024 certified result shape to a closed copyable Result or named outcome,
with scalar/validated scalar-leaf record fields and checked tagged width1..256.
At most one ordinary policy-free local finalizable owner may remain in the
original cohort; S026 separately preserves eligible ordered duties. Scalar
scrutinee payloads, caller/helper pure closure, every-node/field-base certificate,
exact ordered custody and actual nominal/finalizer/producer mappings remain.
Nested outcomes, physical/private owning carriers, policies outside S027, pending/retained/
operand/product/incoming-owner and multiple-owner compound joins beyond S026
gain no grant.
The old S023 keep-scope refusal is not adopted by S025; S027 separately adopts
only its exact named actor while preserving its original history.

Core reuses existing complete fresh word vectors, exact arities, recursive active
field guards, independent inactive padding, snapshots and cleanup maps. Ordinary
Err0 remains data, selected traps publish no caller output, and settled owners
cannot be finalized again. The [qualification](../../surface/tests/resources/outcome-match-sites/QUALIFIED.md) separates
Reference state from actual file close count/liveness. Its scalar wrapper does
not expose internal outcome words or certify padding by observation. No Core
instruction, parser form, ABI, provider/effect authority or theorem changes.

Surface [S-OUTCOME-026](../../surface/spec/SPEC.md#s-outcome-026) removes only
the additional one-live-duty fence at existing certified record/outcome sites.
The actual caller owner limit, every-duty ordinary local finalizable eligibility,
no-policy gate outside S027, complete ordered sameState and newest-first
consumption remain.
Scalar scrutinee/caller/helper profiles, typed-site certificate, result shapes,
actual producer maps and exact nominal/finalizer origins retain their authority.
An owner settled before the join is absent from subsequent live cleanup.

Core reuses existing ordered cleanup state, fresh word vectors, guards and
snapshots; Model, IR, lowerer and native ABI need no new mechanism. Policy
outside S027,
pending/retained/operand/product/incoming-owner and raw metadata exclusions stay.
The [qualification](../../surface/tests/resources/ordered-compound-sites/QUALIFIED.md) separates actual callback/liveness
from modeled custody and Source/map/score evidence for the join. A final LIFO
trace alone does not establish join timing, and its three shape/depth actor pairs
are not a full crossproduct. Only the two named former owner-count refusals are
adopted without rewriting their histories. No Core instruction, grant, ABI,
provider/effect permission, theorem or performance result is added.

Surface [S-OUTCOME-027](../../surface/spec/SPEC.md#s-outcome-027) carries the
existing successful standalone marked FailureScopes profile through Frontend,
Pipeline and Ownership, defaulting to no compound-policy permission elsewhere.
Its original cohort excludes module/count/loop flags; S028 separately extends
only modular scopes while retaining count/loop denial. S029 separately permits
only an exact standalone outer count body. This provenance
is trusted internal data, not an unforgeable certificate or native theorem;
per-function/site/type/purity, ordinary-duty, nominal/finalizer, producer-map,
owner-limit and complete ordered-state checks remain the actual site authority.
Direct/package routes receive no incidental scalar-scope or policy expansion.

Existing full cleanup-state snapshots, guarded ordinary error/terminal calls,
keep/replace ordering, raw-trap cleanup and fresh vectors retain their semantics.
A malformed ordinary terminal payload traps even under keep; an already trapped
cleanup does not acquire new ignored-payload guards. Consumed duties cannot be
finalized again. Lexical policy/error/resource restrictions and all pending,
retained, operand, carrier, module profiles beyond S028, count/loop outside
S029 and helper exclusions remain.
No Model, lowerer, Core instruction, ABI, provider schema or theorem changes.
The [qualification](../../surface/tests/resources/compound-failure-scopes/QUALIFIED.md) preserves the two exact old keep actors
and separates finite actual finalization/liveness from modeled custody and
unobserved internal padding. No performance or whole-agent result is added.

Surface [S-OUTCOME-028](../../surface/spec/SPEC.md#s-outcome-028) drops only
the module-scope route exclusion from S027. The same original successfully
admitted marked graph Profile, default denial elsewhere and false count/loop
flags remain. This metadata is trusted internal provenance, not an unforgeable
certificate; exact checked site/purity/duty/state, nominal/finalizer/producer
origins and actual caller bounds remain the authority.

Canonical worker resource/finalizer identities survive linking independently
of a root same-named Bool helper or shared physical carrier. Closed scalar
wrapper APIs do not expose private owners, finalizers or aggregate types.
The existing linked function and complete cleanup stack retain guarded ordinary
errors, keep/replace precedence, raw traps, snapshots and graph freshness.
Direct/package/default and modular count/loop compound routes gain no admission;
S029 separately qualifies only its exact standalone count body. Public owning
ABI remains unchanged. A separate lowerer constructor-identity fix
restores qualified ordinary Err cleanup for already-admitted modular controls
before the Check-only permission extension. Model, Core instructions, grammar,
native ABI, provider dependencies and theorem boundaries remain unchanged. The separate
[qualification](../../surface/tests/resources/modular-compound-scopes/QUALIFIED.md) distinguishes eight inherited literals
from fresh modular observations and excludes scalar-padding proof or performance
claims. Earlier standalone S027 evidence keeps its original pins.

Surface [S-OUTCOME-029](../../surface/spec/SPEC.md#s-outcome-029) combines
trusted admitted standalone marked count provenance with a separate local fact
true only inside an outermost count BODY. Global usesCount alone grants no loop
authority. Both headers, nested loop bodies, unrelated while bodies and sites outside/after the
outermost count remain excluded. A sibling statement after an inner loop retains
its enclosing outer-count-body context; this is structural, not a mutable runtime
flag. Existing iterationBody acquisition meaning is unchanged,
as are default denial, scalar caller/helper profiles, typed-site authority,
ordinary duties, exact origins/masks, owner limits and ordered loop-edge custody.

Core reuses existing count control flow, vectors, complete cleanup state and
keep/replace/raw-trap behavior. No Model, lowerer, Core instruction, Profile
schema, grammar, ABI or provider grant changes. The old modular empty-count/
post-outermost-count refusal remains unchanged. The [qualification](../../surface/tests/resources/count-compound-scopes/QUALIFIED.md)
preserves the first endpoint fixture failure and two additive Count conversions,
separating static route controls, sixteen manual runtime histories, actual
callback/liveness and modeled custody. Scalar totals do not expose all inactive
padding; terminal-tail planning supplies no new counted-compound theorem or
required rewrite. Earlier module/standalone receipts retain their original pins.

Surface [S-OUTCOME-030](../../surface/spec/SPEC.md#s-outcome-030) lets the
resource-site purity caller supply existing admitted scalar/Result, copyable
record and closed copyable outcome value shapes for reached helper results and
checked intermediates only. Helper parameters remain scalar except for the
separate S031 closed-value opt-in; ordinary bodies,
effects/annotations and complete transitive external/provider exclusions remain.
Exact nominal/custody/type/shape/site checks grant no visibility or owner authority.

The shared checker's default remains scalar/scalar-payload Result for numeric
templates and public schemes. A genuine admitted TypeEnv/functions receiver must
both reject real aggregate helpers under that default and admit scalar controls;
it does not itself instantiate templates or execute native workers. The separate
caller-with-own-expression-match fence changes only through S032's private
closed headers; public/native entry gates are unchanged.
Existing complete return slots, guards, snapshots, cleanup and call transport
suffice. No Model, lowerer, Core instruction, schema, ABI or provider changes.
The [qualification](../../surface/tests/resources/pure-aggregate-helpers/QUALIFIED.md) separates sixteen literal histories,
actual callbacks/maps, scalar projections, default-purity checks and the corrected
stronger lexical effect fence. Prior full evidence keeps its own pins; no speed,
size, token or native theorem result follows.

Surface [S-OUTCOME-031](../../surface/spec/SPEC.md#s-outcome-031) independently
opts existing resource-site helper parameters into current closed copyable value
shapes. The shared checker's omitted parameter predicate stays exactly scalar,
even when S030 supplies a broader result/local-value predicate. Numeric/public
scheme defaults and diagnostic behavior remain; ordinary bodies, effects,
annotations and transitive external/provider rejection are unchanged.

The opt-in checks every actual declaration parameter is value mode, including
records not rejected by earlier elaboration. Named non-value higher refusals
remain distinct from this new mode guard. Existing composite snapshots, repeated
actual copying and whole-value reassignment retain caller independence without
borrow/owner/alias authority. S032 separately admits only private closed
whole-body-pure expression-match callers; public/native ABI gates stay unchanged.
No new Model, lowerer, Core instruction, schema,
grammar, ABI, provider grant or phase follows. The [qualification](../../surface/tests/resources/copyable-helper-parameters/QUALIFIED.md)
separates sixteen literal histories, exact conditional S030 adoption, independent
parameter defaults and genuine parsed-mode control. Older S030 default checks
keep their own scope, and no performance or theorem result is added.

Surface [S-OUTCOME-032](../../surface/spec/SPEC.md#s-outcome-032) admits only
private value-mode caller headers drawn from scalar/scalar-payload Result,
validated record or named copyable outcome. A Result-record caller header stays
excluded. Newly admitted non-scalar headers self-seed into the existing entire-
body/transitive closed-value purity traversal, including unused functions. Old
scalar resource callers are not self-seeded or narrowed. Actual Source/package
public authority survives linking, rather than being inferred from worker names
or omitted pub text.

Existing typed-site/custody/origin/mask/budget checks, private vector calls,
complete fresh joins, snapshots and guards remain. The expression scrutinee
profile changes only through S033's validated record fields; this caller rule
does not itself admit record payloads there or new public/
owner/generic/default/scope authority. Existing return-match statements already
cover the controls; candidates additionally retain a local joined snapshot across
whole-value overwrite before returning it. No Model, lowerer, Core instruction,
ABI, grammar or schema changes. The [qualification](../../surface/tests/resources/private-match-callers/QUALIFIED.md)
separates sixteen literals, whole-body/visibility refusal pairs and two exact
conditional historical adoptions. No padding/native theorem or speed/size/token
claim follows; earlier full/native evidence keeps its original pins.

Surface [S-OUTCOME-033](../../surface/spec/SPEC.md#s-outcome-033) aligns the
resource ownership payload check with the shared scalar/validated-record field
predicate already used by expression checking and aggregate emission. Real
resource graphs may consume closed record payloads under existing exact site/
purity/duty authority; mapping-only environments remain denied. Exact logical
arity, nominal identity, positive bounded scalar-leaf record layout and no
owner/private-carrier/nested-outcome conditions remain.

The existing full scrutinee guards, fresh payload snapshots, selected execution,
private calls and cleanup suffice. There is no result-shape widening, lowerer,
Core IR, ABI, schema, public owner, provider, default numeric or scope authority
change. S032 Result-record caller headers remain excluded. The [qualification](../../surface/tests/resources/record-payload-consumers/QUALIFIED.md)
separates sixteen new statement/expression consumer histories, actual B/A callback
liveness and modeled custody; scalar scores do not certify complete padding or
call counts. No old refusal is adopted. Stronger lexical task-effect fences and
all owner/nominal/metadata boundaries retain their own causes, with no native
theorem or performance claim.

Surface S-MODULE-012 may link private module-local owning alternatives behind
a closed value API. It reuses the existing checked formal masks, typed variants,
call continuations and explicit settlement. Source qualification and finalizer
selection remain frontend obligations. The extension adds no Core instruction,
public owning transport, foreign grant, ABI change or native-refinement proof.
Its [finite module qualification](../../surface/tests/modules/private-owning-variants/QUALIFIED.json)
retains independent Source privacy/custody checks and separate Reference/native
observations; it does not strengthen Core's existing proof/native boundary.

Surface S-MODULE-013 separately exposes bounded Source-only public owning
contracts. Source owner-origin checks follow named outcome payloads, while Core
continues to admit the same exact formal masks, calls, variant storage and
explicit settlement. Public Source schemas confer no native owning ABI or
provider grant. Incoming owning-sum helpers require the separate private
S-MODULE-015 profile or its public Source-only S-MODULE-016 counterpart. Direct returned
carriers and eligible aliases use S-MODULE-014. This extends the
frontend's admission and visibility checks; it changes no Core instruction,
ordinary execution rule, C transport or proof boundary.

Logical Surface ordinary-input requests additionally require Core's existing
verified readonly scalar permission after concrete type resolution. The request
is an admission obligation, never its own evidence. The check includes direct
operations, transitive callees and trusted linked-worker permissions on both
ordinary exits. Abstract requests trigger ordinary concrete-root visits even
when the method table is empty. Explicit Core procedures carry no new request by default; their
writeback semantics and native ABI remain unchanged. Compiled images preserve
the required positions and reject older images lacking the mandatory field.
The conservative effect rule can refuse identity writes and restoration; it is
not a complete semantic noninterference decision procedure or a native theorem.

The Source header overlay in Surface [S-FRAME-001](../../surface/spec/SPEC.md#physical-frame-procedures)
may resolve omitted private word-input types through a local acyclic private
call component. Explicit header/default contracts and typed physical caller
places ground cells; direct private calls connect exact declaration/parameter
cells. Eligible typed intermediate headers also participate and can anchor the
chain. Unresolved cells, exact conflicts, ambiguous selected names and directed
cycles refuse. New private edges require all participating formal annotations
to be absent or exactly `word`; non-word/owning frames retain fully annotated
ordinary admission. No-hole files bypass this inference prepass, and unrelated
valid typed generic/inline/signature-backed declarations keep their path.

Supported logical edges are bare parenthesized call statements with direct
formal actuals and optional propagation. Existing mode markers are parsed;
normal call binding checks them. This is not permission for arbitrary call
expressions, `invoke`, nested calls, imported/foreign graphs or inferred modes,
results, exits, effects, generics or owners. Lexical candidate discovery is
followed by actual supported-statement parsing, not a formal name-resolution
proof. Adjacency worklists are O(V + E) after discovery, with source-sized
worklists and no new hard cap or measured compile-time claim.

Both cached header passes receive the same solved per-line overlay and original
source sites. Core receives ordinary concrete declarations and checks original
modes, custody, readonly obligations and both exit masks. No Core type,
instruction, ABI, implicit copy, provider grant or admission exemption is added.
The original call-free cohort retains its own historical evidence.

The packet frozen at `ecefa8fe3` meets eight expected baseline statuses using tools `68d06c8a2`. At implementation/tools `99d3ae6a1`, all five tools build with exit 0 in 75.679958 seconds, and 91 focused methods exit 0 in 11.970 unittest seconds. Each explicit, defaulted and inferred lane passes six commands, 24 Reference and 48 native observations over the same eight input recipes, with O0/O2 and retired executables. At each optimization level, the complete ELFs are byte-identical across the three lanes. Eleven cache steps match seven admissions and four intended refusals; logical-call, frame/generic/loan and package integrations also exit 0. Lazy collection at `35157a9c4` separately passes its build, 91 focused methods and the same runtime/cache/integration matrix. The merged Core update at `9289fd876` separately passes its build, 91 focused methods, that matrix and the native-link parser/consumer checks. Repeated phases and accessors are not additional independent input histories. Native accessors expose helper refusal through a status word with full partial-write values; this is not a direct native helper-refusal ABI qualification. The qualification guide retains original setup, incomplete-budget and preparation failures separately. A completed full at source `f456bc5b3` / tools `99d3ae6a1` passes 2,964 methods with zero failures, errors or skips: actual test and supervisor exits 0, 659.158 unittest / 664.603387 supervised seconds, and 8,892 durable start/success/stop events. This run precedes lazy collection `35157a9c4` and Core merge `9289fd876`; no fresh full at either followup is claimed. Original failed and incomplete attempts remain unchanged.
Helper refusal status and partial marker/width writes are separate observable
values; three accessor runs do not constitute three new input recipes.
[Private-call qualification](../../surface/tests/inference/private-call-graph/QUALIFIED.md) is finite and supplies no
native theorem or whole-agent, token, speed or binary-size claim.

Surface S-MODULE-014 additionally admits a bounded authored helper that directly
returns an existing checked stored owning outcome. One ordinary consumed input
and one success-only nominal result use the existing frame/call/variant rules.
Scalar actuals, consumed refusal, selected payload guards and exact finalizers
remain frontend obligations. This adds no Core instruction, carrier layout,
foreign grant, native owning ABI or proof claim. Existing package behavior is
separately recorded; standalone eligibility is not general return synthesis. A
zero-binding Source alias to an immediate public explicit provider copies this
exact contract and lowers to the same direct returned call. Its eligibility is
a frontend rule; Core instructions, masks, carrier layout, grants and ABI remain
unchanged. General owning alias chains and bound arguments are not admitted.

Surface S-MODULE-015 additionally admits a private authored helper taking one
exact stored named owning sum. Every alternative has one ordinary finalized
owner and at most one scalar in this all-owning base profile; S-MODULE-017
separately extends its arm shape. Extras and the result remain scalar contracts
(or a scalar Result output). The frontend requires an existing provider mapping,
explicit take, exact Source nominal identity and original finalizer authority.
Core uses its existing typed call masks, stored variant transfer and destructive
case rules. The carrier is absent from both retained exits after consumption;
selected cleanup and payload refinements remain frontend obligations. This adds
no Core instruction, carrier layout, native ABI, foreign grant or modeled-machine
proof. Source-only helper export stays refused. Finite qualification at
`c1db61819` with tools `7e9e230ad` passes 52 Reference / 104 native observations
over 13 contexts; this does not prove general frontend/native correspondence.
The [Surface rule](../../surface/spec/SPEC.md#s-module-015) defines its limits.

Surface S-MODULE-016 separately publishes the S-MODULE-015 stored-sum policy
through a closed Source-only contract. Root and imported public declarations
retain the same checked provider mapping, exact nominal input, one take carrier,
scalar extras/results and defining-module finalizers. Public schemas and take
metadata grant no native owning entry, provider binding or private-finalizer
call authority. Core admits the same calls, consumed-input exit masks, stored
variant transfers and selected cleanup graph; no instruction, representation,
ABI, grant or modeled-machine proof changes. The focused admission/API suite
passes 71 methods; the separate public gate at `c4e3e97f0` / tools `876cc78d8`
passes 104 Reference / 208 native observations over 13 retained contexts through
two clients. Existing typed Core calls and selected cleanup are unchanged;
this is finite evidence, not general frontend/native correspondence.
The separate normal Source editor/saved-phase gate records stale refusal,
restoration and 40 Reference / 80 native observations at `35f39076e`. It changes
no Core admission, ABI or provider grant and proves no general editor/native
correspondence.
[Surface public-policy rule](../../surface/spec/SPEC.md#s-module-016).

Surface S-MODULE-017 extends the private/public stored-sum consumer profiles
with empty or scalar-only arms while requiring some finalized ordinary owner
alternative overall. Each arm retains at most two fields and one owner. Core's
existing typed variant cases consume the envelope and activate only selected
fields; a no-owner arm provides no resource for cleanup. The frontend retains
exact stored identity, linear envelope transfer, selected payload guards and
conditional finalizer obligations. Entirely scalar outcomes stay copyable.
No Core instruction, case/exit semantics, representation, word ABI, grant or
modeled-machine proof changes. The 20-method focused admission suite passes.
The finite [receiver](../../surface/tests/modules/optional-owning-consumers/check.py)
at `87b71c89c` / tools `67ae26ef9` reports 112 Reference and 224 native observations
across 32 cells, repeating 14 placement/refinement contexts. This does not extend
the modeled-machine/native correspondence boundary. Reference held0 and native
word/sentinel/canary observations do not establish native exact-finalizer/free
counts or OS once-close behavior.
[Surface optional-owner rule](../../surface/spec/SPEC.md#s-module-017).

Surface S-MODULE-018 separately admits an exact private named-envelope formal
return after scalar work. Core uses existing typed moves, consumed input masks,
distinct success-only stored outputs and ordinary call/cleanup continuations.
The frontend checks the private exact nominal, provider mapping and formal
origin; it preserves the public-provider and public-consumer return exclusions.
No Core instruction, representation, native owning ABI, grant or proof changes.
The 23-method focused suite and finite gate at `df50ab3a5` / tools `f3ba2aeab`
pass 36 Reference and 72 native observations across four cells over nine repeated
contexts. Words/sentinels/canaries and held0 do not measure exact native finalizer
counts or helper entry, or prove general frontend/native correspondence.
[Surface private-return rule](../../surface/spec/SPEC.md#s-module-018).

Surface S-MODULE-019 separately composes private direct returned Source calls
under the existing exact stored nominal, formal-origin and one-take contract.
Each checked function retains ordinary custody and outcome validation; existing
acyclicity/call height 12 checks apply to the whole graph. Callee eligibility does
not require a leaf or a particular ending statement. Source visibility and
resolved signatures remain authorities, not unit-path equality alone.
Core uses the same typed calls, consumed inputs, success-only stored outputs and
conditional cleanup; no instruction, graph rule, representation, ABI, grant or
proof changes. The 27-method focused admission suite passes. The finite gate at
`71188affb` / tools `bd7b613d8` passes 64 Reference and 128 native observations
across eight cells and repeated contexts. All 50 commands exit0; finalizer counts
and helper entry remain unobserved. S-MODULE-018's original returned-call refusals
remain historical, not fresh composition evidence or a native theorem.
[Surface returned-call rule](../../surface/spec/SPEC.md#s-module-019).

Surface S-MODULE-020 separately returns an exact public stored nominal from its
original take formal in a private or public authored helper. Public closure,
canonical origin, provider mapping, one take and scalar-prefix/extra conditions
remain frontend obligations. Private visibility stays private; returned Source
calls require separate S-MODULE-022, and provider rebinding remains excluded. Core retains the
same moves, consumed input masks, success-only stored output and selected cleanup;
no instruction, representation, ABI, grant or proof changes.
At `e7be1a941` / tools `9d5c39fa4`, finite main observations pass 104 Reference /
208 native, with a separate private-client-helper subset 6 / 12. The writer actor
observes finite file/event/terminal counts and supplemented host canaries; this is
not independent helper-entry/allocator evidence or a general native theorem.
Historical Code64-before-helper descriptions are corrected separately: opaque
stored transfer/return need not refine scalar fields; selected Source match
bindings do. The [causal correction](../../docs/research/stored-payload-guard-correction.md)
changes no Core representation, ABI, recorded observation or native theorem.
Corrected focused33, full2856 and postmerge focused33 retain separate provenance.
The separate S-MODULE-020 normal-editor transaction at `be4925d9a` records
39 expected statuses, including two `E_STALE` refusals. Its actual saved-phase
replay at `0d0baf562` / tools `9d5c39fa4` corroborates 32 Reference / 64 native
observations over 16 cells, with all 258 statuses expected. This finite replay
uses the four checked snapshots and retained candidate actor; it changes no Core
contract, instruction, ABI or grant. It adds no fresh full-suite, cost or native
correspondence claim and is not evidence from an old unflushed control.
[Surface public-nominal rule](../../surface/spec/SPEC.md#s-module-020).

Surface S-MODULE-021 materializes a direct checked stored-envelope result in an
existing taking call position. The frontend preserves left-to-right exactly-once
evaluation, protects the selected temporary before later arguments and transfers
that same physical place once at outer invocation. Existing Core calls, typed
nominals, consumed-input masks, match and selected cleanup remain sufficient
representation targets; no Core instruction, ABI, grant or proof is changed.
Opaque transfer does not add payload refinement before Source destructuring.
The finite gate at `82150a15f` / tools `69fc44e9b` passes 176 Reference and
352 native observations with separate writer/chain and native-order cohorts.
Core admission precedes execution. This is not general native correspondence,
a fresh full suite, performance or complete-task cost evidence.
[Surface nested-argument rule](../../surface/spec/SPEC.md#s-module-021).

Surface S-MODULE-022 additionally composes exact public stored-envelope returns
through ordinarily visible public Source targets or checked same-unit private
Source targets. Explicit take/original formal origin, exact nominal mapping,
scalar extras, scalar prefix work, public closure and acyclic per-function
ownership remain frontend obligations. Core receives the same consumed input,
success-only nominal output and ordinary call/match/cleanup graph; instructions,
representation, ABI, foreign grants and proof scope are unchanged. Opaque transfer
adds no eager payload refinement. Native owning entries remain excluded; this
standalone linked-Source profile does not qualify mixed-package public-return
composition. Tools build and 44 focused methods pass at `5e3266e10`.
The representative public/imported runtime at `cd266a079` passes 48 Reference /
96 native observations, with all 310 statuses expected; private/local/chain
runtime is not credited. Full 2867 passes at that original stable pin. Later FP
integration remains separate. This finite corroboration changes no Core proof
or ABI and provides no general native correspondence or performance claim.
[Surface public returned-call rule](../../surface/spec/SPEC.md#s-module-022).

In a mixed package, `implements NAME in FORMALS` inherits the shared declaration’s types and exit frame. Core admits the instructions, checks promised word ranges and preserves checked loan origins and provider grants. Each caller uses the same logical procedure and stable worker symbol for either implementation language. A source or compiled import must supply the mandatory call contract. Optional optimization summaries grant no type, effect or worker authority. [Mixed package guide](../design/packages.md#mix-surface-and-core-procedures)

A nominal variant declares named alternatives with zero or more typed fields. For example, `sealed variant Replacement<K> = Inserted | Displaced key:K | Refused key:K` lets the declaring module introduce cases and lets client modules match them. A public `variant` also exposes its constructors. A `private variant` restricts introduction and matching to its module.

`inject result Displaced old` moves the payload into the result. `return result Displaced old` also takes the procedure's ordinary success exit. `case result Displaced old -> hit other` consumes the result and initializes the selected fields on a hit. A miss retains the result. `match result Inserted -> fresh | Displaced old -> replaced | Refused key -> declined` must name every alternative exactly once. `match call replace set key with …` supplies the fresh variant result and dispatches its cases directly. An optional `else label` before `with` handles ordinary call refusal. Without it, ordinary refusal propagates through `?`. Both spellings use the same checked type and payload duties.

Surface's bounded standalone consumed-input variant connector uses these existing checked
call and variant rules. Its one ordinary opaque input is occupied on entry and
vacant on both ordinary exits; its owning variant result is vacant on entry and
refusal and occupied only on success. The provider settles any consumed input
before ordinary refusal. Surface must bypass that input's old cleanup on refusal
and install the selected returned owner's cleanup before payload refinement.
This is a Surface admission extension, not a new Core instruction, ownership rule,
foreign grant, native ABI or proof. The [Surface VC-003 contract](../../surface/spec/SPEC.md#vc-003)
and [independent histories](../../surface/tests/resources/buffered-writer/uncertainty/README.md)
keep scripted values separate from actual adapter/lifecycle evidence.
Its [finite runtime gate](../../surface/tests/resources/buffered-writer/uncertainty/QUALIFIED.json)
checks selected adapter behavior without proving the C renderer or OS correct.

A shared `ref<Replacement<K>>` can be the subject of the same `case` or
exhaustive `match`. A hit binds a shared `ref<T>` to each active payload of
type `T`. A miss binds nothing. Both exits retain the variant. Each returned
payload reference derives from the scrutinee, and its last use releases that
loan. For example, matching `Text bytes` on a borrowed DefraDB field gives the
reader a `ref<PackedBytes>` into the original field. [Field readers](https://github.com/vive-code-lang/vive/blob/13a8e1e5aaf14e72d87e4106f231248f366d8b12/ports/defradb/bootstrap_typed_fields/fields.vive)

A stored value holds one discriminant and the active payload. Moving the value transfers that payload. An implicit disposal requires a disposer for every possible arm. Matching recovers each arm's own permissions, including a key or ticket that requires explicit settlement. An anchored variant can carry a shared borrow of its declared root. A stored position that uses offsets relative to a descriptor requires that exact descriptor at construction and extraction.

A checked storage procedure can put `stage results` first in its body. Each
scalar result that starts vacant, is live on success and stays vacant on refusal
gets a private working slot under its source name. The procedure can write that
slot before a fallible operation. Every successful return moves the working
values into their destinations in declaration order. A jump to that return
also goes through the moves. Ordinary occupancy checking requires each working
value to be live at that point.

For example, a header reader can write `width` before checking `height`.
A later refusal leaves both success-only destinations vacant. A mutable input
already changed by the reader, or a trace word declared live on refusal,
keeps that effect. Owners continue to follow their declared outcomes.
[Both outcomes](examples/staged-scalar-results.vive) ·
[Refusal after moving an owner](examples/staged-owner-refusal.vive)

A typed-storage call may use an unbound `_` for a scalar output that starts
vacant, becomes live on success and stays vacant on refusal. For example,
`call take_pair i out _ -> add refused` retains the first result. Each
discarded result has its own local. The ordinary call runs and success
discards the local before the caller continues, or ends its lifetime at
return. A failed call or window check leaves the local vacant.

A word, octet or floating-point result qualifies after ordinary type
inference or explicit substitution. Inputs, owners and results live on
refusal require named slots. Declaring a slot named `_` makes it an ordinary
name throughout that procedure. [Loop example](examples/discarded-scalar-result.vive) ·
[Owned result](examples/discarded-owned-result.vive)

Surface's bounded scalar Result connector uses the existing named-word export boundary: both `Ok` and `Err` take Core's ordinary `ok` exit with tag and payload outputs. A private Core `err` exit transports the Surface trap and publishes neither output. Direct `return helper(args);` with identical Result contracts uses either inlining or existing checked procedure calls with two output words. Exhaustive matching of calls or stored Results branches on the ordinary tag and copies the selected scalar payload into an arm-local slot; a private failure bypasses both arms. Copyable scalar-payload Result locals occupy independent tag/payload slots; assigning one local does not change another copied local or an already-bound arm payload. Core-library Result parameters remain unsupported; private copyable inputs follow Surface S-OUTCOME-005 and explicit public copyable inputs S-OUTCOME-006, and private owning results have the separate immediate-match restrictions in S-OWNER-001/002. Scalar argument snapshots preserve evaluation order and satisfy Core's distinct-actual rules. A scalar-returning client may also inline this operation through the standalone Core entry. `runHostObserved` exposes the ordered named results; the word-only reference CLI remains single-result. Core instructions, custody and C ABI rules are unchanged. This connector adds no cleanup, foreign operation or native-refinement theorem; see [S-RESULT-001 through S-RESULT-005](../../surface/spec/SPEC.md#vc-003).

Surface scalar postfix `?` now branches on a checked Result tag: success yields a scalar snapshot; error returns the identical nominal error payload from the containing function. Inline and shared helpers preserve their own return continuation, left-to-right evaluation and short circuiting. Error zero remains an error; traps publish no output. This uses existing instructions and adds no cleanup or ABI rule. See [S-RESULT-005](../../surface/spec/SPEC.md#s-result-005) and its [separately based evidence](../../docs/spec/results/surface-propagation.json).

A primitive rule returns the possible success/failure contexts for its input context, or rejects the instruction. Execution can succeed, fail or wait according to that library/runtime. A dynamic refusal follows a checked edge and preserves the context promised there. A raw fault is not an ordinary error edge.

Surface's bounded named outcomes use the same named-word boundary with a declaration-order tag and zero to three scalar payload words, sized to the largest alternative. Constructors clear inactive payload words; a wholly nullary sum has only its tag. All alternatives return through Core's ordinary success exit, while a Surface trap publishes none of the outputs. Exact nominal contracts govern forwarding, independent local copies and exhaustive matching with arm-local snapshots. A late payload trap leaves every caller output unchanged. This adds no Core instruction, host resource or cleanup behavior and requires no new Core source-review pin. See [S-OUTCOME-001 through S-OUTCOME-004](../../surface/spec/SPEC.md#s-outcome-001) and the [separately based replay evidence](../../docs/spec/results/surface-structured.json). Core-library outcome parameters and resource payloads remain unsupported; explicit public copyable inputs follow Surface S-OUTCOME-006.

The copyable three-field Surface extension instantiates that same existing
multiword boundary with up to four outputs (tag followed by three payloads).
Inactive words remain zero; every output remains untouched on a Surface trap.
It uses existing Core word slots/calls and changes no Core instruction, loan,
custody or native export rule. Previously admitted Surface shapes retain their
layout. Owner-bearing alternatives retain their separate one-owner/one-scalar
restriction; broader resource and borrowed connectors are not implied. The
[three-cause replay](../../surface/tests/structured/three-causes/README.md)
records its actual Core tool base separately from this edition's source review.

Surface's private copyable outcome parameters use independent
word snapshots. Shared helpers receive the complete tag/payload inputs in source
argument order; inlining creates equivalent private slots. Replacing a parameter
cannot mutate the caller or another parameter. Contextual constructors and
helper-local propagation use existing control flow, while a modeled helper trap
retains the caller's selected S-OWNER-001 finalizer. No owner is transported in
these values. This changes no Core instruction, public entry ABI, custody rule
or source-review pin. Core-library outcome inputs remain unsupported; explicit public copyable inputs
use S-OUTCOME-006 below. See [S-OUTCOME-005](../../surface/spec/SPEC.md#s-outcome-005) and its
[separately based evidence](../../docs/spec/results/surface-parameters.json).

Surface S-OUTCOME-006 instantiates the existing named-word entry with explicitly
typed public copyable outcome inputs. Parameter order determines the flattened
input order. Before executing the body, Surface emits ordinary guards for every
tag, selected payload domain and zero inactive padding word, including unused
parameters. Invalid inputs take the private trap exit and publish no caller
output. Internal calls use existing independent word snapshots. Public owners,
loans, nested outcomes and Core-library outcome inputs remain excluded. This
adds no Core instruction, custody rule, export permission or source-review pin;
it is a Surface admission and boundary-guard extension. The
[qualified finite observations](../../docs/spec/results/surface-public-outcomes.json)
retain source `8e9c8718`, Core tools `06a1e940`, corrected promotion expectations
and earlier failed attempts. They do not establish compiler/native refinement.

Surface [S-OUTCOME-007](../../surface/spec/SPEC.md#s-outcome-007) checks refutable
scalar local bindings through existing match/call/tag/guard operations and word
slots. Separate unmarked pattern helpers and one bounded scalar Result pattern
inside a root-defined private resource scope reuse these operations. The latter
moves its one lexical continuation into the selected match arm after ordinary
private type/custody checks, then reconstructs fresh syntax for complete ordinary
custody checking without a planning callback. It admits one simultaneously live
Source owner and excludes owning/VariantCall patterns, named sums in the mixed
slice, loops, imported mixed bodies and explicit Core instances/targets. Existing
Core matches, guards, occupancy and finalizers suffice; there is no new Core
instruction, ABI, carrier or native theorem. Source retains cumulative raw-before-
clone and normalized8192-node bounds, exact failure timing and explicit cleanup
policies. The [same-function contract](../../surface/tests/pattern-in-scope/README.md)
keeps retained-metadata component checks distinct from fresh provider and runtime
gates. The earlier [separate-helper composition](../../surface/tests/pattern-scope-composition/CONTRACT.md)
and [finite scalar replay](../../docs/research/results/surface-pattern-bindings/summary.json)
retain their original revisions, migration packets and evidence limits.

Missing private copyable-outcome annotations can be resolved before emission
under [S-INFER-002](../../surface/spec/SPEC.md#s-infer-002). The resulting complete
contracts and word snapshots are the same as the explicitly annotated control.
This is Surface admission/discovery only: it adds no Core instruction, public ABI,
owner inference or new Core proof. Constructor ambiguity and conflicting nominal
facts still reject. Existing Core admission and native trust boundaries remain.


In a Core procedure, a final standalone `?` on a fallible instruction continues at the next instruction on success and returns the procedure's declared `err` context on refusal. It is shorthand for a checked failure edge to `return err`, not a `Result` value operation. A reachable refusal must satisfy the ordinary return checks at that instruction: local owners must already be transferred or discharged, and every argument promised on `err` must remain live. No cleanup, disposal or error conversion is inserted. A fault still takes its normal fault path, and a successful last instruction still requires a successor. This spelling does not extend the ordinary System grammar.

A direct call whose resolved local body is nonempty and contains no `return err` has only a success continuation for ordinary custody checking. An explicit fault still unwinds the caller, and a nonreturning callee need not reach either continuation. A call with byte windows must also check the state before entry because validating the windows can refuse. Foreign declarations, bodyless methods and bodies containing an ordinary refusal keep their declared refusal edges.

| System source form | Effect and outcome |
| --- | --- |
| `set dst value` | Write a word into a non-owner slot |
| `add/sub/mul/and/or/xor/shl/shr dst a b` | Read word operands and write the corresponding wrapping/bitwise result |
| `ctz dst value` | Write the trailing-zero count, including 64 for zero |
| `eq/lt/le a b` | Select success when the comparison is true, failure otherwise |
| `alloc dst length` | Acquire an owner on success; refusal keeps the destination vacant |
| `grow owner length` | Extend with zero words under the admitted size/allocation policy; refusal keeps the original owner |
| `load dst owner index` | Read an in-bounds word; failure does not replace the old destination |
| `store owner index value` | Write an in-bounds word; bounds failure keeps the allocation owned |
| `copy dst d src s count` | Copy checked ranges with overlap permitted; invalid ranges take failure without changing the owners |
| `move src dst` | Transfer a nonvacant value to a vacant destination |
| `release owner` | Consume the owner and record release; duplicate release is rejected |
| `clear slot` | Make a non-owner slot vacant; cannot discard an owner |
| `cleanup` | Vacate the body-visible word and owner slots, release those owners and forget saved words. Other typed values and protocol grants retain their declared duties. |
| `save slot value` | Append a word to that bank's auxiliary stack |
| `restore dst slot` | Pop into a writable destination; an empty stack takes failure |
| `views owner program` | Execute the admitted finite view program against the actual allocation extent |

All operand positions above have exact arity. A value operand is a word slot or an in-range literal, not an expression. A destination must exist and satisfy the rule's writable/vacant requirement. Save/restore storage belongs to its bank; the separate activation library supplies private per-call scratch when that stronger contract is required.

## Ownership and finalization

<a id="vc-004"></a>
### VC-004 - Custody survives every path

Surface S-OWNER-004's ordinary consuming helpers use existing Core consumed
input occupancy: the take-owner formal is live at entry and vacant on both
ordinary and private-trap exits. Scalar/edit formals keep their retained masks.
Argument guards precede transfer; a callee trap settles its transferred input,
then the caller settles its remaining older custody. S-MODULE-005 may expose
that helper to Source callers under closed public contracts; it remains distinct
from native owner export, including after linking rewrites host-export flags. This changes no
Core operation, checked declaration schema, public ABI or native-proof boundary.

Surface S-ITER-002 also composes ordinary count loops with retained-edit helpers
(and S-ITER-004's separately admitted retained-view helpers) over opaque resource
families under S-MODULE-005, including helpers declared
by an importing module. Distinct families may be used sequentially under Surface's
one-live-owner cap inside actual counted bodies; S-ITER-005 separately scopes
that cap away from non-count callers. Equal Core layout grants no Source
nominal equality. Surface rechecks complete
module authority and exact continuing owner custody before emitting existing
Core control flow and calls. Public helper visibility grants no private Core
binding or native owning transport. This adds no Core instruction, ABI,
implementation change or native correctness theorem; imported marked failure
scopes remain outside this exception.


Surface S-OWNER-013 additionally admits a direct ordinary acquisition Result
match in the outermost loop body of one standalone private-family module. The
frontend requires scalar/scalar-Result boundaries, empty entry/current custody
and explicit settlement on every ordinary edge. Exact match-call permission does
not propagate to arguments, arms, helpers or nested bodies. Core receives its
existing calls, typed selected owner, terminal consumption and loop/control-flow
graph; actual cyclic vacancy must pass ordinary Core admission. No instruction,
representation, ABI, grant, normal-exit disposal or proof is added. Existing trap
cleanup keeps the primary refusal even when a terminal consumes with error.
Corrected toolsc044 build and 76 focused methods pass. At `41100bd28`, actual
cyclic Core precedes54 Reference/108 native observations,308 expected statuses
(302success/six trust1), with nine contexts repeated across modes/controls.
Exact native handle/event/count JSON and guarded publications match; Reference
has no host-event claim. Twelve executables retired270336allocated bytes.
[Retained evidence](../../docs/research/results/iteration-local-owners-linux-20261117.json)
keeps interrupted/corrected compile and test attempts distinct. This is not a
fresh full suite, native or external-resource lifecycle theorem. [Surface iteration-local rule](../../surface/spec/SPEC.md#s-owner-013).

Surface S-OWNER-014 extends only the enclosing output of an iteration-local
ordinary-owner function to an actual checked named sum with all fields scalar.
Core receives the existing padded tag/payload word frame and unchanged cyclic
call/terminal graph. Exact custody, empty iteration boundaries and selected
cleanup remain frontend and ordinary Core admission obligations; records,
nested/owning outcomes and general copyability are not new permissions.
No instruction, representation, ABI, grant, disposal policy or proof changes.
Tools build and positive Source/API/Core checks pass; the first focused run of 79 methods exits with code 1
on two malformed exclusion fixtures, with a separate test-only correction retained.
Corrected focused 79 passes at `d1252c2f0`. At `ee5bd8167` / tools `bd085b1ca`,
24 Reference / 48 native observations and all 148 expected statuses pass over
count/no-loop controls; while execution and R3 native output are not credited.
The first full 2,874-method run fails only on a stale R3 Report-refusal forecast;
separate exact-Source/API/both-Core adoption and corrected eight-method checks
pass at `d127a8aee`. Two earlier provider-setup test failures are preserved.
Corrected full2874 passes at `d127a8aee` with tools `bd085` in 462.163 unittest
seconds (465.678 supervised seconds); finite actor agreement is
not general native correctness or external-resource safety.
[Surface scalar-report rule](../../surface/spec/SPEC.md#s-owner-014).

Surface [S-OWNER-015](../../surface/spec/SPEC.md#s-owner-015) composes a direct
checked stored-provider transition inside an outermost iteration body. One
original named ordinary owner is taken; every selected private arm returns the
same nominal owner first plus at most one scalar, which must be explicitly
settled before each ordinary edge. Pipeline projects actual prepared stored-plan
identities; preliminary count syntax, a split provider or a Source relay grants
no stored transition authority. Arguments retain the original duty until call
transfer; selected scalar refinement follows tracking of the returned owner.
Core uses the existing calls, stored variant/match and cyclic vacancy admission;
no IR, ABI, grant, native owning entry, disposal policy or theorem changes.
Tools46f96 build0, corrected88 atcfee, separate89 at0833 and exact-producer90
atcb9 pass; runtimecfee
passes197 expected statuses,32 Reference/64native with two real malformed
callback stimuli among eight contexts. Reference observes pure publication/held0;
native checks full finite handle/event/count/frame/sentinels. While Source/Core
only; the earlier full2874 predates this slice. Original unused-sum forecast and
first failed assertion, exact-pin preflight failure and later checks stay distinct.
No physical I/O, termination, performance, complete task-cost or native proof follows.

Surface [S-OWNER-016](../../surface/spec/SPEC.md#s-owner-016) separately
admits bounded private ordinary phase transfers using each active provider's
checked split or stored plan. Its complete private terminal map requires scalar
Source Result fields, original physical input absent on both terminal exits and
no live nonscalar terminal output, including boxes. Each selected transfer arm
returns exactly its checked Source owner first and at most one scalar; split
retention and stored vacancy remain distinct. Physical mapping need not be
injective and never equates Source nominals or finalizer origins. One current
named duty, empty loop entry and explicit settlement on all ordinary edges
remain required. Preliminary count shapes and unrelated stored mappings grant
no authority; the legacy S-OWNER-015 fallback remains separate.

The unchanged `0833`/`cb9` split discriminator recipes gain deliberate additive
Source/Core admission, preserving old refusal forecasts. The bad-terminal
unrolled API/emission baseline fails the Core owned join; new phase eligibility
refuses it early and rejects partial maps with an unused bad member. No Core
instruction, representation, ABI, native owning entry, host grant or theorem
changes. Corrected tools `3555c8cd6` build0, focused93 passes0, and the finite
runtime passes197 expected statuses (193zero/four trust refusals1),32 Reference
and64 native observations over eight new contexts/two instances, count/unrolled
in both modes/O0/O2. Eight executables retire196608 allocated bytes. While is
Source/API/Core-only. The first new full regression at the same corrected
`3555c8cd6` revision passes2883 methods with actual exit0 (521.924 unittest/
526.092580527009 supervised seconds). The original source
operand failure before native execution and additive Byte-operand correction
remain distinct from qualification. See the [paired rule](../../surface/spec/SPEC.md#s-owner-016)
and [evidence](../../docs/research/results/iteration-local-phases-linux-20261117.json).
Finite actor and held0 observations do not imply general native or external
resource correctness, performance or complete task-cost gains.

Every allocation identity in the modeled history has one live holder or a release receipt. Calls, saved caller frames, running children and returned children all participate in that accounting. A move transfers identity; copying a descriptor does not mint ownership. The System executable boundary rejects either return with a live heap owner.

`release` and `cleanup` concern the System heap model. Transactions, channels, publication and external-resource models retain their own terminal policies. A generic call cannot drop an unrelated capability merely because it does not mention it.

Typed storage can declare `opaque NAME`, a concrete nominal host value with no source fields or type parameters. It may move through the separately admitted owning-host path, but source text alone grants no Rust representation or destructor. A matching host grant supplies disposal authority for that exact declaring module and type. A disposable host value is distinct from an unsettled protocol resource; successful disposal does not prove a terminal protocol action occurred.

Surface [S-OWNER-012](../../surface/spec/SPEC.md#s-owner-012) expands bounded
failure bindings into ordinary checked calls. In a program with imported
private resource modules, Surface resolves the declaring module’s finalizer
before expansion and repeats ordinary custody checking on the linked program.
Public wrappers carry closed copyable values across the module boundary.
The selected finalizer takes the
live owner and leaves that owner absent on both ordinary exits. If its refusal
returns the owner, the binding is rejected. Other owners retain their separate
custody obligations. A provider result outside its declared Surface payload
domain traps before either policy can use or discard it; Core's word type alone
does not establish that domain. Surface selects explicit primary-error
preservation or replacement and keeps `Err(0)` distinct. The generated client
still passes Core checking. This connector adds no Core instruction, implicit
disposer, host authority or native correctness theorem.

A standalone Surface module may also lower a loop-bearing failure scope when
it uses a private synchronous resource and the function acquires its single
marked owner outside every loop. Each continuing edge, including `continue`
and the backedge, preserves that binding. Zero-trip, break, early-return and
refusal paths follow the ordinary custody contract. Failed acquisition creates
no duty; a consuming finalizer removes the owner on both ordinary exits,
including `Err(0)`. Sharing a terminal tail preserves guard/provider effects and
the exact keep/replace error policy. The generated code uses existing Core
control flow, calls, ABI and provider grants. Imported marked loops, public
resources, pending duties and private operation units remain outside this
Surface exception. [Surface loop rule](../../surface/spec/SPEC.md#s-owner-012)

Surface's bounded count/scope development extension retains one standalone
implicit ordinary private resource family. Its all-marked count exception
admits two to four lexical markers in an actual count-bearing function only
when every graph acquisition is a marker operand. Unmarked acquisitions and
while-only multi-marker functions retain their previous limits. No new incoming
owner/helper, imported-scope, explicit-instance or mixed-policy grant follows.
All acquisitions stay outside active loops; continuing edges preserve exact
ordered custody and terminal exits preserve separate zero-trip duties. The
[new compact clients](../../surface/tests/resources/count-four/scopes/DELTA.md)
preserve the selected API and each pass26 Reference/52 native observations
at `573e169d9`,169 expected statuses and runner/supervisor0. An admitted routing
mutation is separately caught by exact events. Repeated clients are not new
histories; no native-refinement theorem follows. This changes no Core operation, ABI, grant or historical review lock. It expands to the same Core calls,
branches and outcome masks; no Core instruction, ABI, grant or model change is
needed. Every fresh generated graph must still pass Core admission. The separate
[finite Source/runtime qualification](../../docs/research/results/surface-count-scopes/runtime-summary.json)
checks 39 frozen histories through 156 Reference and 468 native observations,
with physical identity, selected payloads, Result publication and provider grants.
The [normal source-tool and edited-client gates](../../docs/research/results/surface-count-scopes/tools-summary.json)
have their own producing revisions. Their actual Core build remains `b9856e35b`;
later backend review does not relabel those observations. This finite evidence
establishes no general native-renderer theorem or broader resource admission.

## Calls, partitions and loans

<a id="vc-005"></a>
### VC-005 - Loans refer to actual backing

An owned field path such as `table.index.root` names a place. It may supply a vacancy, receive an update, or move into another place. The procedure must reinitialize a moved field before using the enclosing value as a whole. The checker distinguishes disjoint fields and tracks each field on both call exits. Opening a resource's fields retains its settlement duty. Passing a path to a `ref<T>` formal borrows the original field. Shared readers must have access to every component of a path. Writing or consuming a field requires permission to open its containing record.

A local loan ends after its last reachable use on each control-flow edge. A surviving child or returned loan keeps every required parent live. An explicit `drop` still specifies a use. These rules apply across branches, loops and ordinary refusal.

`bytes.window child parent first count ?` checks the half-open range and initializes a local byte descriptor on success. A rooted result such as `child?:bytes@parent` can return it to a caller. A writable child requires writable access and excludes conflicting uses of its parent until the child ends. Empty windows keep the parent pointer. The check compares against the remaining length before forming an address. A child inherits exactly the requested length, so a successful four-byte window can feed a four-byte load at offset zero with one range check. Replacing the descriptor invalidates facts about its earlier extent.

`bytes.window child parent first width pitch rows index ?` selects a row
from a strided layout. Row `j` starts at byte `first + j * pitch` and
has length `width`. Interpret `pitch` as a signed 64-bit displacement and
the other words as unsigned. The operation requires `index < rows`. For
positive width, every row must fit inside `parent` in mathematical
integer arithmetic, including rows before and after the selected one.
For zero width, any valid index yields an empty window at the parent
origin. Success lends the selected row under the usual window rules.
For example, `first = 12`, `pitch = -6`, `width = 4` and `rows = 3`
describe rows starting at 12, 6 and 0. Even requesting the last row
requires a parent of at least 16 bytes.
[Selected offset and bounds proof](../Vive/Core/RowWindows.lean)

A synchronous C provider may borrow shared or exclusive byte views through a `nounwind noescape` declaration. The views stay live on both ordinary exits. Readers may overlap each other. A writable view must be disjoint from other active arguments. An out-of-bounds projection refuses before C receives the pointer. [Foreign byte inputs](#foreign-byte-inputs)

`call f with a b -> yes no` binds the caller's locations `a` and `b` to the first and second formals of `f`. The caller retains every location outside that binding. Compact `call f else failed` supplies the first caller formals and the grants required by `f`. A single continuation receives both ordinary outcomes. [Shared continuation example](examples/system-shared-call-target.vive)

A tail call returns the callee's ordinary outcome. A fork passes its listed locations and grants to its left child and the remaining formals to its right child. The caller resumes after both return. Joined success requires success from both children. The `parallel` form names the operands of each child and the continuation for each combination of outcomes, including failure to start.

The [fork-outcome study](../design/protocol-obligations/fork/README.md) separately proves when one conjunction bit can recover two workers' exact return states: if all four outcome pairs are independently possible and the bit is the only observation, each worker must return the same state on both exits. This is not an equivalence for every checker admission. Its two-bit native adapter is an experiment, not a production instruction or ABI.

The same study's later `JoinPlan` prototype at `08ad40e` checks heap-only workers and four continuations, then selects a conjunction, one child bit or all four outcomes according to the actual destination identities. Its recombination theorem starts after ordinary child returns represented in one common valid world. This separately versioned experiment adds no production fork grammar or Surface syntax, and leaves fault unwinding, progress and emitted-C refinement open.

`dispatch tag in f g with ... -> yes no [invalid]` selects a zero-based target. Targets must have identical entry and exit contexts. An invalid tag takes the separate invalid edge, retaining the arguments; if omitted it shares the declared failure destination, which must still type-check for both situations. `taildispatch` supplies an explicit invalid-tag label. Indirect dispatch lowers to checked comparisons/calls while retaining source locations.

In a view program, `read start length` grants shared read access and `write start length` grants exclusive access relative to the given region. Concurrent overlapping writers or read/write conflicts are rejected by the admitted partition. Distinct addresses or handles do not establish distinct backing. Structurally admissible literal regions can still fail against a shorter actual buffer.

In typed storage, `slice.open dst cur start count` can borrow from a `compact<T>` or a `ref<compact<T>>`. Index zero is the first unread element. The kept prefix and any holes are outside the view. Opening succeeds exactly when `start ≤ unread_length` and `count ≤ unread_length − start`. A zero-length view at the end succeeds. Refusal leaves the destination vacant and the cursor intact. Opening or reading a slice transfers no element. While the view or one of its descendants is live, the checker excludes conflicting cursor advances, keeps, moves and closes. An independent cursor can still advance. [Executable example](examples/compact-unread-slice.vive) · [Rejected close](examples/compact-slice-release.vive)

Core provides read-only word spans. `span.open view source start count` opens a local `span` over an `owner`, another span or a `ref<owner>`; the range must fit the source. `span.len` and `span.load` read it. Each local span retains its immediate source until dropped, preventing mutation, movement or disposal along the chain. Dropping the span ends its loan without freeing the backing allocation. Borrowed span parameters remain live on both returns. Spans cannot be stored in records/containers or used as generic type arguments.

`bytes` and `mutbytes` borrow external storage for a synchronous call. Both support `bytes.len`, checked `bytes.load` and packed `bytes.read`; only `mutbytes` supports `bytes.store` and packed `bytes.write`. These are live parameters on both returns, cannot be moved/rebound/dropped, and cannot occur in stored fields, container element types or generic type arguments. Either view can fill a `bytes` parameter. A `mutbytes` actual is reborrowed through a read-only descriptor for that call, without copying the backing bytes. If several parameters receive the same whole view, all must be `bytes`. A mutable whole view may also share its parent with the literal empty window described below. Success and ordinary refusal restore the caller's original access. A fault has no caller continuation, and prior host-buffer writes can remain visible. This call admission does not introduce general subtyping, escaping views or a new host ABI. The typed C entry's separate interval admission is specified in VC-013.

A typed call may narrow a byte-view actual with `view[offset,count]`, as in `call decode input[pos,n] output[0,n] written else refused`. Bounds are live word registers or unsigned 64-bit literals, read from the caller before any actual is transferred. Each window requires `offset <= parent.len` and `count <= parent.len - offset`. Every window is checked before the callee runs; a failure follows the ordinary refusal edge with the original arguments and no callee effects. An empty window at the end is valid, including on an empty null-backed parent. The callee sees only the window and may narrow it again; either normal return restores the caller's complete parent descriptor while retaining completed writes.

Multiple read-only byte formals may share one parent. If either formal writes, the caller can pass the whole parent and `view[offset,0]` in either argument order. The offset may equal the parent length. A larger offset refuses before the callee runs. A count held in a word does not supply this evidence even when its value is zero. The `empty_whole` procedure exercises both argument orders. [Core example](../bench/byte-windows/native.vive)

Other pairs that write through a shared mutable parent must both be windows. Literal offsets and counts qualify when their half-open intervals are disjoint, including adjacent or empty intervals. Endpoint comparison uses unbounded arithmetic. A dynamic prefix `view[0,cut]` may also be paired with `view[cut,count]` when both use the same resolved word or literal for the cut. `call exchange buf[0,width] buf[width,width] width ?` passes adjacent writable blocks. Independently selected dynamic positions need a checked split even when particular runtime values are disjoint. Every window must fit its parent before the call. [Checked split example](../bench/byte-windows/split-at.vive)

The common refusal edge must admit both the unchanged preflight state and the callee's declared refusal state. A windowed call that consumes an owner on refusal can therefore be rejected even when the equivalent whole-view call is admitted. The final `?` uses the same rule. Uncatchable faults retain the existing unwind behavior and any completed external writes. Windows are temporary call descriptors, not stored slice values or a new Surface connector.

`bytes.read dst view offset layout` reads one unsigned packed element at a byte offset using any `byte-layout` listed in VC-007. The complete element must fit within the view; otherwise the failure edge preserves every slot and byte. Successful reads zero-extend into a word, except that a 64-bit layout fills the word. A six-byte `u48le` or `u48be` field occupies exactly six bytes at its offset. Its decoded word ranges from `0` through `0xffffffffffff`. Alignment is not required, and reading through a mutable view does not modify its bytes. `bytes.load` remains the one-byte form.

A quoted byte literal can also supply the source view for `bytes.len`, `bytes.load`, `bytes.read`, or `bytes.window`. It has the same read-only backing and decoded length as a byte literal passed to a procedure.

`bytes.write view offset layout value` writes one unsigned packed element through a `mutbytes` view, using any `byte-layout` listed in VC-007. Before any byte changes, the complete element must fit at the byte offset and the word must fit the selected unsigned width. All words fit a 64-bit layout. Either failure takes the ordinary failure edge with all slots and bytes unchanged. Alignment is not required. `bytes.store` remains the one-byte form. Earlier successful writes retain their existing visibility after a later refusal or fault.

A `bytefields` declaration names an unsigned 64-bit extent in bytes and one or more unsigned fields. For example, `bytefields Header 8 kind:u8@0 length:u32be@1` gives `Header.extent` the word value 8. A read using `Header.kind` expands to offset 0 and layout `u8`. A write using `Header.length` expands to offset 1 and layout `u32be`. Across a source and its imports, each layout name is unique. Each field has a distinct name, and `extent` is reserved. Fields must fit within the declared extent and must be disjoint. Gaps and unaligned offsets are permitted.

Each named access checks only the bytes it reads or writes. A one-byte view can supply `Header.kind`. If a procedure writes the kind first, a later refusal writing the length preserves that earlier write. The view supplies the access authority, and writes require `mutbytes`. The extent is a word constant and introduces no runtime object or custody. A library that requires a complete frame must explicitly check the view length. The library also defines which encoded values are valid for its protocol. [Executable field example](examples/named-byte-fields.vive)

For linked typed storage sources with named layouts, the declaration query includes `byteLayouts`. Each entry gives its `name`, `sizeBytes` and `fields` in declaration order. Each field gives its `name`, source `layout`, `offsetBytes`, `widthBytes` and `byteOrder`. The byte order is `"little"` or `"big"` for multibyte fields and `null` for `u8`. The query omits `byteLayouts` when no layouts are declared.

`ByteRanges.checked_call_loans` proves loan inheritance and pairwise compatibility for the complete concrete checked argument list, assuming a correctly typed, compatible caller-view assignment. It preserves repeated-reader positions even among non-byte arguments; `callArguments_slots` connects those positions to the resolver's arity-checked builder. `read_descriptor` identifies the read-only downgrade. These results concern call admission; type substitution, execution/return restoration, foreign provenance and native-C refinement retain separate evidence.

`ByteRanges.Window.window_reborrows` proves that a bounded window of a valid parent has representable nonempty addresses and reborrows the parent's loan. `checked_pair` preserves compatibility after independently narrowing already compatible parent loans. Their premises include parent validity, bounds and the admitted parent permissions. They do not prove interpreter restoration or C-emitter refinement; those have separate [reference and guarded native checks](../bench/byte-windows/README.md).

`ByteRanges.Window.checked_siblings` relates admitted sibling windows to compatible loans when the original caller expressions are readable, both windows fit a valid parent and the concrete call passes the checker. `supplied_guard` shows when a retained non-prefix start bound on that same actual also establishes a prefix bound; both expressions are read from the untouched caller frame. A prefix guard may therefore be omitted only when the independent retained guard implies it. These results do not prove pointer provenance, interpreter restoration, C rendering or provider behavior.

`ref<T>` grants immutable access to one live typed value; `T` must itself be an admitted stored type. `ref.local view value` borrows a slot; `buffer.borrow view buffer index else missing` and `slots.borrow view cells index else missing` borrow initialized/occupied residents. Failure leaves the new reference vacant and the source unchanged. `ref.field child parent field` projects a declared field. Outside a private record or resource's defining module, only a field explicitly prefixed by `read` may be projected, as in `private record Visit cursor:Cursor read key:Key`. The grant applies to that field only: every nested projection checks the nested record's own visibility. It does not permit packing, unpacking, mutation or escaping references. `ref.word` copies a referenced word; `ref.len` and checked `ref.load` read a referenced owned word sequence.

Each reference retains its immediate parent. A live descendant therefore prevents moving, dropping, overwriting, reallocating or passing an ancestor for mutation. This includes scalar writes and callee outputs. Drop descendants before their parents; dropping a local reference releases the loan, not its referent. Multiple local readers are supported, but a `ref<T>` actual cannot be repeated in one call. Unannotated borrowed parameters remain live on both returns and cannot be rebound or dropped. References cannot be stored, used as generic type arguments or retained asynchronously.

A vacant reference or typed-slice result can declare one or more incoming origins, as in `item?:ref<T>@left|right`. Every named origin MUST be a live shared reference or typed slice retained on both ordinary exits. The result is live only on its declared exits; the checker verifies that every possible origin path reaches a declared input and remaps those inputs to the caller's actual slots. While the result is live, every possible origin remains protected. Separate output slots on distinct exits can instead retain only the selected input. Other local references must close before returning. This does not admit returning byte views, storing references or escaping through the typed C export.

When both incoming states hold live read loans, a local reference or typed-slice join retains the union of their immediate parents. A vacant incoming state cannot supply a live value. Forwarding follows field and slice projections and requires every alternative to be covered by a declared origin; finding one covered path is insufficient. The repeated-reference actual rule remains unchanged. [Returned-reference, slice and join examples](../bench/borrow-origins/README.md)

A private ordinary record may require a shared view with `anchored Root`, as in `private record Position anchored HostRoot index:word`. A slot of that record MUST name its view: `pos:Position@view`, where `view` has type `ref<HostRoot>`. Generic anchors substitute the record's actual type arguments. The record owns its fields; the anchor is a checked dependency and occupies no runtime field. An anchored record is admitted as a direct procedure argument or local, with the single nested-position exception below. It remains excluded from container elements, type arguments and referenced referents.

A declaration may instead require a slice descriptor directly. For example, `private record WindowCursor<T> anchored slice<T> offset:word` permits `pos:WindowCursor<T>@data` when `data` is a live `slice<T>`. Its element type MUST be valid in storage. The descriptor remains a separate slot. A sibling or enclosing slice cannot replace that slot, even if both descriptors cover exactly the same bytes or are empty. After a control-flow join, a position may name the joined local descriptor. Direct slice anchors are admitted for single positions. A typed slice cannot supply either root of a paired position. [Checked examples](../bench/scoped-records/slice-anchor/README.md) · [Library windows](../bench/slice-windows/README.md)

Construction requires the named view to be live. Moving or passing an already-live scoped record MUST retain that exact view slot; a different view of the same root type cannot substitute. A scoped formal's view is a live incoming shared reference, typed slice or immutable byte descriptor retained on both ordinary exits. Each exit independently declares whether the record remains live, and a returned record retains the corresponding caller view. A live scoped record prevents dropping or changing its view and backing through the ordinary loan chain. Closing it releases its own fields according to their disposal duties, not the collection. Returned item references may outlive the iterator when their declared collection view remains live. The [scoped-record facts](../Vive/Core/ScopedRecords.lean), including `live_protects` and `cannot_switch`, concern these per-frame dependency tests; they are not full checker/native or foreign-lifetime refinement proofs.

`private record LeftPosition anchored Boxes via left inner:Position` wraps one nested scoped position. The outer anchor MUST be a nominal record, its named field MUST be readable from the wrapper's declaring module, and the nested position's resolved anchor MUST equal that field's resolved type. The wrapper MUST have exactly that one field and MUST NOT expose it with `read`. Generic arguments retain their declared order. This exception does not admit ordinary stored scoped records or general stored references.

A private nonresource record anchored to an immutable view may store positions anchored to that same view alongside ordinary storable fields. Its fields are unexposed. Each nested position's resolved anchor type must equal the outer anchor type. Packing checks that **every** nested position belongs to the exact outer view. Unpacking checks the exact view of each destination before restoring its loan. The outer record retains the view until it is consumed or dropped. An anchored record with a `via` projection continues to use the one-field rule above. [Two positions and a scalar on one view](examples/same-owner-adapter.vive)

Packing or unpacking a wrapper declared via a field requires a live local `ref.field child view left` from its exact outer view, with the nested slot naming `child` as its view. Another field of the same type, another view or a shared ancestor cannot substitute. Ordinary reads may join projections of different fields from the same immediate parent, but that join forgets the exact field and cannot justify wrapping or unwrapping a position. The [projected-field fixture](../bench/scoped-records/projected.vive) and `field_identifies_view_and_index` cover the distinct view and field obligations; native layout and foreign lifetimes retain their separate boundaries.

A private ordinary record may instead declare two scoped-field roles with `paired left right`, as in `private record PairPos paired left right right:RowPos marker:word left:RowPos`. The two distinct named fields MUST each have a single-view scoped record type. Their declaration roles determine the ordered root types independently of physical field order or equal nominal types. A paired declaration MUST NOT be a resource, have an anchor, or expose any field with `read`. It remains excluded from stored fields, container elements, type arguments and referenced referents.

A slot `pos:PairPos@a&b` depends on the exact ordered pair of live shared views. Packing and unpacking associate each named role with its corresponding view, while field operands retain physical declaration order. Movement, calls and returns MUST preserve both view identities and their order. Each view of a paired formal is an incoming shared reference or immutable byte descriptor retained on both ordinary exits. Two distinct live views of the same owner are permitted; equal root types or common backing do not permit substituting one view for another. The view associations occupy no runtime fields.

Closing a paired position releases its owned fields and their disposal duties. An item declared `ref<T>@a|b` may outlive that position while its possible origins remain live. The `|` annotation is an alternative-origin loan, not an ordered pair, and cannot replace `@a&b`; an ordinary reference cannot use `&`. The [paired-position client](../bench/paired-positions/walk.vive) and [substitution controls](../bench/paired-positions/check.py) exercise the distinction. These static dependency rules do not establish foreign lifetime or native-renderer refinement.

A list can be cleared when its elements have implicit disposers. It releases original elements from front to back, retains storage, and can be refilled. Lists, hash maps and hash sets accept shared references for emptiness queries. A caller with mandatory-disposal elements must take and settle them explicitly. [Owning list history](../bench/linked-list/clear.vive)

The default owned hash map and hash set have capacity zero after a zero reservation. Construction makes no allocator call. The first insertion can allocate and can take its ordinary refusal exit. Shrinking an empty collection to zero releases its backing. [Empty map and set](examples/empty-hash-capacity.vive)

A shared ordered map or set iterator reports its exact remaining length across reads from either end. A checked clone copies its position while both iterators borrow the same tree. Returned keys and pairs stay live after either iterator closes while the tree view remains live. A refused clone leaves its original position usable. [Bounded set clone](examples/ordered-iterator-clone.vive)

An ordered map can lend separate key and value iterators. A client can read either end, retrieve the exact remaining length, and try to clone its position. Each item borrows the original map, independently of either cursor. Opening or cloning a nonempty traversal can refuse path storage. [Retained owning value](examples/projected-owned-value.vive)

A line cursor borrows its original checked string. LF and CRLF terminate lines, and a final lone CR is part of the last line. A clone copies the remaining interval. Both cursors can read from either end, and a line remains valid after they close while the string view is live. [Cloned line positions](examples/utf8-lines.vive)

A shared binary heap iterator retains its heap across either traversal direction, cloning and returned element references. Its length is exact, and opening or cloning requires no new backing storage. [Retained heap item](examples/shared-heap-resident.vive)

A Unicode whitespace cursor can be cloned and read from either end. It yields borrowed subranges of the original checked string and treats vertical tab, NEL and nonbreaking space as whitespace. The five trim spellings preserve the original byte positions, including the empty result of trimming an all-whitespace view. [Retained Unicode words](examples/unicode-whitespace.vive)

An ASCII whitespace cursor skips 0x09, 0x0a, 0x0c, 0x0d and 0x20 in both directions. Its items and the three ASCII trim operations return validated subranges of the original string. Vertical tab and non-ASCII whitespace stay in those ranges. [Checked traversal](examples/utf8-ascii-whitespace.vive)

The checked `u8` scalar stores an octet. `u8.from_word` accepts 0 through 255 and takes its refusal edge for larger words. `u8.to_word` preserves the value. `buffer<u8>` stores one byte per live element; a shared `slice<u8>` retains the same owner, including when empty. Structural keys compare octets in unsigned order and widen them into the existing word hash. Joined incoming reference and slice readers remain limited to word, binary32 and binary64. [Octet cell](examples/owned-octet-cell.vive) · [Owning views and collection evidence](../bench/owned-octets/README.md)

A shared octet slice supports `slice.read` with the eleven byte layouts, plus `slice.find_byte` and `slice.rfind_byte` with an octet needle. Results are relative to the selected slice. Reads beyond its end and searches with no match take the refusal edge without changing the destination. [Checked field and search example](examples/utf8-octet-search.vive)

An owning UTF-8 string stores a contiguous sequence of initialized octets. Its byte view is a shared slice into that same allocation. A valid string subrange returns the corresponding byte subrange, and an empty slice still retains the string. Growth and mutation require the exclusive owner. [Checked string slice](examples/utf8-owned-octets.vive)

Indexed string edits use byte positions at UTF-8 character boundaries. An invalid position or refused growth preserves the original string. ASCII case conversion can edit an exclusive substring in place. With a shared view, it can create a new string or compare two views while folding only ASCII letters. UTF-16 conversion reads two-octet units. Strict decoding refuses an unpaired surrogate, lossy decoding emits U+FFFD, and an encoding iterator borrows its UTF-8 source. [Text operations and limits](../std/coverage/TEXT.md)

A literal match iterator retains its two exact shared string views in a paired record. Each result belongs to the haystack alone and may be used after the iterator and the pattern are released. Forward and reverse iteration independently choose disjoint matches and report offsets relative to the original haystack view. An empty literal visits every Unicode scalar boundary once. Once exhausted, the iterator stays exhausted while it retains its two input loans. [Runnable result lifetime](examples/utf8-match-outlives-pattern.vive)

A literal split cursor retains the same two ordered roots. Each result borrows only the haystack. A bounded cursor may return its entire remaining view as its final item. Even a zero-limit cursor retains the pattern until the cursor is dropped. [Executable remainder example](examples/utf8-split-outlives-pattern.vive)

### Quoted byte arguments

In typed storage, an ordinary synchronous `call` can pass a double-quoted argument to a `bytes` parameter. The callee receives an immutable view over exactly the decoded bytes. The view adds no terminator. `""` supplies a view of length zero. Spaces, `#` and angle brackets inside the quotes are data. Unescaped characters use UTF-8. The escapes `\"`, `\\`, `\n`, `\r`, `\t` and `\0` denote a double quote, a backslash, LF, CR, tab and NUL. `\xHH` supplies one byte from two hexadecimal digits and can represent a value outside UTF-8.

For example, `call ascii_prefix text 0 "<window" 1 matched ?` supplies the seven bytes of the pattern without adding a parameter to the enclosing procedure. The callee may pass the view to further synchronous reads. A `mutbytes` formal rejects the literal. The existing backing rules also apply when a callee validates its input locally. A literal cannot stand in for the incoming descriptor of a position rooted in another view. [Checked byte-input example](../bench/byte-inputs/aliases.vive)

### Positions in immutable bytes

A private record can anchor its fields directly to an incoming immutable byte descriptor. For example, `private record Utf8Bytes anchored bytes size:word` permits a local or formal `pos:Utf8Bytes@data` when `data:bytes` is live. The record holds its declared fields. The named dependency adds no pointer or runtime identity test. A library can validate `data` before it constructs `pos`; its validation determines what callers may infer from that value. [Checked UTF-8 client](../bench/utf8/raw-view.vive)

A private position may also name an external `mutbytes` descriptor. For example, `private record RecordSpanMut anchored mutbytes base:word count:word width:word` stores three words and borrows its exact named byte slot. At most one such position on that descriptor may be live at procedure entry, on either ordinary return, or after construction. While the position lives, the descriptor cannot be written directly or forwarded to a mutating procedure that does not receive the position. A checked transition can consume one position and return another on the same descriptor. Distinct descriptors can each have their own position. A synchronous read-only byte call may inspect checked subranges while the position remains live. The comparator's noescape promise belongs to the granted host implementation.

A provider can restore an incoming mutable position after lending a
window rooted in its exact descriptor. The following procedure opens
the position, lends one byte at the saved offset and restores the
position on either exit.

```vive
private record Position anchored mutbytes x:word
fn lend edit data:mutbytes edit pos:Position@data -> child:mutbytes@data
  with edit pos as x
    bytes.window child data x 1 ?
```

Access through `data` is suspended for the lifetime of the mutable
child. After the last use of `child`, the caller can pass `data` and
`pos` together again. Constructing a fresh mutable
position requires sole access to the descriptor.
[Window and position lifetime checks](../bench/mutable-records/check_safety.py)

The [fixed-record library](../std/record_span.vive) checks the start, positive stride and record count by division before creating a position. Its swap validates both indices before changing any byte and exchanges complete records, including padding. Byte access stays within the descriptor. [Record bounds](../bench/mutable-records/Bounds.lean) · [Rejected alias and projection cases](../bench/mutable-records/check_safety.py)

If a position is live on entry to a call or on either exit, the caller MUST pass its named byte root as a bare slot. For a paired position this rule applies separately to both roots. A projection such as `data[offset,count]` names a window within the slot. The callee may validate that window and return an ordinary scalar while its position stays local. An independently projected argument may also accompany a bare root. The position cannot cross a call under a projected root, even when runtime lengths happen to match. A temporary immutable borrow from `mutbytes` may be consumed within a helper that returns a scalar. That temporary immutable borrow cannot anchor a position in the caller declared `anchored bytes`. A position declared `anchored mutbytes` follows the exact descriptor and exclusive transfer rules above. [Paired client](../bench/utf8/paired-views.vive) · [Call preparation proof](../bench/utf8/Positions.lean)

For example, the suffix `61` of `FF 61` is valid UTF-8. Using its validation result for the entire input would incorrectly admit the leading `FF`. Conversely, the whole sequence `C3 A9` is valid, but its one-byte suffix starts at a continuation byte. Both calls are rejected during checking. [Suffix used as parent](../bench/utf8/projected-open.vive) · [Parent used as suffix](../bench/utf8/projected-read.vive)

<a id="bounded-byte-positions"></a>
#### Rows and cursors over borrowed bytes

A byte plane describes rows in one borrowed descriptor. Construction
checks that each row fits, including its declared readable padding.
The logical width is at most the readable width. A zero row count
gives an empty plane. A zero readable width gives each row an empty
footprint. Row access requires an index below the row count.
`byte_plane_row` lends the logical bytes, and `byte_plane_readable`
lends the readable bytes. In a mutable plane, `byte_plane_row_mut`
grants write access to the logical bytes. `byte_plane_mut_readable`
grants read access to the padded extent. Pitch may be negative, so
logical row zero can start at the highest row address.
[Plane library](../std/byte_plane.vive) · [Rectangle copy](../std/strided_copy.vive)

A `Cursor<Unit>@data` stores the unread interval `[first, stop)` on the
exact byte descriptor `data`. Opening requires ordered endpoints within
the input length in the selected unit. `byte_cursor_open` counts bytes.
`bit_cursor_open_be` and `bit_cursor_open_le` count bits from the high
and low end of each byte, respectively. Bit lengths must fit in a word.
A byte read returns a window rooted in `data`. A bit read accepts
widths from 0 to 64 and returns the field in a word. Its result at width
zero is zero, including at the end of the interval. A peek leaves
both endpoints in place. A read or consume advances the first endpoint
only after the entire operation succeeds. Its `_back` form removes a
suffix, preserving the field's bit order. A refused operation preserves
the unread interval.

`cursor_fork` creates an independent trial over the same interval. Drop
it to abandon a speculative parse. `cursor_commit` adopts the trial's
interval and consumes the trial if its interval fits inside the
parent's current interval. The unit and exact descriptor must match.
Both cursors survive refusal, including when the parent advanced past
the beginning of the trial.
[Cursor library](../std/cursor.vive) · [Two-ended reads and trial commit](../bench/bit-reader/cursor.vive)

## Validity and references

#### Two mutable children of one buffer

A storage caller can lend one live `buffer<T>` to a checked procedure synchronously. `Vector<T>` resolves to that same buffer type. The caller spells the operation once, as in the forwarded library example.

```vive
split.call forward_siblings<T> root mid li ri first second reverse outcome -> restored restored
```

The callee MUST take exactly two leading live `mutslice<T>` formals with the same element type and retain both in their own parameters on both ordinary exits. The caller supplies the root, the cut, then the ordinary arguments in declaration order. The cut counts initialized elements. A cut greater than the live length MUST take the refusal edge before entering the callee. Otherwise the first child covers `[0, mid)` and the second covers `[mid, len)`. Either can be empty. Each child uses indices relative to its own start. [Direct caller and callback](../bench/typed-slice-loans/lexical/halves.vive) · [Forwarded caller](../bench/typed-slice-loans/lexical/forward_pair.vive)

The standard library uses these child calls for chunk endpoints and mutable slice visitors. Endpoint widths are checked runtime words. A pair visitor receives its children in source order. An indexed clone can read one checked child while its policy edits the other. The source remains borrowed, the destination retains completed edits on refusal, and a read of the destination still excludes a mutable call on it. [Chunk endpoints](../std/slice_chunks_mut.vive) · [Clone into a mutable child](../std/slice_clone_by.vive)

A callback can lend one of its live children to a second checked callback with `split.call visit child cut ...`. The cut counts from that child's start. If the parent starts at `first` and has length `count`, a valid cut produces the adjacent ranges `[first, first + cut)` and `[first + cut, first + count)` in the original backing. A cut greater than `count` MUST refuse before the second callback starts, even when the same cut fits the root. Zero and `count` are valid. The caller regains the parent on either ordinary exit. Earlier completed edits stay committed. A nested split may lend one child while a shared view of its sibling remains live. It must refuse overlapping mutable access at check time. [Nested caller](examples/storage-nested-split.vive) · [Read across a nested sibling split](examples/storage-nested-live-view.vive) · [Checked span arithmetic](../Vive/Core/ExclusiveSliceBounds.lean)

A callback may pass one child or two distinct children to a statically bound method. Each selected implementation borrows precisely the ranges named in the call and returns those children to its caller on both ordinary exits. The same child cannot fill both arguments. A method cannot acquire the backing buffer by declaring a buffer parameter in place of a child. [Checked single-child binding](examples/storage-bound-child.vive) · [Distinct siblings](../bench/slice-chunks/mutable/pair-binding.vive) · [Resident edits inside two bound chunk visits](examples/storage-chunk-resident-edit.vive)

The callback can read a child's length with `slice.len` and exchange a live replacement for one initialized element with `slice.exchange`. Success transfers the displaced value back to the replacement slot. An out-of-range exchange refuses and retains the incoming replacement. Prior exchanges, including exchanges in the other child, stay committed. The caller regains its single root on either ordinary exit. Ordinary slots follow their declared exit dispositions and carry their resulting values. A `val name:word` formal uses a private word copy, so mutating that copy leaves the caller's word intact on either exit. [Element exchange](../bench/typed-slice-loans/lexical/replace_child.vive) · [Copied word](../bench/typed-slice-loans/exclusive/value-input.vive) · [Partial refusal](examples/storage-lexical-split.vive)

A checked callback can edit an initialized resident through `edit.call handler child index state ...`. The index counts from the child's start. An index outside the child takes the refusal edge before calling the handler. The handler is an ordinary checked procedure. Its first live parameter has the child's element type. That parameter and each supplied state parameter MUST stay live on both ordinary exits. On either exit, the child again owns the value the handler left in the selected slot. A refusal can therefore preserve changes made by that handler as well as earlier completed edits. The bounds check also applies to an empty child. A caller may retain a shared view of one checked child while editing the other. A read of the destination child or the whole backing excludes the edit. [Both exits and a child-relative bound](examples/storage-resident-edit.vive) · [Scoped slice operations](../std/slice_edit.vive) · [Resident restoration proof](../Vive/Core/ExclusiveSliceBounds.lean)

Inside the callback, `slice.view dst child` opens a shared `slice<T>` over exactly that child's initialized range. Index zero is the start of the child. An empty child produces a zero-length view. The operation uses the ordinary success and refusal edges of `slice.open`. A successful open fills `dst`. A refused open leaves it vacant. The callback may pass the shared slice to an ordinary synchronous helper.

The view and its derived references keep the split buffer live. A checked worker may edit, swap, reverse or split only children disjoint from that read. Access to the same child or to the whole buffer requires the read to end. At a control-flow join, an ambiguous read continues to protect the backing. Reading a child’s saved length leaves resident values untouched. A view of the hidden backing cannot be returned from the scoped callback using `slice<T>@child`. [Read the right child, then swap](examples/storage-mutable-child-view.vive) · [Write through a sibling with a live view](examples/storage-live-sibling-view.vive) · [Returned view](../bench/slice-bound-sort/rejected/escape-view.vive)

A storage caller can lend two nonadjacent ranges of the same buffer or existing child with `ranges.call callback parent a b c d tail...`. The callee takes two leading mutable children and keeps both on either exit. Its first child denotes `[a,b)` and its second child denotes `[c,d)`, each relative to `parent`. Before entry the compiler checks `a ≤ b ≤ len(parent)`, `c ≤ d ≤ len(parent)` and either `b ≤ c` or `d ≤ a`. The callback receives its children in request order. Invalid or overlapping requests refuse before a visitor can touch either range. The library’s `slice_split_first_mut` and `slice_split_last_mut` pass the singleton endpoint first and the disjoint remainder second. An empty input refuses before the callback. Empty ranges at either edge are valid. An empty range inside a nonempty neighbor overlaps it.

Once admitted, both children use the same checked operations and sibling-loan rules as a split. The caller regains its parent on success and ordinary refusal, including any edits the visitor completed. [Whole-buffer and interior-child example](../examples/checked-range-pairs/words.vive) · [Sibling read](../examples/checked-range-pairs/borrowed-sibling.vive)

`slice.swap child i j` exchanges two complete residents of the same mutable child. Both indices count from that child's start and must be below its length. An out-of-range index refuses before either resident moves. Equal valid indices leave the child unchanged. Success preserves the backing, capacity and all residents outside the child. It also preserves the identity and disposal duty of each exchanged value. The library uses this operation to reverse a child without taking ownership of its sibling. [Swapping and reversing children](../bench/typed-slice-loans/lexical/swaps.vive) · [Reference machine proof](../Vive/Core/ExclusiveSliceBounds.lean)

An ordinary `call` inside the callback can forward one live child to a one-child procedure or the two distinct live children to a two-child procedure. The order of the two actuals determines their roles, including when a helper reverses them. An independently forwarded sibling remains live in its calling frame. Passing the same child twice, supplying the parked root again as an ordinary owner, moving a child into a local or returning it as a new value MUST refuse. A child formal cannot be a foreign procedure's entry. Authored calls retain their original module visibility, and generated exchange workers and split wrappers are private. The checked declaration query exposes the authored child roles. These rules cover synchronous storage calls. [Repeated-child refusal](../bench/typed-slice-loans/lexical/repeated_child.vive) · [Parked-root refusal](../bench/typed-slice-loans/lexical/wrong_root.vive) · [Escaping-child refusal](examples/storage-lexical-split-escape.vive) · [Reference-machine proof and its premises](../bench/typed-split/machine/README.md) · [Compiler source and conformance](../../docs/spec/results/core-lexical-split.json)

<a id="vc-006"></a>
### VC-006 - Liveness is not validity

The retained-reference model names the issuing realm, bank, generation, offset and access mode. Replacing an allocation invalidates old references; moving the same allocation preserves identity. Siblings without authority cannot gain it from copied descriptors. Arena and key models have explicit validity and exhaustion rules.

These are named model/API guarantees. Ordinary `word` is not automatically a checked reference or index witness, and the ordinary source grammar does not expose every retained-reference operation. A Surface connector must retain or establish the particular validity fact it uses.

## Typed records and storage

A header `private resource Name field:Type ...` declares an ordinary resource
with defining-module construction/deconstruction. The declaring module MAY pack
and unpack it. An importer MAY transfer its opaque value but MUST NOT pack or
unpack private fields. Public declaration metadata reports the type as a resource
with `constructible: false` and no readable fields; the within-module projection
may expose its exact fields and construction. All ordinary resources already
require their defining origin for pack/unpack, whether or not the optional private
prefix is present. The correction does not introduce a new opacity rule. Resource
disposal duties do not become implicit memory drop. The focused parser/privacy controls are in
[private resource headers](../tests/integration/private_resource_headers/ADOPTION.json).
The dispatch correction changes source admission, not checker/ABI/proof rules.

<a id="vc-007"></a>
### VC-007 - Values compose their duties

Surface S-RECORD-012 now uses existing private resource declarations, typed slots,
pack/unpack and ordinary consuming calls for bounded local one-owner products.
Its generated finish delegates to the child's checked terminal. This adds no
Core instruction, checker rule, host ABI or proof claim; Source metadata guards
and exact binding custody remain Surface obligations. The bounded normal-CLI
qualification at `f4d13eec2` passes both emitters through Reference and pointer/
value native roots, including separate admitted faults and static actors.
These finite observations do not prove general native refinement.

The separate [Source consumed-terminal-error gate](../../surface/tests/records/owned-wrappers/source-terminal-errors/STATUS.md)
uses the existing exact buffer-consuming terminal, with no physical result word.
Source singleton Ok0/Err0 reconstruction and trap cleanup preserve distinct
outcomes. This adds finite Source/Reference/native evidence, not a Core rule,
ABI change, terminal count or native theorem.

Surface S-RECORD-013 additionally passes one private owned product to a consuming
Source helper. It uses the existing typed Core call and per-exit occupancy rules;
ordinary Source Err0 stays a successful Core result transport. Callee wrapper/
child cleanup and the shared procedure's terminal failure label are separate
Surface lowering obligations. The finite qualification at `ea8771b75` exercises
both emitters and native carriers; no Core operation, ABI or proof rule changes.

Surface S-RECORD-014 uses existing `move source destination` and checked vacant
owner result formals for direct private wrapper returns. Success transfers that
result; failure leaves it vacant after consuming the input duty. This adds no
Core instruction, host ABI or proof. The existing frame checker remains the
admission boundary; Source result binding and cleanup are frontend obligations.
The finite normal-CLI qualification at `5617725a0` observes both native carriers
without adding a Core/native theorem.

Surface S-RECORD-015 additionally selects an ordinary raw child take input and
an exact child-matching private product result. Existing typed calls, move and
vacant result slots already express this transfer. Source metadata evaluation,
pre-/post-pack cleanup and success-only result binding remain frontend
obligations. No Core code, operation, ABI or proof rule changes; the existing
interface review remains applicable.

Surface S-RECORD-016 converts distinct private products by ordinary typed
unpack/pack and move, with the same exact Source child nominal. Each Core product
keeps its own nominal and layout; no representation cast is admitted. Existing
frame occupancy rules check the child transfer and vacant result. This adds no
Core instruction, ABI or proof rule; Source exact-family selection and staged
cleanup remain frontend obligations under the unchanged interface review.

Surface S-RECORD-017 forwards an existing private typed call directly into its
returning procedure's distinct vacant owner output. Ordinary call occupancy and
per-exit masks apply; failure cannot publish a product. No Core tail-call
instruction, optimization guarantee, host ABI or proof change is introduced.
Source argument ordering, remaining duties and origin-profile restrictions are
frontend obligations; the existing Core interface review remains applicable.

Surface S-RECORD-018 uses an ordinary private typed variant for a factory result:
its selected Ok payload is an exact resource product, while Err contains a word.
Both represented Source outcomes occupy the result on Core success; failure
leaves it vacant. Existing injection/matching and frame occupancy carry the duty;
no copied-word owner transport, Core instruction, host ABI or proof rule changes.
Source factory/arm cleanup and numeric guards remain frontend obligations. The
handwritten prerequisite at `fd3906f33` passes three Reference/six observations
per native carrier and a precise leaked-payload refusal; this does not establish
Source compilation or general native refinement. The separate Source gate at
`b826f28cc` exercises both frontend emitters through Reference and both native
carriers, retaining its original, static and informed-fault cohorts separately.

Surface S-RECORD-019 retains one typed private variant in a local place, then
consumes it by matching. Trap cleanup matches that same carrier: its Ok product
is passed to the existing finish worker, while Err discards its word only.
Existing frame occupancy checks require the selected payload destination vacant
before matching and the product occupied before terminal entry. A wrong Err-arm
terminal on the absent product must reject. Word scratch normalization and
restoring the outer failure continuation are frontend obligations. No Core
operation, ABI, source-review or proof rule changes are introduced. The bounded
Source gate at `883cf08c7` passes both CLI emitters through Reference/native and
retains checked Err-branch structure plus precise wrong-arm Core refusals; it
does not count native terminal calls or establish a native theorem.

Surface S-RECORD-020 consumes an incoming typed private variant on both call
exits. Existing Core formal occupancy and transfer rules express that signature;
no word tuple, new ABI or instruction is introduced. Caller guards precede
transfer, while callee entry uses the same conditional variant cleanup as local
storage. Source exact-contract selection, argument order and restoring the
procedure failure root remain frontend obligations under the existing interface
review. The bounded Source gate at `3523a9d2c` passes both CLI emitters through
Reference/native; caller and callee cleanup sites have separate structural and
wrong-arm refusal controls. Carrier returns and public transport are not implied.

Surface S-RECORD-021 additionally moves a same-contract named private carrier
into the vacant typed result place. Existing move/occupancy checks enforce source
consumption and destination initialization; failure leaves the result vacant.
Conditional caller cleanup is installed only after success. The fixed Source gate at9026e600a passes12Reference/24pointer/24value observations
and six static actors through existing Core. This is finite connector evidence,
not a new Core operation, ABI, source-review or native-proof rule.

Surface S-RECORD-022 uses existing typed variant selection to propagate a fresh
private factory result. Ok transfers the product into a vacant binding; Err
checks and returns only its scalar error through the enclosing word Result.
Factory failure stays the existing trap. Source must prove other duties settled
on early error. The fixed Source gate atd5d0c0ba7 passes12Reference/24pointer/24value and six
static actors through both CLI modes. No Core operation, public ABI, source-review
or proof rule changes follow from these finite connector observations.

Surface S-RECORD-023 flattens bounded copyable metadata records into the existing
maximum four word fields beside one buffer child. Logical record identity and
leaf guards remain Source responsibilities. Existing private product workers,
call occupancy and terminal delegation are reused; scalar-only worker text is
unchanged. The fixed Source gate at45fbe5010 passes16Reference/32pointer/32value,
six static actors and separate admitted metadata-routing faults. No Core
representation, operation, public ABI or proof rule changes follow.

A record or variant can declare `derive copy forget`, or either use separately. The checker derives the requested permission from its fields or all case payloads. A generic declaration inherits conditions only on the parameters its representation uses. `dup dest src` requires copying. If `dest:T` and `src:ref<T>`, it copies the referenced value. Dotted operands follow the same type and visibility rules. Overwriting an occupied place, `clear`, and leaving a local in scope on an ordinary exit require permission to forget its contents. Explicit disposal, mandatory settlement and permission to cross a worker boundary have their own rules. A nominal wrapper around a word can grant the same uses as a word. A resource with the same bits still requires settlement.

The checked optimizer can omit a compaction keep’s vacancy check when every incoming path establishes a hole. Calls can replace their argument slots on either exit. A known write footprint outside the cursor preserves its vacancy count. An instruction without a write summary can preserve the count when its operands exclude the cursor. The transfer applies to every element type. [Vacancy analysis](../Vive/Core/Optimize/Compaction/Vacancy.lean) · [Reference proof](../Vive/Core/CursorVacancy.lean)

`policy proc` gives a statically selected operation an ordinary default body. The owner of a nominal policy can bind an exact implementation with the same argument and outcome types. A primitive receiver can be bound in the method's defining module. Finite specialization resolves the selected call. The standard hash policy uses independent hash and equality operations bound to the same receiver. Equal keys must produce the same digest.

Core infers generic requirements from reachable operations and author-declared bounds. `ref.hash` on `ref<T>` requires `key(T)`. A comparison through shared references requires `ord(T)`. For a record with a declared ordering projection, only the selected fields contribute ordering requirements. An explicit drop contributes an unconditional disposal duty. An ordinary error exit follows its declared frame. A fault unwinds the live caller slots that were kept across the call. When an open callback determines whether that fault can occur, the disposal duty carries the callee and its type arguments through every forwarding call. A non-faulting selection discharges the duty. A faulting selection requires a disposer for each retained resident. An external query can report a visible condition in the optional `ifFault` field of `dispose`. [Expected declaration JSON](../bench/static-methods/conditional-duties.json) Worker transfer and incoming joined reads contribute mobility and shared-element requirements respectively. Calling an abstract method requires a binding for its concrete type tuple.

An ordinary call substitutes its actual types into the callee's requirements. Recursion propagates requirements seeded by a use, so a cycle that only forwards an argument leaves that argument unconstrained. Explicit `:key` and `:ord` bounds also apply when the body leaves the parameter unused. A declaration query exposes the residual requirements. A fixed nominal receiver contributes its implementation’s duties through ordinary forwarding calls. If an exact override could still win, the query names an application to check once its types are concrete. An external query names the public caller when the choice is private. A query inside the defining module can name the private method. Core checks the concrete body selected for that tuple and enforces the author's declared bounds. All binding selection happens before native emission. [Checked declaration interface](../design/checked-declarations.md)


A checked storage procedure can export live words and shared byte views to Rust. Its locals and named results must be words. The host keeps ownership of the bytes for the call. [Borrowed field example](examples/borrowed-fields.vive)

A shared slice exposes its emptiness and borrows its original first or last resident. Both endpoint queries refuse on an empty slice. A projected-key binary search compares borrowed keys and advances the pending probe for the same slice. [Slice endpoints](../std/slice.vive) · [Search protocol](../std/slice_search_by.vive)

The [shared slice library](../std/slice_match.vive) supplies membership, prefix and suffix tests, prefix and suffix stripping, and a nondecreasing-order check. The first five use the element’s checked key equality. The order check uses borrowed comparison. A successful strip returns a shared remainder anchored to the data slice, including an empty remainder. A mismatch refuses before opening the result. [Loan rules](#vc-005)

Core storage declarations support nominal records, opaque resources, transparent type aliases, generics, initialized-prefix `buffer<T>`, sparse `slots<T>`, the scoped views in VC-005 and joined workers with whole mobile captures. Protocol instructions require their file-local library imports and declared grants. General escaping references and user-defined implicit destructors remain outside this profile.

A record can own descendants of its own type. For example, `Node<T>` can store `children:slots<Node<T>>`. An initialized buffer, sparse slots or a compaction cursor stores a fixed-size descriptor. The size of that descriptor is independent of the element type. A user-defined record around such storage has the same property for any parameter it stores only behind a descriptor. Storing a record inline still requires the complete size of its inline fields. A cycle requiring its own size is rejected.

The reachable field types must also have finitely many specializations. Recursive declarations can forward or permute their parameters or choose a concrete type. A parameter that returns to itself under a new type constructor on each trip around a cycle is rejected. Removing a child from an occupied slot transfers its existing ownership. A refused take preserves the parent, and dropping a disposable parent releases each remaining live descendant with its ordinary field and element disposal rules. A resource in any reachable field retains its explicit settlement duty. [Stored child example](examples/recursive-stored-record.vive) · [Expanding type rejection](examples/recursive-expanding-record.vive)

Native disposal visits live elements of recursive stores in their ordinary reverse order. The generated traversal allocates no memory and uses stack space bounded by the concrete type layout, independently of the number of live descendants. A registered host destructor receives its original element address. [Iterative construction and disposal](../bench/owned-vector/recursive.vive)

#### Static procedure bindings

A typed-storage library can declare a generic procedure signature with `method`. Its first type parameter selects a nominal policy. In that nominal’s defining module, `bind` can associate a complete tuple of concrete type arguments with an ordinary concrete procedure. The procedure is resolved in that module’s lexical scope, so its author may keep it private. Different modules can use the same private procedure name for their own policies.

```vive
method compare_by<P,T> in policy:ref<P> left:ref<T> right:ref<T> order?:Ordering ok = order err =
bind compare_by<Ascending,word> rank
```

A nominal receiver can also supply one implementation for all remaining type arguments. For example, `bind compare_by<Ascending,_> rank_by_value` forwards the element type to `rank_by_value<T>`. The first argument must be a fully specified nominal type. Every following position is `_`, and the implementation declares one parameter for each in order. An exact tuple takes precedence regardless of declaration order. A second receiver binding for the same nominal type is an error.

At a reached call, the forwarded types must satisfy the selected implementation’s declared bounds and its inferred requirements. This includes the duty to settle a live local when returning. An exact implementation can settle a resource that the receiver’s generic implementation would implicitly discard. Calls through generic helpers and separately compiled packages follow the same rule. Recursive calls must have finitely many instances. Matching the complete receiver fixes its parameters for that edge. A parameter that can still grow around a cycle is rejected. [Resource settlement](../bench/static-methods/receiver.vive) · [Finite receiver](../bench/static-methods/finite-receiver.vive) · [Unbounded free argument](../bench/static-methods/unbounded-receiver.vive)

The implementation must match the substituted argument types, entry occupancy, occupancy on both ordinary exits, by-value inputs and returned borrow origins. Formal names may differ. Binding the same method and type tuple twice is an error. A generic caller can leave the implementation open. Every reachable call from a concrete procedure must resolve, including through a generic helper. Normal `call` inference selects the tuple from the arguments whenever it can. Native code calls the selected procedure directly. Reference evaluation selects the same implementation. Resource and worker checks follow the concrete target’s effects, including through generic calls.

An ordinary generic procedure can also use `bind`. Only its defining module may supply a specialization, and the concrete implementation must belong to that module. The complete tuple may contain built-in types. For example, `bind score<word> word_score` selects `word_score` when `score<K>` is instantiated with `word`. Every other permitted tuple executes the generic body. The same signature, ownership and duplicate-binding rules apply. The declaration query presents the ordinary generic signature to callers. The implementation may produce different values or refuse on different inputs. The library author is responsible for behavioral promises such as sort stability. [Library and client](../bench/static-methods/default_client.vive)

A method may declare one or two leading live `mutslice<T>` formals. Its concrete implementation MUST declare the corresponding mutable children and preserve them on both ordinary exits. A valid binding can call other checked child procedures and use child-relative edits. Calls through different nominal policies may select private procedures with the same name in different modules. The declaration query reports the authored child types and the concrete policy tuples. [Mutable chunk policy](../std/slice_chunks_mut.vive) · [Two private implementations](examples/storage-bound-child.vive)

A declaration query reports exact tuples in `methodBindings`. A method with receiver bindings also reports `methodReceiverBindings`, with each receiver type and its `keyParams` and `orderParams` in the method’s public parameter names. The binding grants callers access to the method while the implementation keeps its declared visibility. The library’s [slice ordering operation](../std/slice_order_by.vive) uses this facility to compare borrowed residents with a caller-owned policy. A successful comparator returns the [Ordering](../std/ordering.vive) type defined in the standard library. Its only values are less, equal and greater. Use `order_refs` for structural order, `order_words` for unsigned words, or the three named constructors. `order_code` consumes the result and returns 0, 1 or 2 respectively. External modules cannot pack an arbitrary word into an Ordering. A comparator’s ordinary refusal leaves the sorted-result slot vacant.

A lexical mutable child can use its element type’s declared order. `slice_sort` is stable. `slice_sort_unstable` sorts in place. `slice_select_nth_unstable` places the element of the requested zero-based rank in its sorted position and partitions the child around it. An out-of-range rank refuses before moving any resident. Each move carries the complete resident, including owned fields outside the ordering projection. The sibling retains its original order. [Library](../std/slice_natural_order.vive) · [Executable example](../bench/slice-bound-sort/natural-order.vive)

The [cached-key slice helpers](../std/slice_stable_by.vive) bind `cache_key<P,T,K:ord>`. Projection runs at most once per resident; a child of length zero or one requires none. `slice_sort_by_cached_key` uses normally disposable keys. `slice_sort_by_cached_key_with_settlement` instead binds `settle_cached_key<P,K:ord>` to a procedure that consumes its key on both ordinary exits. It settles every acquired key even if one settlement refuses. Both variants finish key disposal or settlement before the first resident moves. Projection, scratch-allocation and settlement refusal preserve the original child and encounter order. These are ordinary library calls under the existing static binding, borrow and outcome rules. The key needs borrowed ordering, without a structural-key requirement. [Independent Rust, ownership and allocation checks](../bench/slice-bound-sort/README.md)

Procedure names must be unique within their defining module. Public procedure names must also be unique across the linked program. A call or byte-map mapper first resolves to a declaration in the calling module and otherwise to a public declaration. Independent modules may reuse the same private procedure name, including for generic helpers, tables and trusted foreign leaves. Native export of a foreign leaf requires authorization for its declaring module and uses its declared C symbol. [Cross-module checks](../bench/foreign/private_names.py)

```vive

record Reading sensor:word samples:owner
type Vector<T> = buffer<T>

proc forward<T> in item:T output?:T ok output err -
  move item output
  return ok
end
```

Typed headers use `name:Type` for a live input and `name?:Type` for a vacant slot. Exit lists name live arguments, without repeating their types. `=` retains the live inputs and may append additional argument names: `ok = result` also returns the initially vacant `result` argument. All names must exist and be unique; locals cannot become return arguments. `locals name:Type ...` precedes instructions/labels and declares vacant locals. Procedure and record names use explicit `<T,U>` parameters; a `K:key` procedure bound permits structural key operations, while `T:ord` permits comparison through shared references. A call supplies its physical arguments. It can spell the entire type list, as in `call vector_push<Reading> vec item -> yes no`, or omit it when the declared types of its slots determine every parameter. Inference matches corresponding type constructors. Nominal types must have the same name and argument count, and every occurrence of a parameter must agree. A vacant output of type `buffer<word>` can determine `T` for a formal `buffer<T>`. A parameter absent from all formals needs an explicit argument, as in the [byte-window `read_pair<word>` call](../bench/byte-windows/native.vive). Conflicting slot types reject the inferred call. Both forms check the type bounds, slot occupancy, visibility and aliasing.

In a checked storage procedure header, `val name:word` accepts a live word. At entry, the body receives a private copy under the declared name. The body may overwrite or drop the copy. A jump back to the first source label continues with the current copy. On `return ok` and `return err`, the caller keeps the original word even when the exit list omits it. Other formals follow their declared write-back and occupancy rules on each exit. A literal or a repeated actual still requires every receiving position that uses it to satisfy scalar-input admission. Vacant inputs and foreign declarations cannot use the marker. Other admitted
types require their existing checked copy permission; a noncopyable byte view
or owner cannot acquire that permission from `val`. This is the existing copy
contract, not a new type restriction or an implicit duplication of custody. [Mixed calls, loop and generic examples](../bench/scalar-inputs/value-bindings.vive)

A literal or repeated scalar actual may pass through an immutable host-read
helper when the checked call-graph certificate proves that every receiving
scalar slot preserves its value and occupancy. Host `field` and `get` may
replace only their declared destination; `str-eq` replaces no slot. The
certificate uses that destination footprint on both ordinary edges, including
out-of-bounds `get` refusal. A host read is not a write to its scalar index.
Actual non-`val` argument writeback remains excluded from this certificate;
editing a `val` private copy is a distinct case. The current conservative rule
also rejects transient write-then-restore bodies. [Focused contracts and
qualification](../bench/scalar-inputs/host-reads/README.md)

The reference preservation proof follows the existing host-frame theorem and
checks complete slot value and occupancy along the modeled history. This
admission precision adds no public ABI, host schema, purity, lifetime or native
correctness guarantee. Foreign, descriptor/window and scalar eligibility rules
retain their separate restrictions.

Nominal type equality includes every ordered type argument, recursively through records, buffers, slots and references, even when an argument has no stored field. `Ty.beq_iff` connects the checked equality test to complete type equality. Given the resolver's actual-slot list correspondence, `checkCallArgs_named` proves that an admitted named argument has the complete declared type and its actual slot occurs exactly once. This concerns type identity and argument admission, not foreign-provider behavior or general protocol completion. The pending-read library uses distinct `ReadJob<ActiveRead>` and `ReadJob<CancelRequested>` types with the same one-word representation; structural System frames retain the separate limits in VC-011.

The separate final `?` token propagates an ordinary refusal under [VC-003](#vc-003); it is distinct from the `?` inside a vacant slot declaration such as `result?:word`. For example, a failed read below returns with `value` vacant and `src` retained. A successful read continues to `return ok`.

```vive
proc read_header in src:bytes value?:word ok = value err =
  bytes.read value src 0 u32be ?
  return ok
end
```

Use an explicit failure label when a refusal needs cleanup, recovery or another result. The [executable propagation fixture](../tests/integration/source_forms/README.md) covers retained and consumed owners, rejected exits and fault unwinding.

Typed word operands accept decimal or `0x`/`0X` hexadecimal literals below `2^64`. Hexadecimal literals require at least one digit and do not permit underscores. This does not extend the separate ordinary System operand or exit grammar.

A typed call may pass such a word literal to a live, certified read-only `word` parameter. The same live `word`, `f32` or `f64` slot may fill multiple parameters when every receiving position is certified read-only. This applies alongside byte-window arguments and introduces no floating literal or implicit conversion. Outputs, owners, spans and typed references keep their existing rules.

The checker inspects the resolved Vive callee and every formal reached by forwarding a selected scalar. Joined dispatch chooses whether the workers start. It preserves every caller slot at that step. The checker follows both worker calls separately, so a worker that writes a selected scalar prevents that position from qualifying as read-only. Each receiving formal in an ordinary Vive body must be a live scalar. Every checked instruction must preserve its value and occupancy on both ordinary returns; a selected formal cannot occupy a byte-window descriptor position. Mutually recursive helpers may qualify when the complete reached set satisfies these conditions. Moving, dropping or writing the selected scalar, including a write that restores its initial value, prevents certification. A forwarding path may terminate at a trusted foreign leaf only when every selected occurrence is a by-value `word` retained on both ordinary exits. A consumed word or a floating formal does not qualify for this foreign rule. This preserves the original declaring-module grant; an ordinary forwarding helper grants no new authority.

For this certificate, shared `ref.field` and `ref.word` reads write only their destination slot. Borrowed `ref.eq` and `ref.cmp` conservatively include both operands and the result in their write footprint. An unrelated literal or repeated scalar input may therefore qualify across those operations when its complete checked forwarding closure preserves the selected slot on both ordinary exits. This grants no repeated-reference argument or foreign purity. The [borrowed-read fixture](../bench/scalar-inputs/borrowed.vive) admits repeated and literal inputs; its [refusal-edge write control](examples/scalar-borrowed-write-refusal.vive) rejects a write to the selected scalar on the refusal edge.

The checked footprint of `pack` and `unpack` includes the record slot and every field slot. A literal or repeated scalar input outside that footprint can remain certified across those operations and their checked forwarding closure. Moving or writing the selected scalar still prevents certification. Record movement grants no repeated-reference admission or whole-procedure purity. The [record-input fixture](../bench/scalar-inputs/inputs.vive) and [writeback controls](../bench/scalar-inputs/check.py) exercise this admission boundary.

At a direct trusted C leaf, a literal or repeated input is instead admitted when each selected formal is a live `word` retained on both ordinary exits. The word is passed by value; a word consumed on either exit still needs a distinct named caller slot. This same leaf condition may close an otherwise certified ordinary forwarding path; it neither substitutes for checking the intervening Vive bodies nor grants foreign authority. This scalar-input rule requires a live word retained on both exits and the leaf’s own declaring-module grant. The separate descriptor-transfer form is specified under [VC-013](#vc-013). [Direct-call example](../bench/scalar-inputs/foreign.vive)

Byte loads can replace only their successful destination, and byte stores change byte memory without replacing slots. Scalar indices/values may therefore qualify alongside byte windows without claiming purity or unchanged byte memory. The [scalar-forwarding proof](../Vive/Core/ScalarForwarding.lean), `ScalarInputs.preserves_slot`, preserves the selected slot's complete value and occupancy along actual checked reference histories, including either ordinary call return. It neither proves termination of recursive calls nor supplies a restored caller successor after a fault. Native rendering and host/provider obligations remain separate.

An ordinary call can pass a live word or a word literal as `input => result`. Each such argument receives a private word initialized before the call. On success, the final value of that word is assigned to `result`. On refusal this assignment is skipped, so a vacant result can stay vacant. Other arguments have their usual effects on either exit. Each named result destination must be distinct within the call. For example, `call weights cursor => weight ?` looks up a weight while preserving the cursor for the next iteration.

An ordinary call may name the same continuation for both results with
`call f args -> joined`. It has the same two edges as `-> joined joined`.
The caller must satisfy the ownership and borrow requirements on each edge.
A staged `input => result` publishes its writeback on success before control
reaches the label. On refusal the label sees the previous result.
[Staged call example](examples/shared-call-target.vive)

A live record or a shared reference to it can supply a `word` field. For example, `set dst row.header.size` reads the current size. Every field on the path must be readable from the caller's module. The checker applies the usual ownership and shared-borrow rules, and the temporary references end at the read.

An ordinary call takes field snapshots before transferring its inputs. In `call consume sample sample.key out ?`, the callee receives the key and may consume `sample`. A direct field argument requires the receiving word parameter to preserve its value on both ordinary exits. To capture a change, use `sample.key => dst`. The callee then works on a private word, and only success publishes it into `dst`. [Retained field value](examples/scalar-field-snapshot.vive) · [Private field rejection](examples/scalar-field-private.vive)

In a scalar `set` or ordinary call input, `name.extent` can refer to a local record field or to a named byte layout's declared size. If only one receiver is present, Core uses it. If the same name belongs to both, Core reports an ambiguity at that expression. Rename the local to use both, or use `ref.field` followed by `ref.word` to read the record explicitly. Byte-layout offsets in `bytes.read` and `bytes.write` retain their ordinary layout lookup. [Ambiguous extent](examples/scalar-field-extent-clash.vive)

For example, `call quotient value value out ?` reads `value` twice and writes the distinct `out` slot. `call quotient 0xffffffffffffffff value out ?` initializes a private word at entry. All occurrences of the same literal share that private word. Branches to the original first label skip its initialization. The result and refusal edges keep the callee's declared behavior. [Executable examples](../bench/scalar-inputs/inputs.vive)

`clz dst value` and `ctz dst value` count leading or trailing zero bits of a 64-bit word, returning 64 for zero. The operand may be a word register or literal. It is read before the destination is written, so the destination may reuse the input slot. These typed-storage operations write only their destination and retain the ordinary loan and scalar-call certification rules. System retains its existing `ctz` operation; this addition does not choose a Surface numeric default.

The ordinary library procedure [`bits_count_ones`](../std/bit_count.vive) counts the set bits of a word using existing wrapping word operations. It adds no instruction, numeric type or Surface default.

Typed storage also admits distinct `f32` and `f64` scalar types in procedure slots, records, resources and generic storage. They carry binary32 and binary64 representations; no decimal floating literal, implicit numeric conversion, automatic narrow storage or floating ordering/hash contract is introduced. A floating field prevents structural `key` admission; an `order` projection may omit it while comparing other admitted fields. These scalars have no disposal duty, while a containing resource retains its explicit settlement policy.

`fp.from_bits dst word` imports an exact representation. For `f32`, a word above `2^32 - 1` refuses with every slot unchanged; `f64` accepts every word. `fp.bits dst value` exports the representation into a word. Moves, aggregate/storage transfers, bit import/export and `fp.neg dst value` preserve payload bits; negation toggles only the sign. Inputs are read before an aliased scalar destination is written.

`fp.of_word dst word` converts an unsigned word; `fp.convert dst value` converts between different floating precisions. `fp.add`, `fp.sub`, `fp.mul` and `fp.div` take two floating operands of the destination precision; `fp.fma` takes three and rounds the exact product-plus-addition once. Arithmetic and conversions use round-to-nearest, ties-to-even with gradual underflow. A NaN-producing arithmetic instruction may choose any quiet NaN representation once; subsequent instructions observe its stored bits. No such choice applies to bit transport or sign changes. Division by zero and invalid floating arithmetic produce their IEEE values rather than an ordinary refusal. The reference interpreter uses exact integer intermediates and rounds the final result; it chooses a canonical arithmetic NaN.

`fp.sqrt dst src` takes one `f32` or `f64` value and writes a result of the same precision. Positive finite inputs round once to the nearest value, ties to even. Square root preserves both signs of zero and positive infinity. A negative nonzero input or a NaN yields a quiet NaN under the existing arithmetic observation rule. A precision mismatch fails source admission. [Signed-zero fixture](examples/sqrt-zero.vive) · [Mixed-precision rejection](examples/sqrt-mixed.vive)

The ordinary library helper [`i64_to_f64`](../std/int_float.vive) interprets all 64 input bits as a two's-complement signed integer and produces binary64 rounded to nearest, ties to even. It maps integer zero to positive zero and handles `INT64_MIN` through its modular magnitude. A narrower signed encoding must first be sign-extended to 64 bits. The helper uses existing word and floating operations; `fp.of_word` remains unsigned, with no new opcode or Surface numeric default. The [signed-bit fixture](../bench/ieee/signed64/bits.vive) and [independent conversion oracle](../bench/ieee/signed64/check.py) retain separate admission and execution evidence.

These operations run in the ordinary typed procedure graph with the existing custody, loan, call and refusal rules. `ScalarStep.frame` preserves memory and non-destination slots, and `ScalarStep.bitOnly` relates a bit-only step to the ordinary reference machine. These are model results, not a proof of emitted C, hardware arithmetic or floating-environment refinement. Native admission is described in VC-013.

`divmod quotient remainder dividend divisor else failed` computes unsigned word division and remainder together. The two destinations must differ and can be live or vacant word slots. Both inputs are read before either result is written, so a destination may reuse an input slot. A zero divisor takes the failure edge with both destinations unchanged. For a nonzero literal divisor, slot checking follows only the success edge. The refusal spelling is still required, and a named target must resolve. Read loans permit a word as input but prevent overwriting it as a result. The explicit two-edge form is `divmod q r a b -> done failed`.

`sext dst value width` interprets the low `width` bits as a two's-complement integer and sign-extends it to a 64-bit word. `sar dst value count width` shifts that signed value right by `count % width`, rounding toward negative infinity, and returns its 64-bit encoding. The width must be the literal `8`, `16`, `32` or `64`; values and counts may be word registers or literals. Operands are read before an aliased destination is assigned. These operations belong to typed storage and do not change the ordinary System word operations or choose a Surface numeric default.

```ebnf
storage-type = "word" | "owner" | "span" | "bytes" | "mutbytes"
             | NAME, [ "<", storage-type, { ",", storage-type }, ">" ]
             | "buffer<", storage-type, ">" | "slots<", storage-type, ">"
             | "ref<", storage-type, ">" | "slice<", storage-type, ">" ;
typed-slot = NAME, [ "?" ], ":", storage-type, [ slot-origins ] ;
slot-origins = "@", NAME, { "|", NAME } | "@", NAME, "&", NAME ;
storage-record = [ "private" ], [ "mobile" ], "record", GENERIC-NAME,
                 [ "anchored", storage-type, [ "via", NAME ]
                 | "paired", NAME, NAME ], { typed-slot }, NL ;
storage-resource = [ "mobile" ], "resource", GENERIC-NAME, { typed-slot }, NL ;
storage-opaque = "opaque", NAME, NL ;
storage-alias = "type", GENERIC-NAME, "=", storage-type, NL ;
storage-proc = [ "private" ], "proc", GENERIC-NAME, "in", TYPED-SLOTS,
               "ok", LIVE-NAMES, "err", LIVE-NAMES, NL,
               { storage-directive }, { STORAGE-LINE }, "end", NL ;
storage-foreign = "private", "foreign", "trusted", foreign-mode, "proc", GENERIC-NAME,
                  "c", C-SYMBOL, "in", TYPED-SLOTS,
                  "ok", LIVE-NAMES, "err", LIVE-NAMES, NL ;
foreign-mode = [ "threadsafe" | "transfer" ], "nounwind" | "nounwind", "noescape" ;
storage-parallel = "parallel", GENERIC-NAME, { NAME }, "|", GENERIC-NAME, { NAME },
                   "->", LABEL, LABEL, LABEL, LABEL, LABEL, NL ;
storage-directive = "locals", TYPED-SLOTS, NL
                  | "tabulate", ( "u8" | "u16" | "u32" | "u64" ), NAT, NL ;
table-width = "u8" | "u16" | "u32" | "u64" ;
table-row = table-entry, { table-entry }, NL ;
table-entry = WORD-LITERAL | BE-QUOTED-BYTES | QUOTED-BYTES ;
storage-table = [ "private" ], "table", NAME, table-width, NL,
                { table-row }, "end", NL ;
byte-layout = "u8" | "u16le" | "u16be" | "u24le" | "u24be"
            | "u32le" | "u32be" | "u48le" | "u48be" | "u64le" | "u64be" ;
storage-bytefields = "bytefields", NAME, WORD-LITERAL, byte-field, { byte-field }, NL ;
byte-field = NAME, ":", byte-layout, "@", WORD-LITERAL ;
storage-map = [ "private" ], "map", NAME,
              ( byte-layout, byte-layout | "inplace", byte-layout ),
              NAME, [ "with", "word" ], NL ;
storage-edges = "else", NAME | "->", NAME, NAME | "?" ;
```

`GENERIC-NAME` is an identifier optionally followed by angle-bracket parameters/applications. Whitespace within balanced type arguments is retained as part of that token. `WORD-LITERAL` follows the decimal/hexadecimal rule above. `TYPED-SLOTS` and `LIVE-NAMES` admit `-`; an exit also admits `=` followed by zero or more additional argument names. Type/application arity, bound satisfaction, imports, nominal privacy, borrow placement and uniqueness are checked. Inline fields must have finite size. Recursion through an owned storage descriptor is admitted when the reachable generic specializations are finite. The parser accepts bare `resource`, not `private resource`; its representation is automatically private to the defining module. An `opaque` declaration has neither source fields nor generic parameters, and does not accept a `private` prefix.

A shared reference or typed-slice result slot can append `@origin` or `@left|right` to its type. The origin names and their lifetime obligations are checked under [VC-005](#vc-005).

An `anchored` declaration MUST be a private ordinary record. The anchor names a storable referent, a direct `slice<T>` of a storable element type, or a byte descriptor (`bytes` or `mutbytes`). It cannot be a resource or opaque host type. The exact-view and placement rules are specified in [VC-005](#vc-005); the marker adds no stored reference, new container operation or implicit host grant. An anchored record requires one exact shared view; a paired record requires its ordered pair of exact views under `@left&right`. An origin union cannot replace either dependency. The mutually exclusive `paired` marker names two distinct single-view scoped fields and follows the private, unexposed-field restrictions in VC-005. The owning-host returned-loan boundary still requires its one shared receiver.

The two members of a private `paired` position may each be anchored to an immutable typed slice descriptor. Each member names its original slot, in its declared role. An equal or overlapping sibling descriptor cannot stand in for it, and either descriptor remains live on both outcomes while the position depends on it. The record stores its ordinary fields only. Generic slice join uses this rule to return a borrowed item from either the row or the separator while its pending slot retains both descriptors. [Executable example](../bench/slice-join/scopes.vive)

| Typed-storage family | Source operations and responsibility |
| --- | --- |
| Scalars | `set`, `add`, `sub`, `mul`, `xor`, `shl`, `shr`, `sext`, `sar`, `and`, `or`, `eq`, `lt`, `le`; wrapping words and checked comparison outcomes. `divmod` has two word results and a zero-divisor refusal edge. |
| Word selection | `select.eq dst a b yes no`, `select.lt`, `select.le`; choose a word without a source branch. All operands must be live, and are read before an aliased destination is assigned. |
| Structural moves | `move src dst`, `drop value`, `pack record fields...`, `unpack record fields...`; ownership moves rather than duplicates |
| Owned words | `owner.new`, `owner.from`, `owner.grow`, `owner.store`, `owner.load`, `owner.len`; checked allocation/index outcomes and non-consuming length |
| Initialized prefix | `buffer.init`, `buffer.reserve`, `buffer.shrink_to`, `buffer.len`, `buffer.capacity`, `buffer.put`, `buffer.take`, `buffer.exchange`, `buffer.swap`, `buffer.reverse_range`, `buffer.copy_within`, `buffer.copy_from_slice`, `buffer.extend_within`, `buffer.extend_from_slice`, `buffer.release_empty` |
| Compaction cursor | `compact.open`, `compact.len`, `compact.next`, `compact.next_back`, `compact.keep`, `compact.last`, `compact.close`; retain selected elements and close contiguous live storage |
| Sparse owned slots | `slots.init`, `slots.reserve`, `slots.len`, `slots.capacity`, `slots.find`, `slots.mask`, `slots.has`, `slots.put`, `slots.take`, `slots.move`, `slots.move_within`, `slots.rotate`, `slots.release_empty` |
| Scoped access | `slice.open`, `slice.len`, `slice.get` for typed ranges; `span.open`, `span.len`, `span.load`, `bytes.len`, `bytes.load`, `bytes.read`, `bytes.store`, `bytes.write`; `ref.local`, `buffer.borrow`, `slots.borrow`, `ref.field`, `ref.word`, `ref.len`, `ref.load` under VC-005 |
| Keys | `value.hash dst key`, `value.eq a b`, `value.cmp dst a b`, `ref.hash dst key`, `ref.eq dst a b`, `ref.cmp dst a b`; content semantics, never descriptor/address identity |
| Calls/control | `call f<T> args...`, `jump`, `return ok/err`, explicit `fault` and `parallel` with two checked workers and five continuations. [Worker outcomes](#vc-008) |

Each fallible typed operation requires checked success/failure successors: `-> yes no`, `else no` with success at the next instruction, or the final `?` shorthand. An infallible operation cannot use `?`. A failed insertion retains the original element and storage. A `buffer<T>` owns its initialized prefix; `slots<T>` owns each occupied cell. Moving between sparse slots checks source/destination before altering either. `buffer.exchange buf index item` swaps a live caller item with a resident; `buffer.swap buf left right` swaps residents, with equal valid indices leaving the element in place. Both preserve length/capacity, allocate and dispose nothing, and leave the original positions unchanged on refusal. Empty-storage release requires zero residents, not zero capacity.

<a id="buffer-reverse-range"></a>
#### Reversing an initialized interval

`buffer.reverse_range dst first count` reverses the `count` initialized elements starting at `first`. It accepts the operation when `first` is at most the current length and `count` is at most the remaining length. An invalid interval takes the failure edge before changing any element. Empty and one-element intervals succeed, including the empty interval starting at the end. Length, capacity and the elements outside the interval stay the same.

The operation exchanges whole elements. A value that owns a resource keeps that resource as it changes position. Reversal neither clones nor disposes of a resident and requires no allocation. The checker requires exclusive access to the destination, including for an empty interval. Inside an exclusive split helper, `slice.reverse child` applies the same operation to exactly the selected child's interval. [Executable range and child reversal](examples/storage-reverse-range.vive) · [Rejected shared child](examples/storage-reverse-shared.vive) · [Rejected live root loan](../bench/typed-slice-loans/lexical/borrowed_reverse.vive)

<a id="scalar-buffer-copy"></a>
#### Copying overlapping initialized elements

`buffer.copy_within buf first stop dest` copies the original elements at indices `[first,stop)` to the range beginning at `dest`. It requires exclusive access to a `buffer<T>` where `T` permits copying and forgetting. Overwriting a resident uses both permissions. `first`, `stop` and `dest` count elements. The operation succeeds when `first ≤ stop ≤ length`, `dest ≤ length` and `stop − first ≤ length − dest`. An empty copy can start or end at `length`. An out-of-range position refuses even when the copy would otherwise do nothing.

On success the length, capacity and backing stay the same. Each destination element gets the source element’s original bits, including when the ranges overlap. Refusal leaves every element untouched. A live resident loan prevents the write. A nominal element can grant the required uses with `derive copy forget` when its fields permit them. The native implementation checks both extents and uses one `memmove` for a nonempty copy to a different start. One Core instruction has its own fuel cost. [Runnable overlap example](examples/storage-scalar-copy.vive) · [Reference rule and native comparisons](../bench/slice-range-transforms/README.md) · [Checked outcomes](../../docs/spec/results/core-checked-ranges.json)

<a id="scalar-buffer-copy-from"></a>
#### Copying from a disjoint slice

`buffer.copy_from_slice dst first stop src` replaces the initialized interval `[first,stop)` with the complete contents of a disjoint, immutable slice of the same element type. The element must permit copying and forgetting. The interval must be in bounds and its length must equal the source length, including for an empty source. Success preserves the source, exterior elements, length, capacity and backing allocation. A refused copy makes no writes. Floating-point payloads are copied bit for bit. A source view of the destination keeps it borrowed, which prevents the exclusive access required by the copy.

<a id="shared-word-slice-equality"></a>
#### Comparing two shared word slices

`slice.eq_words out left right` reads two `slice<word>` descriptors and writes one word to a vacant output. It returns 1 if their lengths and every corresponding word agree, otherwise 0. Two empty slices compare equal. The views may overlap or refer to the same buffer. The operation preserves both input loans, their backing storage and allocator state. Subsequent mutation of either borrowed owner still requires its loan to end. The native renderer compares only initialized words and skips the memory read for an empty comparison. [Nested shared and independent views](../bench/utf8-mutate/word_equal.vive)

`bytes.equal out left right` compares the lengths and contents of two byte views and writes 1 for equal or 0 for unequal. Each operand may be read-only, mutable or a quoted byte literal. Empty views compare equal. Overlapping views are valid. The operation preserves the input descriptors and backing bytes.

<a id="packed-word-byte-windows"></a>
#### Reading logical bytes of initialized words

The `WordByteWindow` library record is anchored to an exact shared `slice<word>`. Construction checks the logical byte length against its initialized words, then checks the requested start and count against that logical length. A child window narrows the range and retains the same source, including when empty. A read beyond the child takes the ordinary failure exit even if neighboring bytes are initialized. The first byte of a word occupies its most significant bits. Only complete words wholly inside the window can be lent as a typed slice. Prefix, byte and eight-byte reads, and forward or reverse byte search use the existing typed storage and anchored-record rules. A two-byte search returns the first or last neighboring pair wholly inside the window, even when it crosses a word boundary. [Runnable nested window](examples/packed-word-window.vive) · [Rust and Reference checks](../bench/utf8-mutate/README.md)

<a id="scalar-buffer-slice-append"></a>
#### Appending a borrowed slice

`buffer.extend_from_slice dst src` appends the complete immutable `slice<T>` to the live prefix of an exclusive `buffer<T>` when its spare capacity suffices. Both operands must have the same element type. Appending to vacant storage requires permission to copy. Success copies the original bits in order, including floating-point payloads. A short destination refuses with its complete original contents. Neither outcome allocates or changes the source. A view of the destination keeps its root borrowed, so the checker rejects that destination even for an empty view. Elements with an explicit clone or transfer protocol use the corresponding library operation. [Executable example](examples/storage-scalar-slice-append.vive) · [Borrowed-root refusal](examples/storage-slice-append-alias.vive) · [Reference frame theorem](../Vive/Core/Reference/Primitive.lean) · [Scalar and loan probes](../bench/slice-join/bulk/check.py)

<a id="buffer-contraction"></a>

`buffer.shrink_to buf floor` requires an exclusively owned `buffer<T>` and a word floor. Its target capacity is `min(old_capacity, max(length, floor))`. A target equal to the old capacity succeeds with the same backing. A smaller zero target releases the empty backing without allocating. For a smaller positive target the allocator can relocate storage or refuse. Success preserves the length, order and ownership of every initialized element. Refusal preserves the original backing, capacity and elements. The reference allocator records a positive allocation attempt even when it refuses. A live loan of a resident excludes the operation.

The ordinary native buffer uses its contraction allocator. The owning Rust-host buffer allocates with the element alignment, transfers the initialized descriptors, then deallocates the old layout. The host provider supplies the layout and allocator behavior. [Reference rules and physical host fixtures](../bench/buffer-shrink/README.md) · [Contraction observations](../../docs/spec/results/core-buffer-contraction.json)

`slots.find dst cells start limit` reads live sparse storage or its shared view. It returns the first occupied index at least `start` and below both `limit` and capacity, or the original `limit` if there is no such index. Empty, reversed and wholly out-of-capacity intervals therefore return `limit`. It takes the ordinary success continuation, preserves storage and its residents, and borrows or moves no element. Both word bounds are read before writing `dst`, which may reuse either bound's slot; obtaining a resident still requires `slots.borrow`. `IndexedBuffer.findOccupied_spec` proves the reference first-hit and preceding-vacancy property. The [reference and native checks](../bench/slot-search/README.md) retain their separate source and execution scope.

`slots.move_within cells first stop dest` moves the occupied range `[first, stop)` into the same exclusive sparse backing at `dest`. Both ranges must fit in the capacity. Every source cell must be occupied, and every destination outside the source range must be vacant. Overlap uses the original source order. Cells vacated by the move become empty. Empty ranges at valid positions succeed. An identity move still requires occupied source cells. Success preserves every resident, the resident count, capacity and allocation. Refusal preserves all cells and the allocation. A live resident loan excludes this operation. [Executable example](examples/storage-sparse-move.vive)

`slots.rotate cells first cut stop` exchanges the adjacent occupied runs `[first, cut)` and `[cut, stop)` in their original internal order. It requires exclusive sparse storage and `first ≤ cut ≤ stop ≤ capacity`. Every position in the combined range must be occupied, including when one run is empty. A vacant cell or invalid bound takes the ordinary refusal edge before any write. Success preserves occupancy, capacity, all original residents and every position outside the range. The Reference operation preserves allocator memory on both exits. A valid empty interval succeeds. [Runnable rotation and refusal](examples/storage-sparse-rotate.vive) · [Reference frame and permutation](../bench/deque-contiguous/Rotate.lean)

<a id="scalar-buffer-extend"></a>
#### Appending an initialized range

`buffer.extend_within buf first stop` appends the original elements in `[first, stop)` to the end of an exclusively held `buffer<T>` whose element permits copying. Both bounds count elements. The operation succeeds if `first ≤ stop ≤ length` and `stop − first ≤ capacity − length`. The source lies entirely in the initialized prefix, and the destination lies in the reserved tail. Success preserves the original prefix, capacity and backing, copies every source bit, and increases length by the copied count. An empty range at the end succeeds, including on a zero-capacity buffer.

On refusal, the buffer and allocator stay unchanged. The caller can reserve space separately. A live resident loan prevents the call. Appending a copy into the vacant tail needs no permission to discard a resident. The Reference rule preserves allocator memory on both exits. Native code checks both extents before writing and uses one `memcpy` for a nonempty range. [Runnable word example](examples/storage-scalar-extend.vive) · [Reference proofs](../bench/scalar-extend/Semantics.lean)

`slots.mask dst cells start` reads live sparse storage or its shared view and returns a 64-bit occupancy word. Bit zero describes `start`; bit `i` describes `start + i` for `0 ≤ i < 64`. Bits at or beyond capacity are zero, including when `start` is wholly out of capacity. The operation takes its ordinary success continuation, writes only `dst` and changes neither storage, occupancy nor residents. It reads `start` before writing the destination, so that slot may be reused. A set bit grants no reference or pointer: a resident still requires `slots.borrow`. `IndexedBuffer.occupiedMask_bit` proves each modeled bit; the [mask fixture and scalar guard-page control](../bench/slot-search/MASK.md) retain their finite native scope.

`owner.grow storage count` extends an initialized word owner and zeroes the added words. `slots.reserve storage count` extends sparse capacity, retaining every occupied index and value and leaving new slots vacant; resident count is unchanged. A count within the old length or capacity succeeds without allocation. A refused growth preserves the original storage. Both operations are rejected while a read span or reference borrows that storage, even for a potential no-op. Native allocation may move the backing; it checks size representability before allocation. `IndexedBuffer.extend_old` and `extend_new` prove preservation and added-cell values for the array extension used by the reference interpreter, not native realloc correctness. The [growth replay](../bench/storage-growth/README.md) checks forced relocation, overlapping occupancy flags and allocation refusal.

The ordinary library procedure `reserve_gap<T> cells count cut`, imported from `std/sparse_gap.vive`, checks `cut` against the old capacity before a no-growth return. It reserves storage, then moves the suffix backward into added or already vacated cells; an empty source continues the loop. Growth preserves the residents' order and count. Invalid cuts or refused allocation preserve the original storage and residents. Live loans prevent mutation. The former `slots.reserve_gap` opcode is not accepted. Native code lowers this body through the ordinary instruction emitter, without a separate C gap implementation. `OwnedSlots.shiftRight_openGap` relates the individual descending moves to the gap model under its premises, without proving native allocation or C-emitter correctness. The [deque-gap replay](../bench/deque-gap/README.md) checks sparse occupancy, wrapped resource order, relocation, refusal and partial effects of a different early-stop loop.

A `compact<T>` cursor owns the kept prefix and unread suffix of its original buffer. `compact.next cur item` moves the first unread element into a vacant slot and opens one hole for a later keep. `compact.next_back cur item` moves the last unread element into a vacant slot and shortens the live tail. It preserves the kept prefix, any existing holes and the capacity. Either step refuses on an empty unread interval, including after the other end exhausted it. `compact.keep cur item` moves the caller’s item into the first hole. Exhaustion or lack of a hole takes the corresponding refusal edge and preserves both operands. A live loan from `compact.last` excludes advancing, keeping, closing or destroying that cursor.

`compact.len n cur` writes the number of unread elements to the word slot `n`. Its source may be a live `compact<T>` or a shared `ref<compact<T>>`. The count excludes the kept prefix and holes. It decreases after a successful step from either end and equals zero when the cursor is exhausted. Reading it preserves the cursor, its backing and allocator state. The native implementation reads the two bounds in constant time. The Reference model carries one count per cursor and proves that count equals the length of its unread sequence. The [executable example](examples/compact-unread-slice.vive) uses the owned and shared forms to select a one-element view and an empty view at the upper bound.

`compact.open cur vec start` reads a word register or unsigned literal and requires `start <= vec.len`. Success transfers the buffer to the cursor, keeping the earlier initialized prefix and beginning the unread interval at `start`. It preserves the original allocation and capacity and introduces no hole. Refusal preserves the complete incoming frame and allocator memory: `vec` remains live and `cur` vacant. Omitting `start` retains literal-zero opening. An exact literal zero is infallible; other literals and register starts require ordinary checked outcome edges, even when a runtime register happens to be zero.

`Compaction.startAt` supplies separate abstract prefix, content, survivor-order and extent results; `Reference.compactOpen_at` states the exact successful/refused slots and unchanged allocator memory under its live-buffer and readable-start premises. The existing zero-based cursor-bounds certificate applies only to exact literal-zero opening. Other starts retain their checks unless a separate certificate establishes them. The [positioned fixture](../bench/positioned-compaction/README.md) covers owning elements, both ends, invalid positions and retained backing; these model/source facts do not prove the C renderer or allocator.

A borrowed slice of a compaction cursor uses coordinates relative to the unread suffix under [VC-005](#vc-005). The native implementation takes constant time and allocates nothing. A nonempty result points into the retained backing. The current native empty descriptor has a null data pointer. The Reference evaluator materializes the unread sequence before projecting the requested interval. [Slice model and bounds proofs](../bench/vector-cursor-slice/View.lean)

A shared vector reference can query emptiness or lend a slice of its entire initialized prefix. The slice sees the original residents and keeps its loan from the vector. A mutable vector can deduplicate consecutive residents using either their projected keys or a predicate on the residents themselves. The callback receives the later resident first and the last kept resident second. Mutations made before a refusal remain visible. A successful comparison consumes each duplicate through its settlement policy and preserves the order of survivors. If a callback refuses, the vector receives the still-owned residents in order. Duplicates already consumed stay consumed, and the policy settles any projected keys it still owns. [Vector operations and refusal histories](../bench/vector-dedup-by/README.md#direct-callbacks)

A shared adjacent predicate receives the later resident and the last survivor by reference. Its policy settles each duplicate with `settle_vector_dedup_value`. Comparing a distinct prefix leaves the residents in place. A refused comparison restores the current pair ahead of the unread suffix. A refused settlement has already consumed the duplicate. [Shared vector qualification](../bench/vector-dedup-by/README.md#direct-callbacks)

`compact.close vec cur` requires a live cursor and a vacant buffer output. It moves the original buffer to `vec` when the prefix meets the suffix or the suffix is empty. Element order and capacity are preserved. If a hole separates the prefix from an unread element, close refuses and leaves `cur` live and `vec` vacant.

To migrate from `compact.finish`, import the [compaction library](../std/compaction.vive) and call `compact_finish<T> cur vec` with checked outcome edges. It first tries to close. On refusal, its loop carries the unread owners forward with `next` and `keep` and then closes the exhausted cursor. The procedure works for non-disposable elements and makes no allocation. The [model theorem](../Vive/Core/Compaction.lean) establishes that one iteration per unread element suffices to return the kept prefix followed by the unread suffix in order. The [migration example](examples/compaction-finish.vive) exercises a refused close and recovers the original capacity. The interpreter charges fuel for the individual instructions. Native descriptor handling and C rendering have separate [executable checks](../bench/vector-compact/README.md).

The ordinary `vector_remove` procedure opens at the checked selected position, transfers that element through `compact.next`, and finishes with `compact_finish`. The returned owner remains the caller's responsibility. This is library source, not a compiler replacement for a container algorithm; nested owner order and backing behavior retain their [separate component qualification](../../docs/spec/results/core-positioned-placement.json).

`slots.len`, `slots.capacity` and `slots.has` accept either `slots<T>` or `ref<slots<T>>`. These observations preserve the storage and its residents and may run while read references are live. They do not permit mutation, movement or release of borrowed storage. The deque and linked-list getters return read references to the original resident slots; those references remain tied to their collection or cursor view.

After successful `slots.init cells N ?` with literal `N`, a checker certificate can establish that every cell in the fresh suffix is vacant. A `slots.put cells I item ?` with a literal index in that suffix then has only a successful checked outcome; subsequent certified puts may use strictly higher indices. Allocation refusal still returns the original owners. Incoming paths must agree on the fact, and a call or unsupported table change discards it. This admits ordinary resource constructors without inserting cleanup or a special constructor opcode. Both reference and native execution retain the individual init/put instructions. [Maintained source and refusal cases](../bench/resource/fresh-suffix.vive)

`drop` requires an implicit disposer. Ordinary disposable records release fields in reverse declaration order, and buffers release initialized elements from the end. A resource, or a record/container recursively containing one, has no implicit disposer. An opaque host value gains its disposer only through the matching host grant. A defining module can expose checked transitions that unpack and settle its resource. Disposal requirements propagate through generic calls and all reachable fault-unwind sites, including owned values retained in suspended callers.

After an enabled disposal check and its restriction inference succeed, the declared type at a selected reachable drop, or at a caller slot retained in the recorded unwind inventory outside the transfer list, has a defined `dropParams` summary. Lean proves that no finite path from that slot’s declared type through owned record fields, buffer elements, slots or compact storage ends at a declared resource. The path may revisit the same record with the same type arguments. The checker substitutes the actual arguments into the field types. A recursive `Node<Ticket>` that stores a ticket has no implicit disposer. A `Phantom<Ticket>` whose only field is a word has an empty disposal requirement. An open type parameter can still contribute a dependency. Grounding that dependency and executing provider cleanup are separate steps. An admitted explicit fault disposes the applicable live values and stops; a scalar native export returns false without publishing its result. This is not cleanup or protocol-completion assurance for arbitrary foreign traps.

At a reachable generic call, successful disposal inference gives a defined summary for each actual type bound to a required callee parameter. Each dependency that names a caller parameter appears in the caller’s inferred row. This holds when the call narrows a byte view. A resource in a specialized type either was already present in its owned structure or entered through an owned parameter. If each actual bound to a required name in the caller’s row has no finite owned path to a declared resource, Lean proves the same for the callee argument after the caller’s simultaneous substitution. A phantom type argument can therefore be a resource without imposing a disposal requirement. For a finite chain of ordinary calls from a monomorphic entry, this condition follows through every edge. Lean checks the reachable call, its bindings and the selected instance. With distinct scoped procedure names, each instantiated drop and each caller slot retained at a fault in that chain has no finite owned path to a declared resource. This proof covers ordinary calls whose selected instance is the declared callee.

When the ordinary source checker accepts a program, Lean recovers the actual
procedure graph on which disposal and parallel admission succeeded. A selected
drop or caller slot retained on a fault cannot own a declared resource through
any finite sequence of stored fields or containers. If the program has a method
default, admission uses the concrete graph prepared for the enumerated method
instances. Exact overrides retain the selected declaration’s slots and unwind
rows. For a named default, its checked slot has the type obtained by substituting
the invocation’s arguments. These facts concern source admission. Foreign
providers and native execution have separate evidence.
[Ordinary source acceptance](../Vive/Core/Disposal/SourceAdmission.lean) ·
[Method selection and checked slots](../Vive/Core/Disposal/Admission.lean) ·
[Nested-resource caller](../bench/static-methods/nested-disposal.vive)

For each enumerated default method with type arguments, preparation issues a
fresh name even when two distinct types have the same printed spelling. Every
issued name is distinct from the original procedures and from the other issued
names. Rewriting a call uses the first row for its type tuple. Looking up that
name in the prepared program returns the specialized body with the caller’s
argument types substituted into its slots. At a disposal site selected by the
ordinary checker, the corresponding slot cannot silently drop an owned resource.
For a default method reached from a monomorphic source entry, Lean derives
that enumeration from the compiler’s own traversal. On success it visits each
concrete instance once and returns exactly the instances reachable through
selected callees. Paths may share a callee or return to an earlier instance.
The selected default therefore receives its concrete slot types and disposal
check without a separate assumption that the tuple was visited. The result
applies when traversal succeeds.
[Concrete source paths](../Vive/Core/Disposal/InstanceReach.lean) ·
[Cycles and first refusal](../bench/static-methods/Reach.lean)
[Name allocation and lookup proof](../Vive/Core/Disposal/Issued.lean) ·
[Name collision exercise](../bench/static-methods/Aliases.lean)


Words, owned word arrays by contents, and ordinary records recursively composed of admitted key types satisfy the built-in key contract. Resources, opaque host values, borrowed views/references and buffers/sparse storage do not. `value.cmp` returns 0, 1 or 2 for less, equal or greater: unsigned words, lexicographic owned word sequences and records in declaration order. Equality, hashing and ordering observe contents even for key-admitted private ordinary records. Privacy controls representation access, not confidentiality against these key operations. The deterministic hash is not a keyed hostile-input hashing guarantee; there is no user-defined equality/comparator hook.

A field marked `order` participates in shared lexicographic comparison in declaration order. A record or resource with marked fields admits `ref.cmp` when each selected field admits borrowed ordering. Unselected fields can contain an unsettled resource. For example, `record Job<K,V> value:V order rank:K` compares only `rank`. A structural key satisfies `T:ord`. Explicit ordering alone does not grant hashing, structural equality, owned `value.cmp`, a disposer, or public access to a private field. The derived comparison must pass the existing non-faulting check. [Priority and custody example](../bench/borrowed-order/priority.vive)

Key operations derive ordinary checked Vive procedures before interpretation/native emission. Record traversal uses the resolved concrete layout; word/owner algorithms, seed and finalizer come from `std/structural_keys.vive`. Normal returns restore owned fields, including both equality outcomes; an explicit fault follows disposal instead. `ref.hash`, `ref.eq` and `ref.cmp` read referenced keys without moving them, and their derived expansions must be non-faulting. Referenced hashing uses the same owner-length, word and record-field stream, seed and finalizer as owning hashing. A library can project and compare the key of an entry with an unsettled payload without making that payload a key or disposable. The interpreter charges the derived instructions, including traversal. Lake tracks the embedded library text. None of this is a derivation-pass or native correctness theorem.

The source libraries provide `Vector<T>`, `Deque<T>`, `HashMap<K,V>` and `HashSet<K>`. A map/deque open operation moves an item out while a private ticket owns the temporarily inaccessible container state. Close restores it without a raw borrowed reference. Failed growth preserves custody. The [vector](../std/owned-vector.md) and [collection](../std/owned-collections.md) APIs define their concrete signatures and outcome policies. The owned-storage/slots Lean models prove ownership properties separately; checker/native refinement is not proved by those models.

A borrowed deque supports emptiness and membership under structural key equality. Projected binary search returns a matching position or an insertion position. Its policy can keep state across probes. Keys with an explicit disposal duty use `deque_binary_search_by_key_with_settlement`, which consumes each projected key before the next probe. Both ordinary exits return the policy. [Deque search](../std/deque_search.vive)

The ordinary [deque iterator library](../std/deque_into_iter.vive) moves a `Deque<T>` into `DequeIntoIter<T>` and preserves its original backing and remaining interval. `deque_into_next` and `deque_into_next_back` remove from opposite ends; an empty removal retains the iterator. `deque_into_remaining` returns the remaining deque, and `deque_into_release_empty` consumes only an empty iterator, returning it unchanged on refusal. Element disposal and explicit-resource duties still follow the checked type; this library adds no primitive iterator opcode.

The separate [borrowed iterator libraries](../std/borrowed-iteration.md) retain an exact shared collection view under VC-005. Vector and deque iterators support both ends of one remaining interval and report its length. Hash-map and hash-set iterators report the remaining occupied entries and return resident references in physical table order, without a stable iteration-order promise. Iterator advancement does not move the collection's keys or payloads. Outstanding item loans retain their collection view independently of the iterator. A shared HashMap cursor can yield pairs, keys or values in the same physical traversal order. The projection’s type determines which field it yields. Cloning copies its current position and remaining count. Both cursors and their yielded references retain the same map origin.

[`LinkedList<T>`](../std/linked-list.md) supplies an anchored `ListIter<T>` whose front and back follow logical node links and share one exact remaining count, including after arena-slot reuse. Its resident references retain the list view independently of the iterator. The ordinary [`ListIntoIter<T>`](../std/list_into_iter.vive) instead owns the list: each successful front/back step transfers one element, and an exhausted step retains the iterator. `list_into_remaining` returns the original arena and remaining nodes; `list_into_release_empty` consumes only an empty iterator and preserves a nonempty one on refusal. Disposable elements may be dropped; unsettled resources still require explicit settlement or transfer. These are checked source libraries, not new iterator instructions or a Surface collection connector. The map reader separately uses `slots.find`; the hash-set reader retains its existing scan.

The ordinary B-tree map and set libraries use `K:ord` for ordering. A record or resource may select only its order fields while other fields retain their ownership duties; equal order fields identify the same entry. On a duplicate, `btree_try_insert` and `btree_set_try_insert` preserve the resident and return the incoming key. An occupied `btree_entry` disposes of its incoming candidate and therefore also requires an implicit disposer. On a hit, `btree_entry_recover_key` returns the incoming key and resident value while the occupied ticket keeps the resident key. On a miss, its vacant ticket owns the incoming key. A caller can use this entry with a key that requires explicit settlement. A borrowed query of the resident key type can remove the original pair (`btree_remove_entry`), or return its value and dispose of the resident key (`btree_remove`). Value-only removal requires an implicit key disposer. Ordering grants neither hashing nor disposal. The valid-tree and lawful, stable-order premises still apply. [API contract](../std/btree.md) · [Projected-key workload](../bench/btree-order/README.md)

`BTreeMap` provides borrowed bounds, double-ended ranges and a one-path directional reader; `BTreeSet` projects borrowed bound keys. Bounds select inclusive or exclusive endpoints under the collection's lawful, stable key order and valid balanced-tree invariants. Range ends share stable resident handles: alternating ends yield the final member once, then remain exhausted. Nonempty trees refuse reversed bounds and equal bounds excluded at both ends; empty trees admit those bounds as an empty range. Construction refusal releases acquired scratch while retaining the map. An empty range may retain its allocated traversal stacks until it is dropped; closing a reader releases scratch, not the resident payloads or map. The [bound](../bench/btree-bounds/Bounds.lean) and [range](../bench/btree-bounds/Range.lean) models have separate ordering and stable-handle premises. They do not prove the source traversal or C renderer. The current reader can treat an internal traversal refusal as exhaustion; it supplies no corrupt-tree diagnosis or repair guarantee.

`btree_read_try_clone` copies a reader's remaining position on the same map view. An active reader keeps its direction. `btree_set_algebra_try_clone` copies an algebra cursor on the same ordered pair of set views. The original and its copy advance independently. If a stack allocation fails, the original remains usable and the call returns no copy. A fully exhausted position needs no new stack. [Cursor APIs](../std/btree.md)

`BTreeSet` also provides `btree_set_range_all`, `btree_set_range_from`, `btree_set_range_to` and `btree_set_range`. Its private range wraps the map range through the set's fixed `map` field under VC-005. `btree_set_range_next` and `btree_set_range_next_back` share one unvisited interval and stay exhausted after meeting. A returned key remains tied to the shared set view and may outlive the range while that view stays live. Opening can refuse allocation while retaining the set; advancing reuses the two traversal stacks. The same endpoint and valid-tree premises apply. The typed hash-map iterator instead scans occupancy groups with `slots.mask` and `ctz`, retaining an exact remaining count and obtaining residents through ordinary checked borrows. These library changes establish no later-source timing result. [Set range API](../std/btree.md#shared-set-ranges) · [Mask study](../bench/slot-search/MASK.md)

The ordinary `btree_set_union`, `btree_set_intersection`, `btree_set_difference` and `btree_set_symmetric_difference` procedures borrow two sets and open a `BTreeSetAlgebra<K>@a&b` position. Opening may refuse, preserving both source views and leaving the position vacant. Under the same valid-tree and stable-order premises, `btree_set_algebra_next` visits the selected keys in ascending order, returning a reference to an original member with possible origins `@a|b`. Keys equivalent under `K:ord` form one set element, even when their unselected payloads differ. Exhaustion preserves the position and remains exhausted. Dropping the position releases its traversal state without consuming either set; a returned member may remain live while both root views remain live. [Source and independent sequence checks](../bench/btree-set-algebra/README.md)

The [consuming ordered iterators](../std/btree.md#consuming-iteration) move a `BTreeMap<K,V>` or `BTreeSet<K>` into an opaque `BTreeIntoIter<K,V>` or `BTreeSetIntoIter<K>` resource, reusing its backing storage. Under the valid-tree and stable-order premises, `*_into_next` and `*_into_next_back` transfer each original entry or key once from either end; `*_into_len` reports the exact unvisited count, and both ends remain empty after meeting. Conversion and advancement allocate no new storage. A plain `drop iter` is rejected. The named `*_into_drop` disposes of the remainder in ascending order, dropping each map key before its value, and requires ordinary disposers for those types. Values with explicit settlement duties must instead be transferred out with those duties; the caller or next owner remains responsible for them. `*_into_release_empty` requires only that no entries remain in the iterator, independent of when transferred values are settled or passed onward. A nonempty release refuses and retains the iterator. HashMap and BTreeMap consuming projections transfer the original selected key or value and dispose of its partner on each step. The discarded field must admit implicit disposal. An ordered projection shares one remaining sequence between front and back. Either collection can recover the unread pair iterator, including after an empty-only release refuses.

The [shape and rank model](../bench/btree-into/Shape.lean) bounds both stacks under the degree-five minimum-occupancy and reserved-capacity assumptions. Its transfer result additionally requires unique resident slots and a nonempty remaining interval. These results do not prove the source tree implementation or native renderer; the retained functional and timing evidence has its own source and toolchain scope.

`map_get_key_value_bytes`, `map_get_bytes` and `set_get_bytes` query stored `PackedBytes` keys using a borrowed byte view or a checked interior call window. The returned references depend on the collection, not the temporary query, so the query can be reused after the call. These ordinary library procedures allocate no query key; exact byte equality resolves matching full hashes. An invalid window takes the normal refusal edge before the callee runs. This is a concrete library API, not a general heterogeneous-key trait or a new Surface connector. A mutable map or set can also remove an entry using an independently borrowed key or byte window. On a hit, `map_remove_entry` and `map_remove_entry_bytes` transfer the original key and value. The value-only forms dispose of the resident key. Set take transfers the resident, and set erase disposes of it. A miss preserves the collection. A query still borrowed from that collection cannot supply the exclusive removal call.

`packed_write key out offset` copies a valid borrowed `PackedBytes` value into a mutable byte view in byte order, including only initialized bytes from its final partial word. It checks the complete destination range before writing; an insufficient destination or invalid offset refuses without changing it. Later admitted writes retain the ordinary visible-prefix rules if an internal operation fails. This ordinary source procedure adds no byte opcode, owning transfer or automatic Surface codec. The [reference replay](../bench/packed-bytes/WriteReference.lean) and [native controls](../bench/packed-bytes/check_write.py) retain their own execution scope.

Ordered vector insertion and removal are library algorithms over checked element transfers. `vector_insert` checks its index before growth; `vector_insert_reserved` refuses a full buffer without allocating. `vector_remove` preserves the remaining order and returns the original resident. Refusal preserves the vector and the incoming/vacant item slot. The former `buffer.insert` and `buffer.remove` primitive spellings are not accepted; import `std/owned_vector.vive` and call these procedures instead. The library has no C insertion/removal helper. The transferred item requires its own slot even when it holds the same word as the index.

The library also provides word-span search, checked vector reversal/rotation, a full-key maximum heap and `vector_stable_sort_by_key<K:key,V>` over `KeyValue<K,V>`. Stable sorting compares only `K`, preserves the input order of equal keys and moves complete entries without requiring a key or disposer for `V`. Empty, singleton and already sorted vectors allocate no scratch. Otherwise both scratch allocations precede payload rearrangement; refusal of either preserves original order and ownership. A private index permutation is applied with checked resident swaps. This is not recovery from arbitrary corrupted internal state.

The heap stores residents in a dense buffer and ends read loans before swaps or backing growth. Editing its root transfers the item and a `HeapRootEdit<T>` ticket to the caller. Closing the edit fills the vacancy with a replacement and repairs heap order. Popping the edit repairs the heap without the removed root. Failed growth retains the heap and incoming item; equal-key extraction order is unspecified. Its full-key and fault/disposal requirements remain, so it does not admit arbitrary nondisposable payloads merely because stable sorting does. These APIs retain separate source, runtime and performance evidence.

## Scoped work and observations

<a id="vc-008"></a>
### VC-008 - Scopes own child work

Surface S-EFFECT-001 adds explicit spawn authority to Source API metadata and
acyclic call checking. Source export bounds survive import/link visibility
normalization; a generated private worker or helper does not erase its original
public Source effect contract. This correction changes no Core certificate or
physical ABI. This is not a Core concurrent-call certificate, host grant,
physical ABI change. S-TASK-001 separately describes its bounded Source connector. Ordinary Core admission remains
required before generated workers may dispatch. Core operations and native
runtime are unchanged by the authority-only Source slice.

Surface [S-TASK-002](../../surface/spec/SPEC.md#s-task-002) uses the existing
checked disjoint mutable-byte-window and parallel-dispatch target for one incoming
edit Bytes parent, child-right/foreground-left complementary windows and the
incumbent immediate-await protocol. A checked unchanged/unshadowed canonical
extent binding converts that same parent's length; both cuts use one split
binding/current snapshot. Parent and worker extras remain value-copyable, each
mutable worker has one explicit edit Bytes root, and no body window/extra-root
mixing is admitted. Parent setup reads only root length alongside copyable work;
the tail may access the original root after await. Exact binding origins, prelaunch geometry/domain checks,
distinct capture places, worker write footprints and all-joined-outcome window
settlement are Surface obligations; complete generated Core remains authoritative.
The readonly task connector and its earlier evidence stay unchanged.

Existing five-way dispatch distinguishes both-worker success, joined worker
trap/refusal and unstarted launch refusal. Source Result Err remains application
data. Earlier worker writes persist; no rollback, early parent reuse or implicit
serial retry is added. Child windows must end before parent authority, selected
results or payload guards are exposed. The [finite cohort](../../surface/tests/concurrency/disjoint-byte-workers/QUALIFIED.md)
keeps eight main histories and separate native launch denial distinct; final bytes
alone do not prove join/event timing. No Core language/checker/IR, native worker
runtime or ABI change, broader capture/resource/escaping/nested-task permission,
performance or native-refinement theorem is introduced.

The separate [module/post-join study](../../surface/tests/concurrency/disjoint-byte-modules/QUALIFIED.md) records already admitted
public imported workers, exact public contract domains/private implementation
visibility and parent read/store after await. It reuses the original eight input
contexts with separately frozen post-join byte expectations; those are new
composition observations, not eight new independent inputs. The original
standalone packet retains its own pins and results. No new compiler permission,
API schema, Core or ABI contract is introduced by this qualification.

Surface S-TASK-001 now emits one ordinary checked dispatch with distinct scalar
captures and two real private worker procedures. A worker result is vacant on
entry and ordinary refusal. Both-success exposes its precise result cells;
other joined outcomes propagate the Source trap, while unstarted reconstructs
represented Source Err0. No new Core instruction, calling convention, checker
rule or runtime implementation is introduced. The frontend must preserve all
five edges and cannot reuse ordinary readonly aliases across the parallel site.
After both workers join, Surface may use its ordinary scalar branches and loops
with early returns. This emits existing Core control flow without another launch
gate; no observation, owner or provider authority is added. Optional pure scalar
setup before that terminal scope emits ordinary instructions before dispatch.
A setup trap cannot reach pthread_create or be converted into represented launch
Err0. Known Source record payloads may also occupy ordinary outcome result words,
with flattened active leaves and existing inactive padding. Logical alternative
arity remains distinct from word width; Result record payloads and named sums
may require different complete output lists at one dispatch. Existing Source
snapshots, guards and exhaustive matches determine the values; Core occupancy
still covers every word on all joined exits. No owning/Core-backed representation
or compound task input is admitted by this extension.
Direct known scalar-leaf Source records also use ordinary vacant word outputs,
flattened in declaration order without a tag. Existing Source snapshots and field
updates emit ordinary word copies; all result cells retain the same joined
occupancy and cleanup obligations. This does not admit owning records, borrowed
record fields or compound task captures and changes no Core operation or ABI.
Source-defined named outcomes with scalar payloads use existing ordinary word
outputs for tag plus bounded payload, including zero inactive padding. Their
Source constructors and exhaustive matches select active field contracts; Core-
backed variants remain excluded from this Surface connector. Every output cell
is live on ordinary success and absent on Core refusal. No new Core type, opcode,
calling convention or source lock is introduced. Scalar-payload Result workers
use two ordinary vacant word outputs
(tag and payload), with both live on Core success and both absent on Core refusal.
Application Err0 is a successful Core computation carrying a Source value,
distinct from unstarted launch Err0. Joined trap cleanup covers all cells; mixed
scalar/Result workers retain their individual widths.
Source worker eligibility is independent of exported visibility: root-public
and imported helpers still require their actual closed pure bodies. Generated
Core worker procedures remain private and use the same checked signatures and
capture/result slots; no public ABI or Core admission rule changes.
Once both worker results are available, Source may forward a settled Result
error through ordinary copies/returns under its exact error contract. Dispatch
and join still precede that tail. A declared common Fault0 may deliberately
produce the same Source error words after application refusal or failed launch,
while the actual launch/join phases differ. No result words permit skipping a
join or converting a joined trap into an application error.
[Finite joined-tail evidence](../../surface/tests/concurrency/joined-propagation/QUALIFIED.json)
keeps identical error words separate from observed native phase vectors.

Pure Source helper propagation uses existing ordinary calls and Result-word
copies. Forwarding an application error returns Core success with both words
initialized; no extra launch gate, Core operation or native runtime is added. Core operations, native
runtime and occupancy rules are unchanged.
[Finite Result-worker qualification](../../surface/tests/concurrency/result-workers/QUALIFIED.json)
observes the Source tag/payload and actual launch/join boundaries separately.

Fixed Source/Reference/native qualification at9467424a4 passes; see
[the finite Source replay](../../surface/tests/concurrency/scalar-pair/QUALIFIED.json). This does not grant general observation handles or a native theorem.



A synchronous `noescape` foreign provider is local to its caller. A worker cannot call it, directly or through another procedure. Concurrent foreign calls use the `threadsafe` or `transfer` declarations described in VC-013.

The common graph language implements structured binary forks with checked partitions and join. It does not expose Surface's proposed general observation collections or capture inference. The task/callback models distinguish job custody, observation and terminal results; their named APIs and policies remain separate unless connected to the common machine.

A frontend must not lower a linear result into an abandonable word merely because both have a compact representation. Unsupported escape, unobserved-result recovery or task mobility needs an agreed rule before emission.

#### Joined workers in typed storage

A storage procedure can write `parallel left args | right args -> both left_only right_only neither unstarted`. Each arm names a procedure. A worker may be defined in Vive or supplied by a foreign declaration with the concurrent-call contract in VC-013. The checker applies each procedure’s existing argument types, ownership rules and two exit summaries. Slots that transfer custody must occur only once across both arms. A Source scalar value may supply several inputs only through distinct physical capture slots. Scalar and exclusive-custody actual slots must be pairwise disjoint, including within one arm; readonly certification does not waive scalar capture snapshots. The immutable incoming Bytes sharing rule below is a distinct typed exception. Materialize separate snapshots for repeated scalar names and repeated word literals, which ordinary elaboration otherwise interns into one slot. Each of the first four labels receives the precise combination of successful and refused worker outcomes. The fifth label receives the incoming state if dispatch cannot start. [Runnable example](examples/storage-parallel.vive) · [Overlapping captures are rejected](examples/storage-parallel-overlap.vive) · [Native worker observations](../../docs/spec/results/core-joined-workers.json)

At dispatch, a mobile value’s full custody belongs to its worker. Words, floating scalars and primitive owners can move, as can buffers and indexed storage of mobile elements. A public structural record can move when its actual fields can move. A mandatory resource or private record also requires an explicit `mobile` declaration from its defining module. Those custody transfers exclude opaque host owners, borrowed or anchored views, paired fields and nonmobile runtime fields. A phantom argument with no runtime field contributes no transfer obligation. Generic workers and private transports propagate only the type arguments they require, including through mutually recursive calls. A thread-affine value may be created, used and settled entirely within one worker. [Mobile and affine controls](../bench/concurrency/mobile-buffer/admission.py)

A worker may borrow a live view parameter of the enclosing procedure until both workers join. This includes `span`, `bytes`, `mutbytes`, and a shared `ref<T>` or `slice<T>` when `T` is `word`, `f32`, or `f64`. For an incoming immutable `bytes` formal, a worker call may repeat the same name within one arm or across both arms. Each read gets its own logical capture of that incoming descriptor. An owned value or a writable `mutbytes` capture still needs an exclusive slot. [Shared read example](examples/worker-shared-bytes.vive) · [Rejected shared write](examples/worker-shared-write.vive) A word span is read-only. Two readers may overlap, including two word spans over one owner. Every mutable byte range must be disjoint from the other arm’s accesses. The host entry checks word spans in bytes when comparing their extents. The enclosing frame keeps the backing alive until the join. An ordinary call can check byte windows before dispatch or lend a mutable input to a read-only byte formal. It can also lend overlapping views of a local vector to a helper whose inputs remain live through the join. The checker keeps the backing borrowed and excludes direct local captures and typed views of resources. [Joined byte and word views](../bench/concurrency/joined-bytes/fill.vive) · [A vector slice and a reference to the same element](../bench/concurrency/joined-scalar-views/vector.vive)

The bounded Surface S-TASK-001 connector also forwards one exact incoming readonly
Bytes formal to both pure Source reader workers. It keeps separate scalar capture
places and retains the descriptor on success/refusal edges until join. Surface
also flattens each named known copyable record/outcome task capture into separate
word snapshots per occurrence, retaining exact Source schema and tag/payload
checking before ordinary
Core worker admission. Workers use private by-value copies; this introduces
no public compound task ABI. Surface rejects an original edit binding even when an ordinary call could downgrade it
to a readonly formal. This uses existing Core immutable-byte dispatch and entry
transport; no Core implementation, ABI, source-review lock or native theorem is
changed. [Surface rule](../../surface/spec/SPEC.md#s-task-001).
Pure Source pre-scope exhaustive matching uses existing checked branches and
word assignments before dispatch. Arm-local payloads do not gain capture lifetime;
only ordinary outer values survive the match. Setup traps precede launch. This
adds no Core operation, ABI, source lock or effect/purity exception.
Ordinary pure Source setup may also complete through a checked return or exact-
error Result propagation before reaching parallel. Those paths create no child;
continuing paths retain the normal joined graph. Public spawn authority remains
a whole-function bound rather than a promise that every execution launches.
Existing Core branches, calls, exit contexts and entry guards are unchanged.

The Words extension instead opens two distinct readonly child spans in an outer
frame and passes them by ordinary call into a separate parallel dispatcher.
The dispatcher captures distinct incoming span formals; original local-span
mobility and duplicate-actual rules remain unchanged. Its private normalized
status preserves all five outcomes; Source may read result values only for
both-success. Both child loans settle before the Source continuation. This uses
existing span.open/call/drop/parallel and word operations, without a Core source
or ABI change. [Independent Core bridge](../../surface/tests/concurrency/word-frames/STATUS.md)
· [Source candidate gate](../../surface/tests/concurrency/word-captures/README.md).


A generic worker helper can borrow incoming `ref<T>` and `slice<T>` parameters. Core infers that `T` must be a shared scalar element and propagates that requirement through ordinary calls, including mutually recursive calls. Every required shared-element binding that reaches the join must use `word`, `f32`, or `f64`. The join adds a scalar requirement only for an element parameter it uses. Moving an owned value and borrowing a view impose separate requirements. A mobile resource can move without qualifying as a shared scalar element. In the vector example, `T:key` supplies value equality. The join supplies the scalar requirement. 

The same worklist propagates worker and other generic requirements. Lean proves that a successful result contains exactly the facts reachable from its seeds. It also proves that a finite closed set of successful transfers suffices for the worklist to finish. Each call substitutes actual types and checks the resulting predicate. An accepted concrete shared element is a word or an IEEE scalar. [Worklist proofs](../Vive/Analysis/Reachable.lean) · [Requirement closure](../Vive/Core/Requirements/Closure.lean) · [Generic vector readers](../bench/concurrency/joined-scalar-views/vector.vive)

A worker may take either ordinary exit. A worker that can reach a fault or a foreign leaf lacking the concurrent-call contract is rejected. The reference machine can follow each worker in order or select the untouched launch-refusal edge with its dispatch policy. Native emission starts the right worker on a pthread, runs the left in the caller, joins the child and then selects the continuation. There is no author-visible job handle that can outlive this operation. [Worker outcomes and nested dispatch](../bench/concurrency/owned-channel/Reference.lean)

## Cancellation, devices and external completion

<a id="vc-009"></a>
### VC-009 - Cancellation is a protocol

The I/O/reactor/device models distinguish cancellation acknowledgement, target completion, quiescence, correlation tags and backing grants as applicable. A pending worker or suspended transfer can retain a descriptor, buffer and byte cursor across short replies or interrupts. Target-dependent completion/abort behavior is an adapter assumption, not a consequence of word typing.

The System unwinding theorem concerns its modeled allocation receipts. Native panic/abort, forced process termination, crashes and arbitrary foreign behavior do not gain that theorem by analogy. Prefix safety allows an owner to remain live during divergence or indefinite waiting; it is not a proof that every resource is eventually released.

## Linked communication libraries

A native entry reaching joined work or a concurrent foreign provider disables pthread cancellation before entering that graph. A started child disables cancellation before calling its worker. The entry restores the caller’s prior cancellation state after the join, resource settlement and publication of successful scalar results. Pending cancellation can then take effect according to the host’s cancellation policy. [Parent, child and previously disabled cases](../bench/concurrency/owned-channel/cancel.py)

<a id="vc-010"></a>
### VC-010 - Protocol safety and progress are distinct

| Import | Signature vocabulary | Operations and terminal requirement |
| --- | --- | --- |
| `channel` | `@tx`, `@rx` | `channel.send`, `recv`, `try-send`, `try-recv`, `close-tx`, `close-rx`, `peer-closed`; close each granted end on both executable exits |
| `publication` | `@pub:root`, `writer`, `reader`, `granted`, `observed` | `publication.publish NAT`, `acquire`, `read`; finish as `@pub:observed` when granted |
| `transaction` | `@txn:fresh`, `uncertain`, `committed`, `abandoned`, `empty`, `settled` | `transaction.poll-cancel`, `submit`, `reconcile`, `abandon`, `finish-applied`, `finish-unapplied`; return one consistent settled receipt |

The table's state names after the first `@...:` use the same prefix in actual source. Importing names does not grant capabilities. The host grants only declared fresh entry capabilities. Omitted FIFO ends start closed. Publication starts at its root; transactions start fresh.

A cut can pass `@tx`/`@rx` and use `@pub:left`, `@pub:right`, `@pub:split` or corresponding transaction cut syntax. A split must be admitted by that library's rules; it is not a general duplication operator. Compact calls pass only the capabilities in the callee signature. Both exits discharge the corresponding grants.

Single-writer publication permits access after the relevant acquire observes release, under stable-payload assumptions. Transaction uncertainty retains an owner until authoritative reconciliation or another admitted transition settles it. Blind resubmission is not an implicit retry policy.

Queue-pool and mobile-buffer models retain their own API boundaries. The separate network progress checker accepts finite straight-line SPSC networks over reliable capacity-one channels. Every unfinished reachable state can then advance, and weakly fair scheduling completes. Arbitrary actors, recursion, lossy networks and unresponsive peers are outside that result.

## Extensible resource rules

<a id="vc-011"></a>
### VC-011 - Libraries declare the protocol once

The construction library represents an unfinished object by a live value of
type `T`. Bind `publish_pending<T,R>` to a procedure that consumes `T` and
produces `R` on success. On ordinary refusal, `R` stays vacant and `T`
holds the object in its current state. Bind `discard_pending<T>` to a
procedure that consumes that state on either ordinary exit. The library must
be able to discard every state that publication can return. Its contract
determines whether the caller can retry publication.

`publish_or_discard<T,R>` invokes the publisher once and returns `R` on
success. On refusal it invokes the disposer once and propagates refusal.
Core checks the live places on both exits of each binding. A foreign adapter
controls when the finished object becomes visible to the host. For instance,
the FFmpeg stream constructor adds a stream to its context after initializing
the stream. An earlier failure passes the partially initialized stream to its
disposer. [Construction library](../std/construction.vive) ·
[Stream constructor](../../ports/ffmpeg/avformat/context/context.vive)

A primitive library supplies its local/shared state, operation rules and the preservation, interference and partition laws needed by the common semantics. Library composition checks calls, forks, returns and both outcomes using those supplied rules. An ordinary application library can instead be checked procedures over existing operations.

The socket model distinguishes descriptor ownership, duplex streams, write-half shutdown and final close. The host-resource plan model tracks acquisitions/releases and pins backing through pending work. These models are not shipped SSH/HTTP/GPU adapters or automatic source coverage for every resource profile. The [shared resource catalogue](../../surface/spec/SPEC.md#resource-coverage-appendix) defines the broader integration obligation and retains SSH.

Ordinary named-frame state labels describe live physical fields. The source elaborator rejects two explicitly declared states of one frame with the same live-field membership, even when the fields are written in a different order or the declarations are unused. `Frame.checkLayouts_ok_iff` proves that this declaration check accepts exactly when the normalized explicit layouts have no duplicates. It does not make a frame state a nominal protocol phase. The implicit full `%Frame` and empty `%Frame.empty` layouts are not additional declarations, so one explicit alias of either remains legal.

The [published obligation study](../design/protocol-obligations/README.md) retains the earlier two-state counterexample; its library is now rejected before execution. A single-state structural library still permits raw cleanup and an implicit-full finalizer without a transition. Allocation receipts alone do not establish protocol completion. Built-in transaction phases are real checked context facts. Separate Lean custody/two-instance experiments model stronger obligations for statically identified instances, but their generic source/frontend/native integration remains pending.

A specific ordinary library can require an opaque sealed receipt issued by its checked transition. That library contract and typed nominal resources remain separate from structural frame layouts; neither the declaration check nor allocation cleanup proves that a terminal protocol action occurred.

The separate [Source buffered-writer control](../../surface/tests/resources/buffered-writer/README.md)
uses existing ordinary opaque nominal resources and exact transition exit masks.
Clean and Dirty are distinct nominals, not identical frame layouts with phase
labels. Its eight fixed histories pass scripted public results and actual native
file/queue/event observations under an explicit foreign-module grant. Core custody
and opacity do not prove a foreign provider's byte contents: two same-score data
faults remain admitted and are caught by the external observer. Pre-write refusal,
consuming terminal errors and complete byte transfer are this bounded adapter's
contract. Partial/uncertain progress, fsync durability and general native refinement
remain unqualified. A separate four-case Source/native addition qualifies
acquisition failure without a file/owner and queue refusal retaining Clean until
one consuming close; the original eight histories remain immutable. No Core
source, operation or ABI is changed. The separate known-prefix experiment keeps
that Source client unchanged while the provider retains only the unwritten suffix.
Its defining symbolic module exposes a test-only six-word state probe; no Source
or native owner projection is granted. Actual one-byte requests/counts and native
sink/discard observations detect duplicated prefix independently of public scores.
These finite known-progress cases do not cover unknown progress, an arbitrary
kernel short return, durability or general native refinement.

#### Resource channels and session endpoints

The ordinary storage library defines `BufferSender<T>` and `BufferReceiver<T>` as sealed, mandatory resources. A successful send moves one whole `buffer<T>` into a capacity-one FIFO. A refused send retains the sender and the original buffer. A successful receive publishes the queued buffer. Refusal leaves the destination vacant. Closing the receive endpoint with a resident buffer is refused. The FIFO can block while waiting for a peer. A library declaration supplies the promised protocol and both endpoints originate from one checked constructor. [Channel source](../std/owned_channel.vive) · [Actual file and cursor transfers](../bench/concurrency/mobile-buffer/README.md)

The session library indexes each endpoint by its remaining phases. `SessionNext<Tag,Element,Tail>` requires exactly one `SessionMessage<Tag,Element>` at the current phase. The message owns a `buffer<Element>`. A successful send or receive advances that endpoint to `Tail`. A refused send returns the same endpoint and payload. Ordinary finish requires `SessionEnd`, and the library exposes explicit abort for earlier phases. One queue may carry an eight-byte word element and then a sixteen-byte record that owns a Rust cursor. Both use the same whole-buffer transfer declaration. [Session source](../std/buffer_session.vive) · [Mixed-layout native client](../bench/concurrency/typed-wire/README.md) · [Rejected payload mismatch](examples/storage-protocol-payload.vive)

In the capacity-one Lean model, erasing ghost phase tags commutes with each queue step and a successful receive exposes the expected phase. These properties assume a well-typed sender and serialization by the provider. The native provider transports untagged descriptors and must honor its declared custody transitions. [Queue and session theorems](../bench/concurrency/owned-channel/Queue.lean)

## Visibility and named frames

<a id="vc-012"></a>
### VC-012 - Public contracts are closed

A checked nominal projection MUST include `hostView: true` for an actual
borrowed `host` declaration, including an unused or empty schema. Ordinary
records, resources and opaque host-owned records omit this optional property.
This classification comes from the checked declaration, not its fields or
occurrence in a procedure signature. Queries preserve their existing nominal
order, field visibility and `constructible` facts. The marker grants no host
execution or field-access authority; `constructible: true` does not permit
packing or storing a borrowed host value. An older reply without the marker
cannot authorize a new host connector. [Checked query contract](../design/checked-declarations.md)

Surface's bounded [S-MODULE-001](../../surface/spec/SPEC.md#s-module-001)
resolves pure imported domain/helper identities and visibility before emitting
ordinary Core. It uses existing scalar/Result slot, call, range-guard and word
export contracts; no Core loader syntax, instruction, runtime root, host grant
or result ABI changes. Both lowering strategies still submit the complete
emission to Core admission. The Surface graph's private/public checks and source
freshness token belong to that frontend; a Core check alone does not certify them.
The [module evidence](../../docs/spec/results/surface-modules.json) retains
finite reference/native behavior and an admitted changed-dependency control.
The [lexical-name repair](../../docs/spec/results/surface-module-lexical.json)
separately checks contextual Result constructors and defining-module scalar
calls. This frontend correction preserves the same Core operations and ABI;
Core admission alone cannot detect a well-typed call to the wrong lexical helper.
Surface's [S-MODULE-002](../../surface/spec/SPEC.md#s-module-002) additionally
resolves public nominal sums with closed scalar payloads. Their declaration-order
tag and maximum-payload word transport reuse the existing named-outcome ABI;
inactive payload words are zero and traps publish no result. Both emitters still
submit complete generated Core to admission. Nominal identity, constructor
context and public API closure remain frontend obligations. The
[named-module evidence](../../docs/spec/results/surface-module-outcomes.json)
records finite Reference/native output and refused/mutated controls. Public
outcome inputs, nested payloads and borrowed connectors remain outside this
Surface profile. Private resource composition has the S-MODULE-003 boundary below.
The [definite-context inference repair](../../docs/spec/results/surface-inference-contexts.json)
restores valid helper calls inside expressions and different-outcome bindings.
It changes neither these Core contracts nor the reviewed source inventory.
Later [isolated assignment holdouts](../../docs/spec/results/surface-inference-assignment.json)
retain that boundary; assignment-context discovery remains a Surface obligation.

Surface's [S-MODULE-003](../../surface/spec/SPEC.md#s-module-003) admits private
resource bindings behind public scalar/copyable wrappers, using one explicitly
supplied checked Core provider. Canonical Surface nominals remain distinct from
the original Core procedure and resource names. Both import aliases preserve
the provider's declaring origin; generated cleanup uses its validated procedure.
An importer-side spelling cannot substitute a helper or supply a foreign grant.
Existing Core admission and exact declaring-module grants remain required.
Two directly acquired live owners, one retained owner parameter in a private
helper and refusal of acquiring helpers with any live caller owner remain
separate Surface limits. Imported owner transitions, public custody and borrowed
connectors remain excluded. The [physical-owner evidence](../../docs/spec/results/surface-resource-modules.json)
retains exact values, handle events, LIFO finalizations and refused/mutated
controls; a well-typed wrong-owner read demonstrates why admission alone is
insufficient. Core instructions, word transport, trust premises and the reviewed
source inventory are unchanged. No native-refinement theorem is added.

Surface's [S-MODULE-005](../../surface/spec/SPEC.md#s-module-005) additionally
admits public opaque resource interfaces with explicit checked terminal bindings.
Only the defining Surface module can bind Core operations against its resource;
ordinary importers use public operations or retained-owner Surface helpers.
Canonical resource families remain distinct even when both map to the same Core
storage type. This is a Surface visibility check, not a new Core nominal type or
construction grant. The selected finalizer may be private to the Surface module;
generated calls still use checked public Core procedures and preserve any exact
Core declaring-module foreign grant. Terminal bindings consume their owner on
both ordinary exits. Public Surface source signatures do not admit owner values
at a native host boundary; callable exports retain closed values and the existing
word ABI. All emitted calls, joins and exits still require Core admission.
Private-input inference cannot bypass Surface's explicit owner/access and arity
checks. Anchored operations and asynchronous finalization remain excluded.
[Qualification and current limits](../../surface/tests/collections/opaque/README.md)
are separate from Core proofs, external-provider obligations and native refinement.

Surface's [S-MODULE-004](../../surface/spec/SPEC.md#s-module-004) derives a closed
forwarding function from one imported public value contract and named
literal bindings. It emits ordinary calls or the existing bounded inlining path;
there is no runtime closure, new Core instruction or changed word ABI. Correct
formal/actual order, literal range checking, public contract derivation and
source freshness remain Surface obligations. All generated procedures still
require Core admission. S-MODULE-003 private resource implementations may sit
behind the forwarded public value contract when an explicit checked provider is
supplied. Alias calls preserve acquisition summaries, lexical finalizers, LIFO
consumption and exact declaring-module grants. Public owners and general borrowed
connectors remain excluded. The
[qualified observations](../../docs/spec/results/surface-static-forwarding.json)
include asymmetric argument-order holdouts and admitted mutations. Core's
reviewed source inventory and native trust boundary are unchanged. The
[resource-forwarding evidence](../../docs/spec/results/surface-resource-forwarding.json)
also retains physical-owner traces, wrong-literal/owner controls and identical
Core/C emission compared with explicit wrappers. No Core signature, primitive
or word transport change is needed for this Surface elaboration.

The bounded S-MODULE-006 Bytes/count graph additionally permits static
forwarding of one unbound readonly byte input from a real public defined target.
It emits the same ordinary checked byte procedures, call-local windows and staged
outcomes as explicit wrappers; it adds no closure, operation, calling convention
or Core authority. Scalar binding validation, original/Linked module completeness,
context freshness and body-editor exclusions remain Surface obligations. Broader
mutable/escaping/host/Words and no-count forwarding are not admitted by this slice.
Core implementation, reviewed source lock and native trust boundary are unchanged.

Named frames are elaboration-time storage descriptions. `frame Name fields...` declares physical fields; `expose` permits selected word fields as arguments; `state Name fields...` identifies a live subset. Two explicit state declarations of one frame MUST select different field memberships. `%Name` expands all declared fields; `%Name.state` selects a declared live state; `%Name.empty` selects none. An explicit full or empty state is permitted when its layout is unique among the explicit declarations. The physical frame still contains every slot.

A frame's defining file may use its representation. Other files cannot directly name hidden members, manufacture a differently branded result layout or call private procedures. Only word fields can be exposed as ordinary arguments. Calls/cuts still include the hidden physical storage, preserving its ownership checks.

`Vive.Compiler.check` admits parsed modules, including their source origins, frame identities and private visibility. `Vive.Compiler.fromSource` admits one in-memory source module. Surface must preserve its nominal and private boundaries when it lowers source. The numeric control’s API fingerprint applies to that control.

Typed private records and resources use their own defining-module boundary. Foreign callers cannot directly pack or unpack them. The named `read` field grant in VC-005 permits only a scoped immutable projection; unmarked fields remain hidden and composite fields retain their own visibility. An ordinary private record admitted as a key still exposes derived content operations under VC-007; resources and opaque host values are excluded from that key contract.

An opaque host declaration has no packable or projectable source representation, even in its defining file. `pack`, `unpack` and `ref.field` reject it. Only a host grant naming its exact canonical declaring module may attach its nominal Rust binding; importing the declaration does not grant authority to rebind it.

For Vive callees, literal and repeated scalar-call admission depends on the complete checked bodies, including formals reached through recursive helpers. Public formal types and exit occupancies alone do not certify this preservation. A body change that writes a selected scalar or forwards it to an ineligible receiver can change source admission without changing those declaration fields. The complete linked client must still pass Core checking.

Shared field and word reads and borrowed comparisons can preserve a scalar when their checked writes exclude its slot. If a supported primitive has no write summary, its explicit operands and destinations must exclude the selected slot. The register then keeps its value on either ordinary outcome. A callee that writes `buffer.capacity` into the selected formal cannot receive a literal in its place. A declaration summary alone does not establish this fact. Byte-window descriptor exclusions and the separate direct trusted foreign-leaf boundary remain in force.

The typed-storage [checked declaration query](../design/checked-declarations.md) uses the compiler's source loader, checker and procedure-name scope. `Vive.Core.Declarations.fromFile` selects the public view; `withinFile` selects the entry file's lexical view, including its local private procedures and ordinary shadowing. `ofProgram` accepts a parsed program and optional caller origin. A source error anywhere in the linked program, including an imported private body, prevents an interface result. The file loader visits the entry module first, then imports depth first in source order; shared or cyclic imports appear once at their first visit. Procedures and nominals retain textual order within each module.

The compiled `declarations` command and its interpreted entry point also accept `--snapshot FILE` and `--sources FILE`. Both resolve the canonical entry path and use Core’s loader once. Their version-1 JSON replies include `entry` and `sources`, an ordered list of canonical path and exact text pairs. A snapshot checks those same texts and includes the public `interface`. A sources-only query reports the loaded texts even if a procedure body fails type checking. A consumer that reuses an earlier interface must compare the newly loaded sources before relying on it.

A lexical query of a finite float family’s defining file reports the authored name once. For `T:float`, the row retains `params: ["T"]` and its parameter-typed formals, and adds `finiteDomains: {"T": ["f32", "f64"]}`. The public view omits the private family. Generated bodies stay internal, and public host entries retain concrete signatures. The lexical result describes the defining file’s choices. A client must resolve the authored name in its own permitted scope and pass ordinary Core admission at the chosen width.

Each procedure reports its source name, type parameters and key/order bounds, and its formals in declaration order. A formal supplies its resolved type, `entry`, `ok` and `err` occupancy bits, and any single returned-loan or anchored-record view source in `loanFrom`. Type aliases resolve to their denoted types; private procedure freshening does not replace the reported source spelling. The nominal list retains linked record identities and projects their type parameters, declared resource/host-owned flags, nullable declared `anchor`, the required slot type in `anchorView` for a single anchor, pack/unpack permission and readable fields for the selected origin. A reference-root anchor projects as `anchorView: ref<Root>`. A direct slice anchor projects as `anchorView: slice<T>`. An anchor preserves the nominal's declared type parameters; each formal's resolved type and `loanFrom` identify the required concrete view association. The anchor type alone does not identify a caller's live view. Host-owned types expose no source representation; an explicit readable field grants no construction or mutation.

For a `val` formal, the checked declaration includes `valueInput: true` and reports the source name and live occupancy on entry and both exits. Generic specialization preserves that name and the concrete formal types. [Checked declaration example](../bench/scalar-inputs/ValueBindings.lean)

For a result with several declared origins, the JSON query reports their source names in `loanFromAny` and sets `loanFrom` to null. A single-origin result retains its `loanFrom` string. Alternative-origin results omit `pairedFrom`. These are static possible dependencies, not the origin selected at runtime. A frontend must preserve all listed dependencies; the query does not relax exact-view or single-receiver owning-host limits.

A paired formal instead reports its ordered source-name pair in `pairedFrom`, with `loanFrom` null and `loanFromAny` omitted. Its nominal reports the ordered root types in `pairedRoots`; the role field names in `pairedFields` are visible only to an origin allowed to pack or unpack that nominal. The role order is independent of physical field order. A null `anchor` alone therefore does not mean a nominal has no scoped dependency. Query metadata neither grants construction access nor replaces the caller's actual live-view obligations.

For a projected scoped wrapper, the nominal's nullable `anchorField` reports its fixed source field only to an origin allowed to pack or unpack that wrapper. Other callers receive no field name, while the outer `anchor` remains visible. Readable fields of the outer record do not grant access to the wrapper's nested representation or substitute for the exact projection checked at a transfer.

Exit occupancy is conditional on taking that ordinary exit. It supplies no mask for a trapping path and selects no cleanup or protocol-completion policy. The nominal `resource` flag describes a declaration: an ordinary record with `resource: false` may still contain a resource and require cleanup. Inferred generic disposal requirements and fault effects are not part of this query. A frontend must choose the library's finalizer explicitly and check its complete lowered client with Core. Querying a foreign declaration grants no authority to execute it; the declaring-module host grant remains required. The Lean/JSON projection supplies no native layout or C/Rust refinement theorem.

Surface exposes this existing projection through its query-only `core-api` tool; see [VC-012](../../surface/spec/SPEC.md#vc-012) and its [independent adapter evidence](../../docs/spec/results/surface-query.json). The wrapper adds no Core instruction, custody rule, native operation or immutable-source guarantee. Complete lowered clients and foreign execution grants remain separate admission steps.

## Host leaves and callable exports

Surface's bounded [S-LIBRARY-001](../../surface/spec/SPEC.md#s-library-001)
binds private explicit scalar Result or bounded named `Ok`/`Err` prototypes to
public Core word procedures. The named profile admits zero to three scalar
fields per ordinary exit in Core formal order, including empty alternatives and
shared output formals. Surface alternative order determines tags. Existing scalar
Result singleton reconstruction remains separate: each declared named field
requires an actual word. Source calls use distinct value snapshots, including
repeated inputs; ordinary Core callees may mutate or consume those copies while
the Source caller retains its bindings. Selected outputs are copied before
private temporaries are restored/dropped, all active domains are guarded, and
inactive carrier padding is zero, including ignored results and zero-input calls.

Core refusal constructs Source `Err`; Fault unwinds, and an invalid selected
payload traps. Neither failure publishes caller results through native false.
Reference retains source diagnostics; the native boolean ABI supplies no matching
diagnostic channel. Surface owner/transition profiles keep their narrower scalar
retention gate. The generated client preserves relative dependencies, module
privacy, bounded nominal/public Source contracts and explicit final admission.
Actual Source check/API/context/edit tools use the same bounded profile; API
fingerprints describe interfaces, while provider-bound revisions include loaded
private/unused dependencies and canonical targets. Neither grants authority or
freezes imports. Native foreign leaves still require the exact declaring-module
grant, and Reference foreign execution remains unsupported.

Surface [S-LIBRARY-003](../../surface/spec/SPEC.md#s-library-003) adds the narrower
one-root read-only Source connector over existing Core `bytes` calls. Source
resolves declared types before builtin spelling, preserves its synchronous root,
guards half-open windows and separates before-entry refusal from ordinary error
payloads using private checked helpers. Core's public declarations, direct-call
and window inventories, Fault, host pointer/count transport, alias/publication
checks and exact foreign grants are unchanged. Its finite normal qualification
passes the [tool, host, runtime and declaration gates](../../surface/tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md);
the earlier private Source profile retains its own evidence and revisions. This is additive Surface admission in contract85, not a new Core type,
instruction, host permission, implementation or native-refinement theorem.

The S-LIBRARY-001 evidence qualifies a Surface consumer of existing checked word calls; Core
instructions, declarations, occupancy, representation, ABI, grants and theorems
are unchanged. System, owning-host, read-only Rust-host and traversal/model
profiles retain their own boundaries. The
[normal admission qualification](../../surface/tests/libraries/multi-output/admission/CANDIDATE.md)
records actual Source/Core/Reference/native and refusal receipts. Earlier
[scalar bridge evidence](../../docs/spec/results/surface-libraries.json) retains
its historical scope. Source snapshots and finite observations do not establish
general C-renderer refinement or a full Surface resource connector.

Surface's experimental [S-OWNER-001](../../surface/spec/SPEC.md#s-owner-001)
additionally binds one opaque unanchored ordinary nominal through explicit
acquire/edit/take declarations. The unique nominal owner may have a different
Surface parameter name; scalar formal names and physical Core call order remain
exact. S-LIBRARY-021 separately admits only its checked two-retained-word-buffer
provider profile. S-LIBRARY-022 separately permits strict typed forwarders;
other Source-body helpers keep their one-owner cap. This needs no Core forwarding adapter. Ordinary finalization and error policy remain
Surface source; generated cleanup handles modeled Surface trap continuations
only. The owner remains a typed Core local, and all generated joins, calls and
exits require the existing custody checker. Acquisition refusal creates no
owner; consumption precedes returned-word guards. No Core instruction, exit
mask, public word ABI, implicit disposer or foreign grant changes. Anchored
positions, generic/host-owned values, Core Fault, native failure and cancellation
remain outside this connector. This bounded [Surface replay](../../docs/spec/results/surface-owners.json)
is separate from Core's model theorems and does not establish general native
refinement or external protocol completion.


Surface's [S-OWNER-001](../../surface/spec/SPEC.md#s-owner-001) additionally
requires every designated `using` finalizer's complete Source Result to be
non-linear on both arms, after the existing exact take-input/Result checks.
A transfer that consumes its input but publishes an owned output is still a
legal explicit Core operation; it is unsuitable as implicit terminal cleanup.
Supported copyable payloads are not globally restricted to scalar or zero.
S-OWNER-016's stricter phase terminal map remains separate. This changes no Core
operation, occupancy rule, IR, ABI, grant, proof or recursive disposal policy.

Old tools3555 actually admit all four frozen Source APIs; the two invalid
implicit-cleanup emissions fail ordinary Core admission in both modes, without
native execution. Tool40b77 build0/focused96pass0 and qualificationd0de5 pass55
expected statuses (49zero/six Source refusals2),8 Reference/16native positive
observations, full words/sentinels/canaries/prototypes, eight retired executable
ELFs131072 allocated bytes. The positive nonzero copyable cleanup payload is5;
record/named positives remain unrun. Historical phase-only unrolled acceptance
and wrong-working-directory Reference failure remain distinct from corrected
qualification. Full2883 at3555 predates this Source guard; no fresh full suite,
unsafe-native observation or general native theorem is asserted. See the
[packet and limits](../../surface/tests/resources/finalizer-owned-results/CONTRACT.md).

Surface [S-LOAN-007](../../surface/spec/SPEC.md#s-loan-007) adapts at most one
explicit numeric value argument to a checked retained readonly ref<word> at a
private resident producer. Exact names/physical mapping, no input loans, one
ordinary owner reference and a fresh success-only result rooted only in that
owner remain mandatory. Other scalar words and all existing certificates stay.
A copied numeric home receives a local reference; BOTH ordinary call exits drop
query reference then home before Source arms/guards. The resident's independent
owner origin and later resident/adapter cleanup remain checked in emitted Core.
No caller address syntax, escaping query, arbitrary provider purity/fault-cleanup
claim, Core machine/library change or native ABI is introduced.

The private map_get[word,word] adapter supports copied public std.hashmap.get;
its [five-history reuse](../../surface/tests/resources/scalar-reference-residents/QUALIFIED.md) adds lookup/value/snapshot observations
without new input/output case objects. Original malformed-header and corrected
legal/early-home-drop controls stay distinct; normal cleanup and finite runtime
checks do not establish a general native lifetime theorem. Empty/default
wordViews plans keep their previous inquiry representation.

Surface [S-LOAN-006](../../surface/spec/SPEC.md#s-loan-006) adds validated closed
scalar-leaf record results, including nested records, to S005's existing copied
return certificate. Layout width 1..256 and no physical Core carrier are required.
Complete word snapshots/guards, exact retained-view parent and ordered drops are
unchanged. Outcome record payloads, nested outcomes and owning/borrowed fields
remain excluded. The [five new behaviors](../../surface/tests/resources/resident-record-returns/QUALIFIED.md) use three old numeric
tuples with NEW outputs plus two new tuples; no old case object is reused.
This Model-only result predicate changes no lowering/Core/native ABI or theorem.

Surface [S-LOAN-005](../../surface/spec/SPEC.md#s-loan-005) permits only typed,
per-return certified scalar/Bool or flat scalar-outcome copies from a lexical
resident arm over its sole original explicit retained-view parent. Exact producer,
role, binder, parent duty, expected custody and expression/result type must agree.
Local-owned/edit/pending/view-hole and nested/owning/borrowed results stay out;
S-LOAN-006 separately permits validated scalar-leaf records, not outcome record
payloads. Existing outer loop and other live-arm restrictions are unchanged.

Expression evaluation receives no caller publication destination. Independent
result words and all selected guards complete while both references remain live;
resident then adapter drop and outer-cleanup restoration precede publish. Traps
retain intrinsic reference-before-caller cleanup. Conditional nonreturning paths
restore their live cleanup context; match fallthrough is Ok-falls OR Err-falls.
Err closes only adapter. Actual emitted Core still checks occupancy/lifetimes.
The [two-cohort gate](../../surface/tests/resources/resident-copied-returns/QUALIFIED.md) distinguishes eight reused find inputs from
three new guard cases; predecessor conditional-view return refusals are narrowly
adopted and the owned-parent return stays refused. No Core operation/checker/IR
or native ABI, generic/public loan or native-refinement theorem is added.

Surface [S-LOAN-004](../../surface/spec/SPEC.md#s-loan-004) adds outer count-BODY
resident reads under S003's same exact explicit retained-view parent, sole
policy-free/non-temporary duty and checked entry/current custody equality.
Catalog/module/call/binder and parent origins remain mandatory. Only the prior
outer-count exclusion is adopted; no header/nested/edit/owned-local or broader
resource profile is added. Existing count bound capture, immutable index/type,
scalar snapshots, latch and checked reference vacancy rules remain authoritative.

The original live Ok arm falls through and closes resident then adapter before
later work/backedge; S-LOAN-005 separately permits certified copied returns. Ordinary producer Err closes the adapter before prefix
return; selected traps retain existing cleanup. The [count cohort](../../surface/tests/resources/resident-word-count/QUALIFIED.md)
reuses eight exact while-scan case objects with zero new inputs and unchanged root
callers. Earlier refused count and failed literal-control/corrected-snapshot
receipts keep their original meaning. No Core/lowerer/ABI, general loop loan,
termination, performance or native-lifetime proof follows.

Surface [S-LOAN-003](../../surface/spec/SPEC.md#s-loan-003) permits direct resident
matches only in an outermost while BODY over the sole policy-free, non-temporary
ordinary retained duty of an exact explicitly typed incoming view formal. Checked
entry/current duty state and all existing catalog/module/call/binder/parent-origin
facts must agree. The original while profile grants no header, nested/count body,
edit or owned-local permission; S-LOAN-004 separately admits the outer count BODY
under the same retained-parent obligations. Resuming the outer context after a closed scalar inner loop
does not admit a loan inside that inner body.

The live Ok arm retains S001's restrictions, except S-LOAN-005's separately
certified retained-view copied returns;
resident then adapter must end before later scalar work or backedge. Err closes
its adapter before ordinary prefix return; traps close live references before
owning-caller cleanup. Existing Core control flow/reference vacancy checks apply
per iteration; no Core instruction/checker/IR, lowerer or native ABI changes.
The [eight new scan histories](../../surface/tests/resources/resident-word-loops/QUALIFIED.md) keep sum/prefix, later mutation
and third-iteration guard behavior separate from old lifetime contexts. Neither
finite scans nor completed Core checks prove general loop termination or native
lifetime refinement; escaping/generic/iterator/public loan ABI stays excluded.

Surface [S-LOAN-002](../../surface/spec/SPEC.md#s-loan-002) admits private resident
roles/producers inside a Source library behind public scalar-copying wrappers. An
incoming retained view Vector keeps its exact parent duty; the local resident
and adapter still end before return. An inside-helper trap settles those before
the owning caller's unchanged cleanup. Cell and the loan-producing interface
remain private, with no public/native borrowed-value transport.

Resolve/module facts may defer only syntax-qualified private resident candidates;
actual catalog producer registration, Source module/finalizer origins, exact
call/binder and parent-duty checks remain mandatory. Provisional classification
is not a certificate of admission or permission for ordinary pending resources.
Existing ownership/reference checks and drops suffice; no Core/lowerer/ABI change.
The [module cohort](../../surface/tests/resources/resident-word-modules/QUALIFIED.md) reuses all eight original lifetime contexts
exactly, rather than creating new inputs; earlier local controls retain their
own pins. S-LOAN-003 separately admits outer retained-view while-body reads;
loop-carried/nested/package/general escaping loans and native lifetime proofs
remain outside this module extension.

Surface [S-LOAN-001](../../surface/spec/SPEC.md#s-loan-001) separately registers
a private resident word role and actual vector_get[word] producer in a standalone
local finalized Vector family. Exact parent DutyId and call/binder certificates
restrict it to a direct matched Ok arm that falls through, except for
S-LOAN-005's separately certified retained-view copied returns. Numeric copies/guards
and scalar branches are permitted; resource operations, control transfers,
loops/tasks/acquisition/nesting and any resident copy/store/pass/escape reject.
This is not ordinary ownerType or pending/module/resolver authority widening.

Existing Core references enforce the physical parent relation. Normal completion
drops the resident before its adapter before later parent use; inside-arm trap
cleanup drops resident, adapter and original parent in that order. Err drops only
the adapter before its arm. The [finite cohort](../../surface/tests/resources/resident-word-loans/QUALIFIED.md) keeps controls,
expected Core refusals, raw output/free/liveness observations and sanitizer checks
separate. Complete checked graph admission remains required; neither Source plan
metadata nor native callbacks alone prove general lifetime/native refinement.
No Core operation/checker/IR, generic owning loan or public native Cell ABI is added.

Surface [S-LIBRARY-044](../../surface/spec/SPEC.md#s-library-044) maps provider
backed search queries to existing `lower_bound`, `upper_bound` and
`binary_search` span procedures through private named-sum prototypes (the
std.utf8 pattern). lower and upper are single-exit total queries over
readonly spans with retained data and key formals; binary_search publishes
the position on both edges, and the flat Search outcome preserves the
insertion index on its reachable Err edge. The S-MODULE-011 provider-leaf extension admits the shared
module in composed client graphs; the sorted unsigned span precondition and
span-relative indices are unchanged.

Surface [S-LIBRARY-043](../../surface/spec/SPEC.md#s-library-043) maps checked
hashmap entry procedures to existing `map_remove_entry[word,word]` and
`map_take_entry[word,word]` through the flat Removal named outcome. Its
checked frames retain the editable map on both ordinary exits; the Ok edge
publishes two fresh words in formal order and refusal reconstructs the
declared singleton. remove_entry adapts one copied scalar onto one loan-free
retained ref<word> formal through the checked word-reference adapter, whose
reference and home close on both edges before any Source arm; take_entry
binds through the plain word path. Guard ordering and refusal-time retention
use the existing Core implementation and calling convention.

Surface [S-LIBRARY-042](../../surface/spec/SPEC.md#s-library-042) maps provider
backed bytes comparison to existing `byte_equal` and `byte_compare` through
private named-sum prototypes (the std.utf8 pattern). Both Core procedures are
single-exit total queries over readonly byte views; the nullary facade Err
arms are unreachable. The S-MODULE-010 provider-leaf extension admits the
shared module in composed client graphs; loader replay, private binding
locality and exact carrier matching remain enforced.

Surface [S-LIBRARY-041](../../surface/spec/SPEC.md#s-library-041) maps checked
deque remainder verbs to the existing `deque_rotate_left[word]`,
`deque_rotate_right[word]`, `deque_make_contiguous[word]`,
`deque_swap_remove_front[word]`, `deque_swap_remove_back[word]`,
`deque_truncate[word]` and `deque_clear[word]` frames. Its checked frames
retain the editable deque and the scalar snapshots on both ordinary exits;
the swap_remove variants publish one fresh word. Guard ordering, the
head-only full-ring path, the structurally unreachable make_contiguous Err
and the retained backing use the existing Core implementation and calling
convention.

Surface [S-LIBRARY-040](../../surface/spec/SPEC.md#s-library-040) maps checked
deque edit verbs to existing `deque_swap[word]`, `deque_remove[word]` and
`deque_insert[word]`. Its checked frames retain the editable deque and the
scalar snapshots on both ordinary exits; remove publishes one fresh word.
Guard ordering, the nearer-endpoint hole shift and refusal-time ring retention
use the existing Core implementation and calling convention.

Surface [S-LIBRARY-039](../../surface/spec/SPEC.md#s-library-039) maps checked
vector edit verbs to existing `vector_swap[word]`, `vector_clear[word]` and
`vector_truncate[word]`. Its checked frames retain the editable vector and the
scalar snapshots on both ordinary exits and publish only the singleton Done(0)
or Refused(0). Refusal ordering, the retained backing and the by-name scalar
matching use the existing Core implementation and calling convention.

Surface [S-LIBRARY-038](../../surface/spec/SPEC.md#s-library-038) maps checked
deque capacity reservation to existing `deque_reserve[word]` and
`deque_reserve_exact[word]`. Its checked frames retain the editable deque and
the scalar snapshot on both ordinary exits and publish only the singleton
Done(0) or Refused(0). Guard ordering, the rounded versus exact growth
targets and refusal-time ring retention use the existing Core implementation
and calling convention.

Surface [S-LIBRARY-037](../../surface/spec/SPEC.md#s-library-037) maps checked
word-map clearing to existing `map_clear[word,word]`. Its checked frame
retains the editable map on its single reachable ordinary exit and publishes
only the singleton Done(0). The drain's no-allocation retention of the
backing and its usable capacity use the existing Core implementation and
calling convention; the facade Err arm is unreachable.

Surface [S-LIBRARY-036](../../surface/spec/SPEC.md#s-library-036) maps checked
word-map capacity management to existing `map_reserve[word,word]`,
`map_shrink_to[word,word]` and `map_shrink_to_fit[word,word]`. Its checked
frames retain the editable map and the scalar snapshot on both ordinary exits
and publish only the singleton Done(0) or Refused(0). Rehash placement,
the eight-bucket floor, fitting-request no-ops and refusal-time map retention
use the existing Core implementation and calling convention.

Surface [S-LIBRARY-035](../../surface/spec/SPEC.md#s-library-035) maps checked
word-map membership and emptiness to existing `map_contains[word,word]` and
`map_is_empty[word,word]`. The contains frame retains the editable map and the
key snapshot on its single ok exit; the is_empty frame retains the borrowed
view. Both publish one fresh word. Both Core procedures are total with no failure edge; the facade Err arms
are unreachable and carry the singleton Refused(0). Probes request no
allocation and the existing insertion, growth and calling conventions are
unchanged.

Surface [S-LIBRARY-034](../../surface/spec/SPEC.md#s-library-034) maps copied
word-map upsert to existing `map_put[word,word]`. Its checked frame retains
the editable map and the scalar key/value snapshots on both ordinary exits and
publishes only the singleton Done(0) or Refused(0). In-place replacement and
absent-key insertion use the existing Core implementation and calling
convention; the insert-only duplicate contract is unchanged.

Surface [S-LIBRARY-033](../../surface/spec/SPEC.md#s-library-033) maps copied
word-map removal to existing `map_remove[word,word]`. Its checked frame
retains the editable map and scalar query on both ordinary exits and publishes
one fresh word only on success. The Source adapter uses the existing retained
owner binding. Probe-chain repair and nonallocating removal use the existing
Core implementation and calling convention.

Surface [S-LIBRARY-032](../../surface/spec/SPEC.md#s-library-032) binds the
existing concrete word/word hash-map init, immutable len/capacity, retained insert
and consuming drop contracts. Source key/value actuals are scalar snapshots;
physical input retention/refusal does not publish extra Source outputs. Duplicate
insert returns 0 while preserving the resident pair. Capacity remains usable
entry capacity under the existing Core policy.

The Surface provider now checks actual concrete-word key/property obligations
and preserves all residual conditional, nominal, binding and opaque selected-call
requirements. Strict decoding preserves the existing checked-declaration wire
projection; malformed entries fail rather than dropping requirements. Legacy
explanation defaults are not exact recovered source origins. This remains a
trusted transport/admission boundary, not a theorem about arbitrary wire input.
The [subset cohort](../../surface/tests/stdlib/hashmap/QUALIFIED.md) keeps its five independent cases and original
loss/refusal baselines separate. No Core machine/library/ABI change, lookup,
resident-payload readback, general key family or performance/native proof follows.

Surface [S-LIBRARY-031](../../surface/spec/SPEC.md#s-library-031) binds concrete
vector_replace_word through ordinary std.vector.replace. The new Core library
helper copies its scalar index/item into locals, uses existing checked buffer
exchange and assigns the displaced word to a fresh success-only output. Live
replacement preserves length/capacity and other positions; bounds refusal
preserves contents. Caller Source scalars remain unchanged and the original
owner identity is retained on both ordinary exits.

This changes Core library source and one Source alias, not Core language/checker/
IR, compiler tools, provider live-input publication, lowerer or native ABI. Exact
scalar/owner/vacancy/drop and cleanup rules remain. The [finite cohort](../../surface/tests/stdlib/vector-replace/QUALIFIED.md)
keeps eight independent literal histories separate from earlier mutation/query/
full pins; generic owning exchange, escaped references, extra owners and native
owner entries remain outside this profile. No performance/native theorem follows.

Surface [S-LIBRARY-030](../../surface/spec/SPEC.md#s-library-030) supplies ordinary
Source std.deque bindings for existing word init, front/back push/pop, immutable
len/capacity and consuming drop. Exact Source nominal/finalizer, one-owner,
scalar snapshot/fresh-output and ordinary exit maps remain unchanged. Ring order,
capacity rounding and refused growth retain the existing Core library contracts;
Count transport is not a promise of full-range allocation.

The [module cohort](../../surface/tests/stdlib/deque/QUALIFIED.md) independently qualifies eight finite literal
histories through one imported Source candidate. Its contents/order/allocation
observations are distinct from earlier direct-deque and S029 query evidence.
Readonly references still end before scalar guards/cleanup. No Core library,
compiler/checker/IR, grammar, ABI or provider change, public native owner entry,
clear/iterator/escaping/generic-owning API or performance/native theorem follows.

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

Surface [S-LIBRARY-029](../../surface/spec/SPEC.md#s-library-029) extends the
single-resource immutable adapter to existing ordinary opaque Core named carriers
with exact all-word arguments/arity, no host ownership, construction, anchor or
paired roots. The actual catalog revalidates ordinary classification even for a
preexisting carrier map. Exact referent, both-exit retention, no loans, named
scalar inputs and word/singleton outputs remain mandatory. A lowerer shape check
alone is not an unforgeable certificate; complete emitted Core must still admit.

Existing opaque deque readers supply the [finite cohort](../../surface/tests/resources/nominal-views/QUALIFIED.md).
Source nominal/finalizer/live-duty identities remain exact for the same Core
carrier. Existing ref.local and drop, readonly/module guards and ordinary cleanup
remain; no Core library/operation/checker/IR or native ABI changes. This grants no
host/anchor/field exposure, generic escaping reference, global purity or callee-
fault-unwinding theorem; earlier vector and accumulated full pins remain separate.

Surface [S-LIBRARY-028](../../surface/spec/SPEC.md#s-library-028) adds ordinary
std.vector insert/remove/swap_remove aliases to existing checked word instances.
Insert preserves order and permits the live-end index; remove compacts in order;
swap_remove moves the previous last word into the selected position. Ordinary
bounds or growth refusal retains the vector and its original contents. Remove
success publishes a fresh word; insert publishes only its declared singleton.

A taking item or edited index is a private scalar snapshot, not movement or
mutation of the caller's Source value. Existing checked masks, exact owner maps,
value-input/snapshot handling and vacant-output rules remain authoritative.
The [twelve-history cohort](../../surface/tests/stdlib/vector-mutations/QUALIFIED.md) records actual outcomes, ordered
contents and scalar reuse at separate pins. No Core procedure/compiler/checker,
lowerer, grammar, ABI or ownership permission changes; generic/owning element
copy, escaping borrows and native owner entry remain excluded. S-LIBRARY-031
separately adds concrete word replacement through a fresh-output library helper.

Surface [S-LIBRARY-027](../../surface/spec/SPEC.md#s-library-027) adds an ordinary
Source std.vector.find helper over existing length and indexed word reads. Its
Search outcome distinguishes first Found(Count), Missing and ReadRefused. Empty
or exhausted search is Missing; actual len/get refusal is ReadRefused. The caller
retains the vector, readonly access and unchanged contents/capacity. Existing
local element and outer resource loans end before scalar Source continuation.

The original helper uses ordinary while/statement matches and existing checked
index arithmetic; S-ITER-004 separately permits its counted spelling. S027 itself
changes no count-loop gate, Core library/checker/IR, compiler, ABI or provider
rule. The [search cohort](../../surface/tests/stdlib/vector-find/QUALIFIED.md) keeps eight finite literal histories,
full-word-key scope and normal-provider ReadRefused noncoverage distinct. Earlier
query pins stay separate; no MAX extent/exhaustion, escaping/generic borrow,
native owner entry or performance/native theorem result follows.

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

Surface [S-LIBRARY-026](../../surface/spec/SPEC.md#s-library-026) admits exactly
named scalar value inputs beside S024's single ordinary word-buffer resource view;
S-LIBRARY-029 separately extends the eligible ordinary carrier classification.
The checked frame retains its one immutable reference and every incoming word on
both ordinary exits, with no loan/origin metadata. The Source plan records only
the mapped reference index in ownerViews; scalar snapshots and formal order use
the existing lowerer. Both-exit drop of the outer reference remains mandatory.

The ordinary Core vector_read_word helper borrows an immutable word cell, copies
with ref.word and drops the local before return. Bounds refusal returns without
a live cell loan; spare capacity is not initialized length. Source std.vector.get
returns Value or ordinary Empty(0) without moving the owner or escaping a borrow.
No Core primitive/checker, lowerer or native ABI changes; generic/owning-element
copy and escaping references remain excluded. The [query/read cohort](../../surface/tests/stdlib/vector-get/QUALIFIED.md)
keeps actual checked-header and execution pins distinct from length/capacity tests.

Surface [S-LIBRARY-025](../../surface/spec/SPEC.md#s-library-025) adds std.vector
capacity through the S024 call-scoped immutable resource adapter. The Core
ordinary vector library adds capacity beside len, reading the existing capacity
operation through an immutable reference. The word instance returns capacity in
element slots, independently of live length; it neither allocates nor writes
backing. Its checked reference remains retained on both ordinary exits, with the
existing scalar-output/singleton projection. Source custody, exact finalizer
origin, readonly authority and temporary-reference drop obligations remain S024's.

This changes library source and adds a Source binding, not compiler tools, Core
operations/checker/IR or native ABI. The [capacity cohort](../../surface/tests/stdlib/vector-capacity/QUALIFIED.md) pins
new library source separately from unchanged tools; prior length/split/shrink
results remain separate. No general escaping borrows, indexing, native owner
entry, full allocation/exhaustion or performance/native theorem claim follows.

Surface [S-LIBRARY-024](../../surface/spec/SPEC.md#s-library-024) adapts one
ordinary finalized word-buffer Source owner to an existing call-scoped immutable
Core reference. S-LIBRARY-029 separately adds catalog-revalidated ordinary nominal
carriers without changing this original cohort. The checked frame has exactly one incoming reference retained
on both ordinary exits, no loan/origin metadata, and only vacant word outputs or
scalar singleton reconstruction. S-LIBRARY-026 separately permits exactly named
retained scalar value inputs; the original no-extra-input cohort remains intact. Lowering uses existing ref.local
and drop, preserving the parent's home and Source custody. Both ordinary
continuations drop the temporary before payload guards, publication or cleanup;
complete generated Core must satisfy the existing loan checker. No Core checker,
operation, IR, native owner ABI or foreign grant changes are introduced.

The Source std.vector len binding selects existing vector_len[word]. Source view
formals retain readonly authority: forwarding the same original formal for edit
or take now rejects; view-to-view remains available. Mutating helpers must declare
edit and receive edit authority. Existing reference typing does not establish
global purity, arbitrary lifetime safety or callee-fault unwinding. The
[dedicated qualification](../../surface/tests/stdlib/vector-views/QUALIFIED.md) records actual query and cleanup
coverage separately from the earlier split/shrink cohorts. Generic, stored or
escaping resource borrows and indexing remain separate work; S-LIBRARY-025
separately supplies the checked capacity accessor.

Surface [S-LIBRARY-023](../../surface/spec/SPEC.md#s-library-023) supplies the
ordinary [std.vector](../../surface/std/vector.vive) module over existing checked
word-vector procedures. Public Count/Value span the unsigned word domain and API
big bounds retain the existing exact JSON rule. Opaque Vector/finalizer and
explicit init/push/pop/release/reserve/shrink/split bindings use current owner
maps; append remains a strict S022 wrapper over a private S021 provider. No
compiler-profile, type, IR, grammar, ABI, borrow/generic/owned-element or grant
change is introduced; Source owner contracts are not native owner entry authority.

The [qualification](../../surface/tests/stdlib/vector/QUALIFIED.md) credits module/API admission separately
from ten new init/push/pop/release/split runtime histories. Reserve/append/shrink
are binding-admitted only in this cohort. The unchanged nondecreasing-realloc
observer cannot qualify contraction and is unchanged. A separate
[eight-history shrink cohort](../../surface/tests/stdlib/vector-shrink/QUALIFIED.md)
now executes shrink_to/shrink_to_fit and their init/push/pop/release paths. Both
call modes run O0/O2 and O1 AddressSanitizer/UndefinedBehaviorSanitizer; a new
contraction-aware observer reports actual raw words and completed resize events.
This adds finite execution coverage without changing Core, the compiler, library,
ABI or Source contract. Original split and earlier append/full pins stay separate.
MAX index coverage is not full-word element/exhaustion proof; no backing-address,
finalizer-order, performance or native theorem claim follows.

Surface [S-LIBRARY-022](../../surface/spec/SPEC.md#s-library-022) admits only
strict typed singleton-return-call paths ending at already checked private S021
providers. Two explicit edit ordinary resource formals and an identical singleton
numeric Result, exact procedure CallInfo/formal origins and empty declared/
inferred Source effects are mandatory. Empty Source effects do not prohibit the
Core mutation already authorized by edit. Reverse seeded closure derives only
paths reaching real provider seeds; unseeded cycles/prototypes do not qualify.

Only the exact derived forwarding target/site can use captured retained formal
identities. External callers still require distinct local ordinary duties. Old
single-owner, arbitrary-body, scalar/resource-free and provider rules remain.
Existing export shorthand, immediate alias calls, value/name mapping, shared/
inline transport and cleanup state suffice; public Source wrappers retain the
native owner S_ENTRY boundary. No Provider/Pipeline/Model/lowerer/Core instruction,
ABI, grammar, schema or grant changes. The [qualification](../../surface/tests/collections/retained-forwarders/QUALIFIED.md)
reuses the exact ten S021 histories across composition routes, not new oracles,
and separates prior full/focused cleanup evidence from this finite feature.

Surface [S-LIBRARY-021](../../surface/spec/SPEC.md#s-library-021) binds private
explicit provider prototypes with exactly two edit ordinary finalizable resources
and singleton-domain scalar Result arms. The actual checked frame must have only
two incoming word buffers, both retained on both exits, no loans/extras/outputs.
Mapping is exact checked name plus carrier and one-to-one completeness; original
single-owner unique-carrier mapping remains unchanged.

Actual arguments resolve to distinct live locally owned Source duties, excluding
Source retained/incoming or staged operands outside S022's exact certified
forwarding site. That Source restriction is separate
from Core both-exit retention. Existing nominal/finalizer/producer authority and
ordinary local policy remain, with no duty removal/reordering. The existing call
plan/lowerer carries both edit inputs and their cleanup links; content semantics
remain the checked callee's. Logical duty distinction does not prove foreign
backing disjointness. No Core instruction, ABI, grant, Source-body owner-cap,
public owner entry or general loan/owned-element transport changes. The
[qualification](../../surface/tests/collections/retained-pair/QUALIFIED.md) keeps frame queries, old admission and finite
actual collection/cleanup observations separate, with no native theorem or
performance claim.

Surface's [S-LIBRARY-002](../../surface/spec/SPEC.md#s-library-002) separately selects
explicit private public-Core instances at `word`. Its selected terminal operation
determines an exact `buffer<word>` or opaque unanchored ordinary nominal type.
Distinct Surface resources remain nominal even when their Core representation
matches. Scalar arguments receive distinct snapshots that the callee may consume;
old implicit owner/transition gates remain narrower. Finalizers consume the sole
live owner on both ordinary exits. Scoped, paired, slice-attached, host-owned and
constrained instances remain excluded. This uses existing generic substitution,
occupancy, privacy and callable export rules; it changes no Core operation,
layout, authority, fault policy or public ABI. The complete generated client
still requires Core admission. [Finite qualification](../../surface/tests/collections/direct/README.md#surface-qualification)
is separate from Core proofs and native/provider obligations.


Surface's [S-OWNER-002](../../surface/spec/SPEC.md#s-owner-002) also uses existing
checked calls for one consumed opaque input and one returned owner output live
on both ordinary exits. Both source arms bind that same returned slot and nominal
before scalar guards. Core's actual exit selects the arm, including error zero;
Surface's declaration order does not alter the exit. Modeled Surface traps invoke
the returned owner's selected consuming handler, never the consumed input's old
handler. Terminal handler admission remains a separate both-exit duty. A held
cursor can therefore be released and its returned transaction aborted by ordinary
checked library code without treating close as release. No Core instruction,
public word ABI, implicit disposer, foreign authority or Core Fault policy
changes. This first Surface bridge excludes retained-input refusal, differing
returned slots, loans and cancellation; [finite integration evidence](../../docs/spec/results/surface-owner-outcomes.json)
is distinct from Core's modeled theorems and native correctness.

Surface's [S-OWNER-003](../../surface/spec/SPEC.md#s-owner-003) additionally maps
an input retained on Core refusal into a fresh arm binding, while success binds
one newly produced owner. The old Surface input name ends on both paths; the
retained physical slot is neither copied nor discarded. The selected owner and
terminal handler precede scalar guards. Ordinary source explicitly decides how
to settle a refusal; no retry, abort, unchanged-content promise or error integer
is inferred. The [retained-input replay](../../docs/spec/results/surface-retained-owner.json)
checks finite modeled/native behavior separately from query occupancy and Core
proofs. This source extension adds no Core instruction, exit rule, foreign grant
or public ownership ABI and still excludes loans, cancellation and ownerless success.

A later [combined retained-input replay](../../docs/spec/results/surface-retained-core-43d8.json) used the exact `8c8a9d89` Surface/Core source composition with the existing qualified `43d8fa02` Core tools. GCC 13 passed 60 reference and 180 native observations across the base and returned-payload guard corpora, both emission strategies and O0/O2/sanitizers, with source/authority refusals and edit controls retained. This postimplementation check supplements the original source-pinned evidence; it adds no compiler build, general native proof or timing claim.

Surface's [S-OWNER-004](../../surface/spec/SPEC.md#s-owner-004) lowers one private
`edit` owner parameter to an existing typed Core formal live on both exits.
Nested helper calls forward that slot without copying it. A checked Surface
trap returns through the private Core error edge with the owner retained; the
owning caller selects cleanup once. Ordinary `Err(0)` remains outcome data on
the normal edge. Source checks prohibit consuming/replacing the helper input,
which cannot be established from occupancy metadata alone. The
[helper evidence](../../docs/spec/results/surface-owner-helpers.json) distinguishes
native event/outcome checks from admission: a swallowed trap can admit despite
returning the wrong result. Core Fault, provider behavior and native correctness
retain their existing boundaries. No Core instruction, public owner ABI or
implicit-disposal rule changes.

Surface's [S-OWNER-005](../../surface/spec/SPEC.md#s-owner-005) admits ordinary loops
whose condition, back edge, break and continue preserve the entry owner bindings.
Its lowering uses existing checked Core edges and typed calls. A body that
consumes and returns does not remove custody on the separate zero-iteration exit;
the owning caller's modeled-trap handler remains active there. Private `edit`
helper returns retain their input. The [real-file loop evidence](../../docs/spec/results/surface-owner-loops.json)
keeps exact results, events and cleanup counts separate from Core admission.
No Core instruction, ABI, owner disposal rule or general loop/native proof changes.

Surface's [S-OWNER-006](../../surface/spec/SPEC.md#s-owner-006) extends this
client profile to four ordinary simultaneous opaque acquisitions, with strict reverse-acquisition
consumption. Existing Core typed slots, calls and custody joins supply the
boundary; no Core operation, public ABI or implicit disposer changes. Selected
Surface traps chain the remaining handlers inner before outer. The continuing
branch's live state determines cleanup after a join. Ordinary outcomes and
finalization policy remain explicit Surface code. The [two-file evidence](../../docs/spec/results/surface-nested-owners.json)
checks physical identity and event order separately from reference values and
Core admission; a wrong same-nominal handle can admit while violating behavior.
The [four-file extension](../../surface/tests/resources/stack-four/CONTRACT.md)
uses the same typed-slot/call boundary and preserves the historical two-file
controls. S-ITER-002 separately admits four for standalone implicit one-family
count graphs; explicit-instance/imported count graphs and separately single-owner
profiles stay at one, as do incoming ordinary helper/provider-call owner bounds. Explicit `keep` retains its
existing cause policy; a complete fixture event log is separate from the public
error value. New Source admission changes no Core operation, nominal layout,
private grant, native ABI or historical review lock. The full four-file receiver
at `3bb5b8990` passes62 Reference/124 native observations plus a separately
detected event-order mutation, with runner/supervisor exit0. The original
mixed-cache failure remains retained; no native-refinement theorem follows.
This bounded connector does not acquire borrowed/paired support or a guarantee
for Core/native/provider faults, cancellation or external completion.

Surface's bounded [S-OWNER-007](../../surface/spec/SPEC.md#s-owner-007) emits a
private typed procedure with one retained word-slice view and one incoming
opaque duty anchored to that exact view. Its public Core terminal must consume
the duty on both ordinary exits. Surface rejects modeled traps before that
consumption and keeps the view on either generated procedure exit; later traps
publish no closed-value outputs. Core still checks all source origins, private
visibility, nominal arguments, exact view identity and ordinary occupancy. An
equal-range empty sibling cannot substitute. No Core instruction, private issuer,
disposer, native owning transport or asynchronous completion rule changes.
The [two-origin receivers](../../surface/tests/operations/retire/README.md) test
this bounded connector; they establish no general native-refinement theorem.

Surface's [S-OWNER-008](../../surface/spec/SPEC.md#s-owner-008) separately
forwards a closed public operation with one retained exact word-slice root.
It preserves every remaining role's nominal arguments, anchor, entry occupancy
and both ordinary exit sets in a private flat procedure. Bound word literals
become private locals and are dropped on both exits; a retained word may still
be overwritten by the provider. Returned backing and a late-ack duty remain
separate live values. This creates no stored product, host grant, private
constructor or implicit cleanup. Existing Core admission checks the generated
procedure, including exact-view substitution and visibility. The
[source and runtime receivers](../../surface/tests/operations/split/README.md#private-source-forwarding)
exercise this bounded path; they do not qualify external completion or add
Surface access to `split.call` or generic-call inference.

Surface's [S-OWNER-009](../../surface/spec/SPEC.md#s-owner-009) extends that private
caller with bounded ordinary success/refusal bodies. It admits explicit raw-word
initialization, word-buffer exchange with a stated refusal continuation, disposal
of live words/backing and complete role returns. The exact root and every opaque
duty remain accounted for. Unwritten exits are identity forwards; written exits
must name every remaining non-root role. Core's existing checker admits the whole
generated procedure. The Surface compiler must preserve formal order, closed
types, exact anchors and both ordinary live sets; return-list permutations cannot
reorder its private ABI.

This is a Surface admission change only. Core ownership, refusal, visibility,
host transport and buffer-contraction rules remain unchanged. No new primitive,
runtime allocation, pending finalizer or external-event authentication is implied.
Raw observed words acquire no Surface numeric-domain guarantee. The
[public-tool and independent behavior gates](../../surface/tests/operations/composition/ADMISSION.md)
are separate from historical direct-probe receipts and from any general proof.

Surface's [S-OWNER-010](../../surface/spec/SPEC.md#s-owner-010) adds bounded nested
calls within that standalone private unit. It selects public callable operations
from the initial provider and preserves complete live roles on both ordinary
exits. Named word results use canonical semantic-field order; bare membership
lists do not reorder outputs. Each generated call and the complete procedure
still undergo ordinary Core admission. The exact word-slice root is unchanged.
This adds no Core instruction, host grant, stored linear-frame sum or captured
continuation. It does not widen immutable-byte descriptor, projected-wrapper or
paired-position admission. See the [normal-tool qualification gates](../../surface/tests/operations/settlement/nested/source/integration/ADMISSION.md).

Surface's [S-OWNER-011](../../surface/spec/SPEC.md#s-owner-011) additionally declares
caller-held incoming roles by selecting an existing public formal tied to the
same exact root. The selector does not construct or authenticate the value.
Static terminal handlers forward their two ordinary exits with all untouched
roles. Every outer join still requires an identical complete frame; no stored
linear sum or captured region is introduced. This adapter emits existing private
procedures and calls. Core's ownership, visibility, immutable descriptor and host
admission rules are unchanged. Ordinary Core checking and independent behavior
tests remain required; source-only revision checks do not certify stale provider
bindings. [Surface qualification](../../surface/tests/operations/whole_read/lexical/ADMISSION.md)

<a id="vc-013"></a>
### VC-013 - The selected host path must admit the values

Surface Core emission anchors a relative provider argument to its loading
working directory before calculating the output import. Core continues to
resolve an emitted relative import from the importing Core file. This path
correction changes no checked operation, provider grant, native ABI or requested
Catalog identity, and does not dereference provider symlinks.

Core admits host schemas and procedures through the same frontend as word, storage and protocol operations. A declaration of the form `host Record field:Type ...` gives field projections their nominal types. Bind read-only inputs with `val` and declare scratch with `locals`. A host read can call a scalar helper or feed an owned buffer in the same checked procedure.

<a id="mapped-c-records"></a>
#### Borrowing application records from C

Add `--c-host FILE` after the procedure and symbol arguments of `nativeC export`, `export-many` or an `export-local` source group to bind its logical host records to application types. One mapping covers every record and field reachable from the selected exports, including slice elements. From `core/`, export the row inspection procedure with its C binding and native interface report. [Source](../tests/integration/checked_optimizer/members.vive)

```sh
fixture=tests/integration/checked_optimizer
out=$(mktemp -d)
lake exe nativeC export-many --interface "$out/interface.json" \
  "$fixture/members.vive" "$out" inspect vive_inspect --c-host "$fixture/members.c-host"
```

The binding describes the logical records in terms of existing C structs.

```text
include members.h
type Group struct batch
type Row struct sample
type Detail struct payload
borrow Group active
Group.rows active.data count active.size
Row.label name array
Row.detail values address
Row.visits hits
Detail.amount amount
Detail.ready ready
```

`include` makes the C types visible in the worker and its header. A host translation unit can also supply the definitions before the generated code. `type` gives the C type for a logical record. A field maps to a member path relative to that object. `self` selects the object itself, useful when the element type is a scalar typedef. An integer member converts to a word or boolean by C conversion to `uint64_t` or `bool`. A nested record is read through its pointer, or by `address` for an embedded member. `count PATH` takes the element count from another member. `array` derives the count from a fixed C array. Text lengths count bytes and include embedded zeros. A `slice.str` contains `vv_bytes` descriptors. Generated C checks the member and element types at compilation. The C compiler determines offsets and strides from the application's declarations. [Binding](../tests/integration/checked_optimizer/members.c-host) · [C types](../tests/integration/checked_optimizer/members.h)

`borrow Group active` limits the borrowed part of a direct `Group` argument to its `active` subobject. The default is the whole object. A `borrow` line can name several addressable subobjects. They must cover each mapped member path and its count. The wrapper checks the root pointer, the ranges of those subobjects and the storage of immediate counted members against writable views and outputs. This permits a writable output in a disjoint sibling field. A negative count, an overflowing byte extent or a null pointer for a nonempty immediate counted member refuses before entry. These checks stop at immediate descriptors. The caller supplies live, initialized, correctly typed pointees with valid extents and disjoint writable storage throughout the borrow. [C caller](../tests/integration/checked_optimizer/host_driver.c)

The root arguments stay valid for the synchronous call. A record, text or slice obtained by `field` or `get` is a derived borrow. An external provider, assembly leaf or opaque linked worker may invalidate it. Before optimization, Core checks each use through copies, control-flow joins and helper calls, distinguishing success and refusal. When a use may follow invalidation, export fails at that use. Project again from the root after the call, including a fresh index check when selecting an element. Previously read scalars remain usable. A provider that updates a descriptor must restore valid backing and extents before either return. A `preserves C_SYMBOL` line promises that the named external provider preserves the lifetimes and contents of mapped storage on both exits. The provider may edit disjoint storage. Its declaring module still needs the ordinary foreign grant. [Callback examples](../tests/integration/checked_optimizer/host_callbacks.vive) · [Host integration](../tests/integration/host_views.py)

#### Borrowing application records from Rust

A Rust binding selects a public monomorphic entry through `nativeC bind-rust FILE OUT_DIR PROCEDURE SYMBOL`. The exporter writes the native C worker and a thin Rust interface. Words and booleans cross the ABI as scalars. Byte and word slices borrow the original allocation. Mutable bytes take an exclusive borrow. Retained word owners can be lent as shared slices when their reachable uses preserve the owner and only read its words. A Rust host can bind arbitrary record types through lifetime-bound accessors. C receives opaque references, element strides and accessors for the duration of the call. Nested strings and slices remain borrowed.

The checked exit selects the payload. A success-only result becomes `Option<T>`, equal nonempty result lists become a tuple beginning with the status, and different result lists become `Result<T, E>`. The binding reads the fields of the selected exit, including a nonzero error or a partially computed position. Native slot writebacks and checked byte windows follow the same rules at internal calls. Internal checked helpers may recurse. An explicit machine fault, scheduler bank or ungranted foreign provider has no safe binding in this profile.

The C compiler and generated FFI are part of the native trust boundary. Compile and link the worker for the Rust caller's target. The Rust borrow checker enforces the public lifetimes.

A concrete Rust binding may add `--members FILE` after `--host TYPE`. A line
`Record.field rust.member` declares a direct projection. A Boolean projection may
use `Record.field rust.member is u8 Type::Variant` with an unsigned tag width of
8, 16, 32 or 64 bits. Rust type-checks the member, its address and the fieldless
variant's representation. Host methods implement the other fields and execute at
their original checked reads. Direct projections cover words, booleans, inline
records, strings and borrowed views of vectors. Reading a direct member preserves
the original object and its call-scoped borrow.

The target Rust compiler supplies the concrete field offsets and array strides.
The native worker may specialize a record layout after Rust establishes its stride
and every selected member offset. A target-library probe may lower a standard
string or vector-of-strings projection to byte-offset loads when that target's
public methods implement those loads. A Rust type witness ties the native archive
to the caller's standard library. These choices concern physical transport inside
the host binding. The checked operations and exit payloads retain their meanings.

Generated Rust bindings reserve the associated name `INLINE_TEXT`. A canonical host record with that name therefore uses `ViveEsc_73_78_76_73_78_69_95_84_69_88_84` as its associated type, including exports without string comparisons. Its Core name and ordinary lowercase field-accessor names remain unchanged. Regenerate and update a Rust host implementation that used the former associated-type spelling. [Independent policy and naming checks](../tests/integration/host_text/README.md) Both Rust text settings use the same native comparison, selected by the observed byte length.

Host types are `word`, `bool`, `str`, a declared record name, `slice.Record` or `slice.str`. The latter renders a borrowed slice of Rust `String`; it is not an assumed layout-compatible slice of arbitrary foreign strings. Supported operations are `field dst src Record.member`, `len`, checked `get`, `str-eq`, `bool-eq`, `bool-xor`, `bool-word`, `bool-set`, admitted scalar operations and local control flow.

```vive
host Point value:word
proc read_point in val point:Point result?:word ok result:word err result:word
  field result point Point.value
  return ok
end
```

The Rust binding returns `Option<Success>` when refusal carries no fresh result, a status followed by the values when both exits carry the same nonempty result list, and `Result<Success, Refusal>` when the nonempty result lists differ. Each list follows formal declaration order. Call-scoped references cannot escape in a fresh result.

A reachable host record produces a `Host` trait with lifetime-bound accessors. A provider supplies the declared projections and Rust checks the borrow lifetimes. The independent scheduler theorem applies to its represented operations. Native layout, host accessors and native compilers have separate trust assumptions.

#### Native C wrapper

`nativeC export FILE PROCEDURE C_SYMBOL` lowers the same checked graph and chooses a wrapper for the entry’s declared arguments and results. The copied-buffer ABI accepts an owner and a word result. The borrowed ABI accepts words, booleans, immutable records, counted slices, strings, word spans and byte views. It publishes fresh scalar outputs in formal order after success. A span uses a word pointer and an element count. Byte and text views use a byte pointer and a byte count. Host record fields follow declaration order, with C names derived from their source names. The generated header describes nested descriptors and record types. The caller supplies live, correctly typed nested storage for the call. Direct input ranges and writable results undergo the wrapper’s range and overlap checks. [Mixed host, storage and scalar calls](../tests/integration/checked_optimizer/hosts.vive)

The wrapper symbol MUST be an ASCII C identifier starting with `vive_`.
Banked and copied-owner wrappers MUST also avoid the native runtime's reserved
symbols, including `vive_allocation_policy`. A wrapper formerly using that name
must choose another `vive_` symbol; this does not rename the Core procedure or
authorize a foreign provider. A copied-owner worker that needs no bank frame
still applies the initial bank0/epoch0 allocation policy before copying input.
Omitting an unused frame does not weaken allocation refusal or output publication.

In the default pointer form, an entry with no vacant results returns only C `bool`, and an empty parameter list is emitted as `(void)`. Ordinary refusal or fault still returns false; earlier admitted writes to mutable views remain visible. The reference host report can return success with an empty `outputs` list. The word-only CLI and `runWords` still require one result.

A copied word input can select `--workspace-root SYMBOL`. Its first C argument is an exclusive `vv_word_workspace *` from `vive_frame.h`. Zero-initialize it, or supply disjoint caller-owned word storage with a capacity and a null release callback. Growth uses the export’s allocator. Call `vv_word_workspace_dispose` when the caller is finished. Every invocation copies the input into private storage. A warmed workspace can satisfy the copy without a fresh heap allocation. A denied admission or failed growth preserves the workspace and result. The compiler admits this ABI when the checked procedure preserves the input owner header and has ordinary exits. The input, result and workspace storage must be disjoint.

A public procedure whose first formal is a live `slots<T>` store can carry that store across C calls. Both ordinary exits must return it. Its elements must support disposal and contain no call-scoped loans, including inside records and nested stores. The remaining inputs and results use the scalar and borrowed status ABI. Zero-initialize an exclusive `vv_slot_state`, pass its address to one exported operation and call `vv_slot_state_dispose` to release its residents. A fault releases live state and disables further calls on that handle until disposal. Keep the handle and its owned storage disjoint from the input and result buffers and dispose it before unloading the generated module. This boundary admits unbanked procedures.

Surface S-BUILD-004 groups one to eight existing Source-only roots into a single
Linux library using the existing named importing module and `export-many` path.
Each selected root retains its own generated value-root header and Source API;
an include-only convenience header declares no alternate transport. Source
whole-graph admission, per-entry guards and no-replace/fresh publication remain
Surface obligations. This adds no Core source operation, visibility grant, ABI,
foreign trust or default calling-convention change. The Source-only group profile excludes explicit
providers; S-BUILD-005 separately composes groups with S-BUILD-003 snapshots.
Cross-root sharing, native refinement and deployment/cost improvements require
separate evidence.

Surface S-BUILD-005 applies the same authoritative captured-provider boundary to
an ordered group of selected roots. All Source APIs and ordinary binding plans
must agree after relocation; separate Core files retain their private grants.
Native generation reads only staged closures, and Surface checks original plus
staged freshness before completion. This combination changes no Core schema,
import syntax, private visibility, operations, value-root ABI or trust grant.
Provider group admission remains bounded to the S-BUILD-003 ordinary word and
retained readonly view plans; it does not imply native refinement or sharing.

Surface S-BUILD-002 packages this existing value-root/header interface as an
explicit Linux `build-lib` artifact. It retains normal closed Source export
admission, runtime input guards and readonly views; Source Err is a normal
returned tag, distinct from the Core result's false status. C compilation checks
the generated header and bundle publication uses a final manifest marker. This
adds no Core source operation, ABI default or native-correctness theorem. The
Source-only profile still excludes providers; S-BUILD-003 separately admits a
bounded explicit provider via frozen Source/Core trees, authoritative staged
closure checks and equal raw-word/readonly call plans. Private files remain
separate; a path relocation is not assumed to preserve all private-origin
metadata. Owning/host/mutable entries stay excluded; record capabilities require the
separate Surface S-RECORD-006/007 profiles. Existing
pointer-result exports and Core value-root semantics remain unchanged.

Surface S-BUILD-008 optionally packages these same checked exports with an
explicit compact Linux ELF linker recipe. It changes neither Core source nor
generated C/header/value transport, admission, provider grants or the reviewed
interface lock. The omitted-option recipe is unchanged. Compact manifests record
strip-all/noseparate-code and fatal-warning diagnostics; unsupported linking
fails without fallback. Readonly data can share executable pages, while writable-
executable loads and stack/RELRO weakening remain excluded. This packaging policy
has its own paired behavior/dynamic-interface and complete-cost qualification;
its finite 16-bundle/28-call [layout gate](../../surface/tests/build/compact-layout/QUALIFIED.json)
passes with platform license text incomplete. It supplies no Core/native theorem,
universal size, complete deployment or runtime-memory claim.

A typed export may select `--value-root SYMBOL` in its current source group. Its C11 return type is `struct SYMBOL_result`: `bool ok` followed by one `uint64_t` for each vacant word formal in declaration order. A member is `out_NAME` when the source name starts with an ASCII letter or underscore and continues with letters, digits or underscores; otherwise it is `outN`, using its zero-based result index. C keywords are safe after the `out_` prefix. An outputless entry has the status field alone.

Success sets `ok` and returns the checked word values. Refusal or fault sets `ok` false and returns zero result words; earlier admitted writes through mutable views remain visible. The existing word/view admission and input range rules apply. `export-many` emits the matching header and removes its generated value header when the symbol returns to pointer mode. `export-local` includes the type in its generated unit. This carrier returns no typed reference, borrowed view or owning Core value. The [host result fixture](../bench/host-results/README.md) exercises both forms and regeneration.

With `nativeC export-many --rust-bindings`, each selected `--value-root SYMBOL` also emits `SYMBOL.rs`. Its `call` takes words by value, read-only byte and word spans as `&[u8]` and `&[u64]`, and writable bytes as `&mut [u8]`. It returns a `#[repr(C)] Output` with the same status and named word fields as the C result. For an export with a reachable foreign provider, the Rust call is `unsafe` because the caller must uphold that provider’s preconditions, and the compiler still requires the declaring-module grant. Exports with no reachable provider expose a safe call. In mixed batches, only value roots emit this companion. Regenerating a symbol without a Rust binding removes its recognized generated companion.

Certified Vive scalar forwarding and direct foreign retained-word admission preserve exported formal order, word/view transport, result publication and physical alias rules. A direct trusted C leaf accepts word literals or repeated live words only under the both-exit retention rule in VC-007. Neither admission establishes foreign purity or grants provider authority. The separate host value profiles retain their own requirements.

An export whose reachable graph performs Core floating arithmetic or numeric conversion checks the thread's floating controls before any body effect. On supported x86-64/AArch64 targets it requires nearest-even rounding, gradual subnormals and masked exceptions; an unsupported target or incompatible controls refuse before writes. The generated code rejects fast-math compilation and disables implicit contraction; `fp.fma` remains explicitly fused. The admitted synchronous call owns those controls. Around a trusted foreign callback it saves and restores controls on both normal returns before continuing. On x86-64, admission must refuse incompatible controls even with a pending unmasked exception, without executing a waiting instruction first. Foreign-return restoration masks a pending x87 exception before restoring the saved control word; it does not clear the sticky exception flag. Bit-only graphs need no floating-environment admission. Floating status flags and exact arithmetic NaN payloads have no cross-backend equality guarantee. C rendering, compiler flags, platform control access and the foreign provider remain trusted boundaries. See the [ordinary numeric boundary fixture](../bench/ieee/boundary.vive).

A private ambient instruction observes the native calling thread’s floating-point environment. Declare it with `private ambient NAME OP`, using an `f32.` or `f64.` prefix for the precision. The operations `add`, `sub`, `mul`, `div`, `sqrt` and `rint` produce results in the active rounding mode. `fma` rounds the exact product and sum once. The comparisons `eq`, `ne`, `lt`, `le`, `gt` and `ge` apply the corresponding native comparison and return a word, zero or one. Successful arithmetic may set sticky flags. Enabled native exceptions may trap.

The ambient operations `f32.from_f16_bits` and `f32.to_f16_bits` convert between a word holding an IEEE binary16 encoding and a binary32 value. Widening accepts encodings from 0 through 65535. The strict forms follow the calling thread’s floating environment. `f32.native_from_f16_bits` and `f32.native_to_f16_bits` let the C compiler inline the cast under its ordinary floating policy. If the driver lacks binary16 support, the call fails and preserves the output slot.

`from_u32`, `from_i32`, `from_u64` and `from_i64` convert words. A signed input uses its sign-extended representation. A 32-bit conversion refuses an input outside its integer domain. `f32.from_f64` and `f64.from_f32` cast between floating precisions. `trunc_i32`, `trunc_i64`, `trunc_u32` and `trunc_u64` round toward zero and return a word. Signed results use sign extension. Each unsigned operation accepts every finite operand strictly between −1 and 2^32 or 2^64 for its selected width, including a negative fraction that truncates to zero. A nonfinite operand or an integer part outside the selected range refuses before native conversion, preserving the vacant result and floating exception flags. On success the target native cast determines any accrued flags. [Conversion differential](../tests/integration/ambient_f32/wide.c)

`private ambient mix f64.expr x0*x1 + x2*x3` declares a private operation with four binary64 inputs and a fresh binary64 result. The operands `x0`, `x1`, … form a consecutive sequence and may repeat. Expressions support parentheses, unary minus and the four arithmetic operators with ordinary precedence and left associativity. `bits(N)` embeds the exact binary32/64 representation, with `0 <= N < 2^32` or `2^64` respectively; arithmetic retains the existing NaN-payload limitations. `select(left CMP right, yes, no)` accepts the six floating comparisons and evaluates only the selected result arm after the comparison. Positional inputs across the complete expression remain consecutive. The native compiler emits one expression and uses the target compiler’s contraction setting for that expression. `mul_add` names the expression `x0*x1+x2`. Separate arithmetic instructions round separately.

The formula functions `ldexp` and `scalbn` take a floating first operand and a
canonical sign-extended signed 32-bit exponent word. The exponent does not pass
through floating conversion. Positional-kind conflicts and noncanonical exponent
words refuse before native math. Target math-library range, flags and errno
behavior remains trusted.

A formula may declare the source kind of one positional input with
`from_i32(xN)`, `from_u32(xN)`, `from_i64(xN)`, `from_u64(xN)`,
`from_f32(xN)` or `from_f64(xN)`. The conversion result has the formula's
precision; its operand must be a positional input, not an arbitrary expression.
A bare `xN` has the formula's floating precision. Every occurrence of an index,
including uses in different selected arms, MUST have the same source kind, and
the used indices MUST remain consecutive from `x0`. Integer kinds use Core
words. Signed 32-bit inputs use canonical 64-bit sign extension of a value in
`-2^31..2^31-1`; unsigned 32-bit inputs lie in `0..2^32-1`. The generated worker
refuses a noncanonical or out-of-range 32-bit input before evaluating the formula
or performing its native conversion, leaving the result vacant. Private scalar
call helpers use the corresponding mixed `int32_t`, `uint32_t`, `int64_t`,
`uint64_t`, `float` or `double` parameters; public word-bit transport is unchanged.

A `native_expr` may group several typed results. For example,
`private ambient phase f32.native_expr [cos(x0), sin(x0)]` accepts one
binary32 angle. `invoke phase angle cosine sine ?` fills the two fresh results
in that order. Formulas share one signature. An input can occur in only one
formula as long as the complete group uses consecutive input indices and every
use of an index agrees on its type. The compiler evaluates the formulas in
declaration order inside one native call. For two or more results it returns
a private aggregate, allowing the C driver to select a paired math routine
when available. Input validation precedes evaluation and publication. An
ordinary refusal leaves all outgoing places vacant. A scalar expression keeps
its existing private ABI. Floating comparisons produce predicates. At the
checked boundary a predicate becomes a word, zero or one. Arithmetic operands
are floating values. `!`, `&&` and `||` operate on predicates. `select` takes
a predicate and two alternatives of the same result kind. Logical and
conditional operators retain C's short-circuit and selected-arm evaluation
under the chosen policy. For example, `f64.native_expr [x0 < x1, x0*x1]`
returns a word and a binary64 value. Strict and native-driver evaluation can
raise different exception flags on a quiet NaN.
[Grouped expressions and predicates](../tests/integration/ambient_groups/groups.vive)

Integer-valued native expressions use `lrint(x)` or `llrint(x)` with a
floating operand. Direct `f32.lrint`, `f64.lrint`, `f32.llrint` and `f64.llrint`
operations use the native-call policy. `lrint` selects C `long`; `llrint` selects
C `long long`. Both return the signed native result encoded in a Core word,
sign-extended where necessary. Their ranges therefore depend on the target C
integer widths. They observe the active rounding mode. Out-of-range results,
exceptions and errno follow the native driver and math library; these calls do
not inherit the checked truncation refusal contract. Formula result typing keeps
integer results distinct from floating values and normalized predicates; a
floating arithmetic operand cannot silently accept an integer-valued result.
The private expression carrier transports integer results as `uint64_t`; the
public word/status ABI and declaring-module grants are unchanged.
[Native integer rounding](../tests/integration/ambient_f32/wide.vive)

Core raw declarations and logical-frame headers share the checked
`Vive.Source.Ambient` operation parser and typed signature. After
`private ambient add f64.add`, a logical frame may write `x = add(x,y)?`
using the ordinary checked assignment/call and refusal-propagation path instead
of an explicit `invoke`. This header convenience retains input occupancy,
module-origin grants and existing floating-policy limits. It grants no new
Surface scalar-0 floating family or resource authority.

The homogeneous unary math names are `acos`, `acosh`, `asin`, `asinh`, `atan`,
`atanh`, `cbrt`, `ceil`, `cos`, `cosh`, `erf`, `erfc`, `exp`, `exp2`, `expm1`,
`fabs`, `floor`, `lgamma`, `log`, `log10`, `log1p`, `log2`, `logb`, `nearbyint`,
`rint`, `round`, `sin`, `sinh`, `sqrt`, `tan`, `tanh`, `tgamma` and `trunc`.
Binary names are `atan2`, `copysign`, `fdim`, `fmax`, `fmin`, `fmod`, `hypot`,
`nextafter`, `pow` and `remainder`. They may appear inside expressions or as
`f32.NAME`/`f64.NAME` operations with their checked arity. Binary32 selects the
corresponding suffixed C library symbol. These are trusted native library calls;
no cross-library bit/exception equivalence is implied.

`f32.call_expr` and `f64.call_expr` preserve an internal noninlined scalar
floating argument/return ABI under the strict expression policy. `native_expr`
uses the same private scalar ABI with the accepted driver policy, independently
of the enclosing checked worker. Ambient floating inputs stay live on both
ordinary exits. A local include restores the enclosing compiler's settings.

<a id="native-loop-arithmetic"></a>
**Native arithmetic in checked loops.**

`f32.region_expr` and `f64.region_expr` permit the target C compiler to
optimize a floating expression in the surrounding loop, including contraction
under the selected compiler settings. The formula may combine inputs of
different types through explicit conversions. In
`private ambient scale f32.region_expr x0 * from_i32(x1)`, the first input
is binary32 and the second is a Core word carrying a sign-extended 32-bit
integer. The conversion uses the formula's precision. The other conversions
are `from_u32`, `from_i64`, `from_u64`, `from_f32` and `from_f64`.
[Mixed inputs and checked widths](../tests/integration/ambient_region/integers.vive)

`private ambient energy f64.region_expr ordered x0 + x1*x1` requests
iteration order for a recurrence through the expression. For example, each
iteration can add the square of a sample to the running sum. The planner
tracks dependencies through loop parameters and through stores that can
feed later loads. On Clang and GCC 14 or newer, the emitter asks the
compiler to disable vectorization of each loop that carries such a
recurrence. For earlier GCC versions, it requests this for the function
that evaluates the region. Contraction within the expression still
follows the target settings. The binary32 form uses the same policy.
[Scalar and memory accumulators](../tests/integration/ambient_region/energy.vive)

The planner considers structured loops whose branch decisions, access
positions and iteration counts depend only on geometry available before
reading sample data. It requires a supported scalar and byte-view frame and
operations that preserve the rounding boundaries of the chosen policy. A
callback or an unproved width for a sample can prevent selection. The
generated C selects the native region on Clang and GCC configurations
that provide the required byte-order helpers.

The generated worker first checks the complete access sequence, index
scaling, narrow inputs and progress of each loop. This pass uses only
geometry and leaves stores and floating evaluation to the subsequent pass.
If preflight declines, the ordinary checked worker runs from entry, so a
later refusal still exposes the writes that precede it. On success the data
pass evaluates the region and publishes the scalar outputs. The caller grants
the declaring module authority to use native arithmetic. The native compiler,
floating environment and library determine the target behavior.
[Region planner](../Vive/Core/Optimize/ArithmeticRegion/Plan.lean)

The finite integration uses rebuilt tools from `6bcb48a289` (all five tools
exit 0 in 52.157192 seconds) and the fixture frozen at `5aea28fa3`. The
[native-region fixture](../tests/integration/ambient_region/check.py) passes
with system GCC at O3 under default contraction and `-ffp-contract=off`, covering
nested energy loops, four rounding modes, exact success flags, partial writes
and overlap refusal. The separate GCC ambient fixture passes, as do 20 affected
Surface methods in 1.310 seconds. These are GCC observations, not Clang-region,
RISC-V/other-target, performance or general native-proof qualification. D266's
S-OWNER-014 lifecycle and full-suite receipts remain separate.

A foreign C symbol that collides with a reserved math runtime name, including
precision-suffixed names such as `hypotf`, refuses native export in a floating
graph. Choose a nonconflicting provider C symbol; this does not grant or remove
its lexical provider authority. At `4a131e840` there was no additional RISC-V control path. The later
`0431a0fa1` runtime conditionally admits RISC-V builds with `__riscv_flen >= 64`:
`frrm` reads the rounding mode, which must equal zero; `fsrm` restores it, while
`frflags`/`fsflags` separately save/restore accrued flags. The RV64D boundary fixture has also run with GCC 13 and Clang 18 under
QEMU 8.2.2. It exercised all eight rounding-mode encodings, both foreign
returns and accrued flags. The earlier local x86 run remains a separate result.
[Source of the floating-environment check](../bench/ieee/environment.c)

The [local integration supplement](../../docs/research/results/native-expression-integration-linux-20261117.json)
records a fresh five-tool build, separate GCC/Clang ambient fixtures, 44 affected
Surface methods and the reserved-symbol admission comparison at `048d9780d`.
Policy-specific fixture cases are binary64 and do not compare every driver-policy
exception flag. These finite checks establish no general native theorem, FMA-
independent embedding proof, full SDK, performance or new Surface floating family.

The additive checked-conversion and signed-exponent Linux checks at
`2512ebb27234f0275d9a13f6ee4121093a6e0f4b` both exit 0 with system CC.
These are finite local checks, separate from the retained stdlib integrations and
RV64D boundary receipt above. They establish no new RV32/RV64 execution, ILP32
coverage, native theorem or Surface floating-domain admission.

Export requires `--trust-foreign-module` for each declaring module. The reference executor and borrowed native binding reject reachable ambient instructions. [Binary32 library](../std/ambient_f32.vive) · [Binary64 library](../std/ambient_f64.vive) · [Native environment tests](../tests/integration/ambient_f32/check.py)

The caller keeps each word span initialized, readable and alive for the synchronous call. Its descriptor borrows the supplied storage without allocation or copying. Multiple read-only views may overlap. Writable byte views, and result storage in the pointer form, must be disjoint from every nonempty span. The wrapper checks representable word-to-byte extents, nonempty word alignment, address ranges and conflicting overlaps before executing the body. An empty span may use a null pointer; the procedure's ordinary bounds/refusal behavior still determines its outcome. Scalar results publish only on success. The [word-span host fixture](../bench/read-span/README.md#public-word-span-entries) covers accepted entries, rejected mutation/escaping views and physical boundary checks. The raw C entry validates caller-supplied descriptors. A safe Rust binding obtains its descriptors from call-scoped borrows.

Surface scalar-0's `emit-core-export` uses this existing typed entry with runtime word formals and one vacant result. Its generated `surface_export` retains the input words on both exits, checks the Surface domains and clears scalar scratch before returning. Success publishes the value; a Surface scalar trap follows `return err`, so the C call returns false and leaves its result pointer unchanged. Bool false remains successful with result zero. The caller supplies valid aligned writable result storage. This pure-word connector requires the runtime headers but no `runtime.c` linkage; it adds no Core operation or ABI and admits no Surface resources or borrowed host views.

Surface's opt-in `emit-core-export --export-name NAME` chooses that generated
public procedure name. Named shared emission makes its generated helpers private
to their source module and avoids collisions with the chosen entry and public
names of providers imported into that emitted unit. The chosen entry is checked
against all supplied provider exports, including unused providers. Existing Core per-module lookup permits equal private helper
spellings in separate files; public duplicate names and outside private access
still reject. The unnamed `surface_export` output, source API and callable word
transport remain unchanged. This uses existing Core visibility and admission,
with no Core implementation change or extra foreign authority. See
[Surface S-EXPORT-001](../../surface/spec/SPEC.md#s-export-001).
Surface S-EXPORT-002 also batches provider-free normal readonly Bytes/Words
entries under the existing named-root and per-entry ABI rules. The importing
module remains ordinary source requiring Core admission. Existing export-local
consumers can package it in one C translation unit; no Core source/ABI change,
constant-sharing guarantee or native proof follows from Surface group emission.
Mutable/host/provider/resource group admission remains excluded at Surface.

Reachable `fp.sqrt` uses this floating-control admission. The native C emitter selects `sqrtf` for binary32 and `sqrt` for binary64. It reserves both names against trusted foreign providers when a standalone or grouped translation unit includes the floating runtime. The owning Rust-host profile refuses reachable square-root arithmetic. The borrowed Rust-values profile rejects these floating locals under its current admission rules. [Owning export control](examples/sqrt-owning.vive)

Each byte view crosses as a pointer and byte length. Read-only views may overlap each other; a nonempty writable view must be disjoint from every other active view. Every result word must be disjoint from the other result words and all nonempty views. Signatures containing byte views or multiple results reject null nonempty ranges, address wrap, invalid result ranges and forbidden overlap before executing the body. Empty views need no backing storage and may share a result address. `ByteRanges.export_results_iff` relates these guards to compatible loans in the interval model. The host still supplies live allocations of the stated extent and aligned writable result storage: interval arithmetic does not establish provenance, lifetime or alignment.

Call-scoped byte windows keep this public signature and its full-parent entry checks. Narrowing inside the body does not permit otherwise forbidden overlap at the host boundary. A failed window preflight has no callee effects; it is distinct from a later refusal after admitted writes.

Entry refusal leaves supplied buffers and results unchanged. Admitted stores take effect in program order; a later refusal or explicit fault may leave earlier writes visible. `bytes.store` refuses an out-of-range index or a value above 255. All scalar results are published only after a successful return. Refusal or fault leaves every result pointer unchanged, including a result declared live on the error exit. The reference API exposes successful named results in `RunReport.outputs`; refusal and fault produce an empty list. The word-only CLI and `RunReport.word` retain their single-result interface. A single-result export without byte views retains its existing host obligations and does not acquire range checks by analogy. These views remain synchronous and never escape to asynchronous work.

A typed native export can call a bodyless leaf declared as `foreign trusted nounwind proc name c symbol in ... ok ... err ...`. Prefix the declaration with `private` to restrict its callers to the declaring module. A public leaf is callable from an importing module. Each reachable leaf requires authorization for the module that declares it. The ordinary leaf must be nongeneric, with no body, locals, labels, tabulation or byte-map declaration. Its formals may be words or whole owned `buffer<word>` values. The C function returns a `bool` selecting the declared exit and receives arguments in declaration order. A live word is passed by value. A vacant word uses a call-local `uint64_t *` output. The provider initializes every output made live on its selected exit and must not retain the address of a staged output. In pointer mode, the public C export continues to publish its own result pointers only on success.

<a id="foreign-word-record-results"></a>
An ordinary trusted provider may also construct a fresh output whose nominal
type is a nonempty, monomorphic record of words. The provider's declaring
module must be allowed to construct the record. The result is live only on
success. Core passes a separate C struct to the provider and copies its fields
into the checked result after success. A provider may write some fields before
refusing. The caller receives none of those writes.
[Checked example](examples/foreign-record-result.vive)

For a record-bearing external export, `nativeC export-many` emits the provider
declaration in a `.providers.h` companion. All reachable declarations of one
provider must agree on their C parameter shapes across the batch. A provider
cannot use any public export name in that batch. Core checks these conditions
before writing the units. The normal declaring-module grant still authorizes
each foreign call. [Provider and batch examples](../bench/foreign)

<a id="foreign-byte-inputs"></a>
A nongeneric declaration can borrow bytes for one synchronous provider call.

```text
private foreign trusted nounwind noescape proc read c foreign_read in data:bytes mode:word out?:word ok = out err =
private foreign trusted nounwind noescape proc fill c foreign_fill in dst:mutbytes mode:word count?:word ok = count err =
```

The declaration has no body. Each `bytes` or `mutbytes` formal must be live on entry, success and refusal. Its other formals must be words. Native C passes the selected address in the original storage and its byte length, in declaration order. A reader receives `const uint8_t *`. A writer receives `uint8_t *`. Read-only ranges may overlap. A writable range must be disjoint from every other active range. An empty range may have a null data pointer. Word outputs use the existing exit-specific staging rules. Native emission requires the host's grant for the declaring module.

The trusted provider must stay within each extent, preserve read-only bytes, return without unwinding and release its access without retaining or publishing a pointer. A provider that needs a terminating byte must receive a range containing that byte. Writes through a mutable view remain visible on either return. For example, a provider may fill a prefix before refusing. A count declared only on success will still be unpublished on that exit. The Reference evaluator requires a model to execute foreign code. The [reader fixture](../bench/foreign/readonly-view/README.md) observes an address retained by a nonconforming C provider. The [writer fixture](../bench/foreign/writable-view/README.md) observes partial writes, scalar publication and disjoint subranges.

A live word-buffer input must be absent on success and live on refusal. Native C passes its `vv_buffer` descriptor by value. Its initialized words occupy `[0, len)`. Reserved capacity beyond `len` is uninitialized. On success the provider owns the allocation and the source loses access. On refusal the original descriptor remains with the caller. A vacant buffer must be live only on success. Native C passes `vv_buffer *` to a call-local output and publishes the descriptor only on that exit. A returned buffer must be a valid unique owner compatible with the caller's allocator. Borrowed views, buffers of other element types and arbitrary resources are outside this foreign profile. The provider must preserve a valid extent, initialize every word it includes in the returned length, respect the operation’s identity and end conflicting access before returning ownership. Content changes on a retained input follow the operation's agreement with the provider. [Checked read](../bench/foreign/owned-buffer/read.vive) · [Rejected retained buffer](examples/foreign-buffer-retained.vive)

`Foreign.word_buffer_exits` connects admission to the two exit occupancies. `Foreign.buffer_output_publication` establishes that the wrapper's staging selector includes an initially vacant word buffer exactly on success. These results constrain the checked call. The real pipe fixture separately observes the worker's read address, successful join and returned backing. [Provider and physical controls](../bench/foreign/owned-buffer/README.md)

The checker and native wrapper share the declared-exit occupancy predicate. `Foreign.mem_exitWrites` proves that each selected write names an originally vacant formal made live on that exit; `writeIndices_sublist` and `writeIndices_nodup` establish declaration order and at most one occurrence per formal index. The emitter uses that selected list. These facts do not prove provider initialization, foreign behavior or the absence of physical pointer aliasing. The [mixed-output fixture](../bench/foreign/writebacks.vive) exercises both provider outcomes while retaining their different outputs.

The signature and C identifier are checked; the provider's ABI, exit occupancy and absence of unwinding are trusted. A module can wrap raw handle words in an ordinary private resource representation, including an ordinary error outcome that either consumes or retains the resource, but the foreign declaration does not prove the provider obeys that policy. Reference execution and eager table evaluation reject reachable foreign leaves instead of executing them.

Foreign C symbols and granted host destructor symbols MUST be ASCII C identifiers and MUST NOT be C11 keywords. Native emission additionally reserves the exact foreign provider names `vv_slots_find` and `vv_slots_mask` for its sparse-search and occupancy-mask helpers and rejects a collision before emitting C. This does not reserve every `vv_` name or authorize a neighboring provider spelling; the normal declaration, module-grant and ABI checks still apply.

A `foreign trusted threadsafe nounwind` declaration promises that concurrent calls are valid and preserve the calling worker’s cancellation state. A `transfer nounwind` declaration makes the same promises and can transport arbitrary mobile elements as whole buffer descriptors. It may declare one element parameter or use a concrete common element type. At least one parameter must be a buffer. All buffer slots must have the same element type, and all remaining slots must be words. Each buffer changes occupancy on success and retains its incoming occupancy on refusal. The provider must move the descriptor as declared without inspecting, mutating or destroying its elements. Live descriptors pass by value. Vacant output descriptors are staged and published only on success. Two specializations can share one C symbol when their ordered ABI shapes agree. [Declaration and staging rules](../Vive/Core/Foreign.lean) · [Two specializations in one export](../bench/concurrency/mobile-buffer/mixed.vive)

A reachable joined procedure currently requires the scalar or borrowed native entry with its protected join. An owning-host export that reaches a join is refused pending an owning-host cancellation-custody contract. Lowering an immutable word to a private by-value parameter does not change either source exit. [Native boundary checks](../bench/concurrency/owned-channel/boundaries.py)

Native emission requires a host grant for each reachable foreign leaf's own declaring module after specialization. `nativeC export FILE PROCEDURE C_SYMBOL --trust-foreign-module MODULE` accepts repeated module options and resolves their canonical paths; no modules are granted by default. Trust in an importing entry, intermediary module or C symbol does not authorize another declaring module. The pure emission API accepts host-authenticated origin identities and does not authenticate caller-supplied source-path strings. The host controls the selected files and their provenance. Shape-check acceptance alone grants no foreign execution authority.

For native C executables and exports, `--use-module FROM TO` selects the implementation of the entry file or any imported file with the canonical path FROM. The loader applies one substitution per resolved file reference. It resolves the selected file's imports relative to TO and attributes its declarations to their actual source files. The ordinary checker admits the resulting graph. Each `export-local --from` group supplies its own choices and foreign grants. A grant for FROM does not authorize a foreign leaf declared in TO or in its imports. Surface's existing portable Core interface uses the default source graph.

#### Native assembly

A Core source module may declare a private instruction leaf with `private asm proc`, the ordinary `in ... ok ... err ...` frame, and an `end`. The frame accepts live words, call-scoped `bytes` and `mutbytes`, and fresh word results. Both exits retain the byte loans. Success publishes each fresh result. Refusal preserves every input and publishes nothing. A caller can supply a fitted window and route refusal to its checked implementation.

```text
private asm proc swap_word in x:word y?:word ok = y err =
  target x86_64
  | movq %[x], %[y]
  | bswapq %[y]
  target aarch64
  | rev %[y], %[x]
end
```

Each `target ARCH FEATURE...` starts an alternative in source order. ARCH can be `x86_64`, `aarch64`, or a toolchain-defined architecture macro beginning with `__`. A feature names a required compiler macro. On x86-64, `MACRO.LEAF.REGISTER.BIT` also permits selection at runtime when the specified CPUID bit is set. The leaf and bit are decimal. The compiler caches each runtime check. The first available alternative executes. Reference execution and native builds with `VIVE_DISABLE_ASM` take the refusal exit. A Rust binding follows its native worker’s target selection.

A line beginning with `|` contains a GNU assembler template line. Named operands bind a word or view pointer as `%[name]` and a view's byte count as `%[name_len]`. The target may qualify the register, as in `%w[name]` on Arm. Inputs are read-only register operands. Fresh words occupy distinct early-clobber output registers. A `clobber REGISTER...` line declares additional modified registers. The emitter models condition-code effects and declares memory effects for borrowed views. The author must initialize outputs, respect the borrowed bounds and mutability, preserve the stack and other undeclared state, and fall through without unwinding. These are trusted machine-level obligations.

Native emission requires `--trust-asm-module FILE` for each reachable assembly declaration, independently of module selection and C foreign-symbol grants. The integrated assembler checks opcode and register spelling for the selected target. Assembly stays inside its declaring Vive worker. Surface continues to lower its existing portable source and supplies no machine instructions or trust grants.


`checkForeignOrigins_iff` characterizes the actual grant selector over a checked program. `emitExport_foreign_origin` connects that selector to native export: given the successful `lowerKeys` result and successful export, every foreign leaf in that specialization has its declared origin in the supplied host list. This theorem neither authenticates those origin labels nor proves the generated C or provider behavior.

#### Native export metadata

Use `./vive package build PACKAGE --kind static -o LIBRARY --header FILE`
to write a C header for the package's `[exports]` entries. Its declarations
come from the checked wrappers selected for the library. Shared library
builds accept the same option. [Building the package and its caller](../design/packages.md)

`nativeC export-many --interface FILE SOURCE OUT_DIR (PROCEDURE C_SYMBOL)... [flags]` writes a JSON report and a `C_SYMBOL.abi.h` header for each root alongside its C unit. The header contains the public wrapper and reachable provider declarations. `export-local --interface FILE` writes the report for all source groups and sends the embedded C to standard output. The leading `--interface` option can appear in either order with other leading options. Each group supplies its own grants, module selections and C host binding.

In either command, `--public-prefix PREFIX` can replace the procedure and symbol pairs for a group. It selects public concrete procedures defined by the selected root module in declaration order. Imports, generic procedures, methods, private declarations and foreign or assembly leaves are excluded. Each symbol concatenates the prefix with the procedure name, replacing periods in the name with underscores. The usual symbol, signature and grant checks apply to every selected export. An unsupported export fails the group.

The report's `sources` lists absolute input paths for the transitive Vive source closure, including import spellings, selected implementations and export configuration files. Each `exports` entry gives the group `root`, `procedure`, C `symbol` and `declaration`, `placement` (`external` or `embedded`), `inlineRequested`, relative generated `files`, reachable `workers` and `providers`. Embedded entries have an empty `files` list. Each provider has a symbol and declaration. Each worker identifies its `source`, `location`, `procedure` and concrete `instance`. Its `symbol` and `declaration` are null when lowering consumes the instance without emitting a C worker. Its `provider` identifies a foreign or linked symbol when present. The report describes C generation. Inlining and retention in a linked executable depend on the C toolchain. [Batch and embedded export replay](../bench/foreign/local_exports.py)

#### Embedded C exports

`nativeC export-local [--interface FILE] [--host-prototypes] [--inline-root C_SYMBOL]... FILE (PROCEDURE C_SYMBOL)... [flags] [--from FILE ...]` packages typed-storage exports for inclusion in one C translation unit. Each file group is loaded and checked once; each selected public nongeneric entry then specializes under that group's own foreign-module grants. A grant in one group does not authorize a leaf in another. The wrappers use `static inline` linkage, and each export has distinct private layout, disposal, shift-helper and worker names. This changes C packaging, not the admitted word/view signature or its success, refusal, fault and visible-write rules.

All roots that share the translation unit must be supplied in one invocation. Before writing any generated C, the command rejects duplicate wrapper names, foreign-provider capture of a wrapper or its private identifiers, and incompatible checked word or buffer declarations of a shared provider. In the default mode, compatible shared providers are declared once in first-use order. Shared scalar-runtime identifiers retain their collision checks. The host includes the generated file with the runtime headers and supplies the admitted provider definitions. The C compiler may inline calls across this boundary; the command makes no inlining or performance guarantee.

The leading options precede the first source file and can appear in any order. Repeat `--inline-root C_SYMBOL` to select private entry workers by their exported C wrapper names, including names in later file groups. An unknown name rejects the entire package before it writes any C. For GCC and Clang speed builds, an eligible selected worker gets `always_inline`. Helpers, foreign providers, roots called from their own specialization, and roots with the existing strip-loop placement use their ordinary placement. Unoptimized and size builds omit the attribute. The public wrapper and host checks use the same calling convention in every mode.

With `--host-prototypes`, the host must include full provider prototypes before the generated unit. Instead of redeclaring each reachable provider, Core emits a C11 static assertion of its compatible function-pointer type. A missing declaration or incompatible signature fails C compilation, including a signed/unsigned mismatch that an ordinary call could convert implicitly. The host must also enforce complete prototypes, for example with GCC/Clang `-Werror=strict-prototypes`: C11 compatible-type matching alone can accept old-style declarations. These checks evaluate no provider call. Additional declarations in the host header grant no source authority. Default declaration emission, source-group grants, cross-root checks and provider initialization, lifetime and no-unwind obligations remain unchanged.

`renderExport_foreign_origin` establishes the same per-reachable-origin grant property for the renderer used by both local and ordinary exports. It does not authenticate paths, verify host/provider behavior or prove the C renderer. Local packaging adds no value universe, ownership transfer, asynchronous retention or implicit grant. The [two-module local-export replay](../bench/foreign/local_exports.py) exercises distinct private layouts, shared providers, ordinary success/refusal and grant isolation; ordinary external exports and the experimental owning path retain their separate admission.

#### Experimental owning Rust host

The opt-in `nativeOwn SOURCE API HOST_METADATA OUTPUT` route uses `HostOwned.bind`, ordinary checking/key lowering and `Native.HostOwning.bundle`. API selection names concrete public procedures and an owning receiver or associated function. Reachable explicit faults and foreign leaves are rejected. Scalar formals/results are `word` (`u64`), not `f32` or `f64`. The initial owning profile also rejects reachable floating arithmetic/conversions requiring thread-control admission; bit-only floating transport, unused floating locals and arithmetic outside the reachable instruction graph do not by themselves trigger that rejection. Reachable arithmetic still counts when its result is later discarded. Admitted ordinary owners use closed structural disposal, owned words, buffers or sparse slots containing explicitly granted opaque Rust values. The first profile rejects inline opaque fields, protocol resources/fallible finalizers, cursors, mutable byte views and general escaping borrows.

An anchored or paired record requires its live Core shared views and MUST NOT become a freestanding owning-host handle, even when its representation is disposable. The owning exporter checks this dependency before accepting host bindings or ordinary structural disposal. This includes positions anchored to immutable bytes. A typed C export may borrow bytes synchronously and return ordinary words after using a position locally. A native worker may use checked anchored locals while its caller provides the underlying view. The Rust interface accepts the borrow and returns the declared scalar payloads.

Each grant binds the exact declaring module and opaque type to one Rust type, nonzero target size/alignment and monomorphized destructor. Equal geometry does not establish nominal identity or validate an arbitrary object. The current qualified target is x86_64 Linux little-endian ELF, using one target/provider/geometry instance throughout the link. Host values must satisfy the provider's `Sized + Unpin + 'static` contract. Allocation may refuse while retaining existing residents; destruction and allocator callbacks must not unwind through C. The [provider contract](../tools/host_owned/PROVIDER.md) states the remaining validity, allocation and mobility obligations.

Raw entries return three distinct statuses: `0` means no transfer and leaves all input owners/output storage untouched; `1` and `2` select the worker's declared `err` and `ok` live sets. Worker refusal may have already consumed an input, and only values live on that exit are published. This is not an atomic transaction over the incoming owners. Whole-object extent/alignment and conflicting-object checks precede field reads and worker execution. Range arithmetic does not establish pointer provenance, readable memory or a valid Rust value. The maintained safe Rust methods call separate hidden typed entries, recover only the selected outcome and abort on any unexpected status; raw no-transfer must not be decoded as ordinary worker refusal.

Incoming read-only `bytes` formals become synchronous `&[u8]` arguments and remain live on both exits. They cannot be stored, consumed, returned as new byte views or retained after the call. One descriptor transports the original pointer and byte length without copying the payload or making a boundary call per byte. Empty/interior slices and shared payload aliases are admitted. Descriptor objects are checked before reading payload extents; payloads must not overlap nonshared argument objects. An unsafe caller also keeps them disjoint from resident allocations that a consumed or mutable owner may change or release, and supplies readable immutable storage for the full call. General mutable/retained slices are outside this profile.

An incoming owner reference remains live on both returns. A returned resident loan must name a nominal host value and derive from its exact shared receiver; its Rust lifetime follows that receiver. Typed wrappers use `MaybeUninit` for vacant outputs and conditional `ManuallyDrop` recovery for moved inputs. Their explicit `--thread-neutral-provider` assertion covers allocation/release/drop behavior; transitive Rust type bounds determine `Send`, and generated controls remain `!Sync`. The compiler's profile alone grants no thread-transfer guarantee. Safe forgetting may leak a disposable owner and does not establish eventual disposal or protocol completion.

The additive Rust `slots` module retains the by-value API. `Slot<T>` holds either one live value or vacant storage; `get`/`get_mut` borrow only a live value, `take` empties the slot, and Drop destroys only a live value. Its generated companions use `slots::on(&mut owner)` for receiver methods or `slots::Access::<Owner>` for associated methods, with `&mut Slot<T>` for nonreceiver owning arguments. Every required live/vacant state is checked before C runs. A mismatch returns `SlotCall::InvalidState` without transfer, replacement or disposal. `Success` and `Refused` commit the complete declared live set before exposing scalar results; refusal may consume an input. Unexpected typed status aborts. Move receivers and returned loans continue to use the by-value API, and the module name gains underscores when necessary to avoid an owner-name collision. Slots retain their value's thread restrictions.

The private typed entry may place a fresh success-only word or nominal host output directly in caller storage when the bounded `OutputPlacement` analysis admits it. Checked occupancy is a premise: the selected place starts vacant, is initialized at most once on a path, is full on every successful root exit and vacant on refusal. After initialization, reachable operations may not mention it or perform allocator, destructor, foreign or unknown effects. Recursive, unsupported or budget-exhausted analysis retains staging. The actual ABI class is checked separately. Only opaque owning inputs use resident input storage; native controls, word inputs, loans and byte descriptors retain staging. Raw wrappers retain their existing preflight and staged behavior.

Fresh typed output storage must remain disjoint from complete resident allocations, and opaque accesses retain their provider restrictions. `Unpin` permits movement; it does not establish equality of arbitrary address-observing callback traces. Transient storage addresses are not stable value identities. The analysis and dependency-membership result are not a C/Rust refinement theorem. The [bounded qualification](../../docs/spec/results/core-positioned-placement.json) separates original native observations from correspondence of later generated products; provider validity and non-unwinding behavior remain explicit obligations.

A hidden typed owning entry may qualify its mutable receiver control pointer with C `restrict` only after classifying the whole specialized graph, including both call outcomes. Other arguments must be words or success-only vacant opaque outputs. The admitted frame/representation/owned-slot operations and checked calls have no byte windows, shared or borrowed slots, foreign leaves, faults, allocation or destruction. The wrapper stages the inline control in a fresh local and copies its current representation back on either outcome. All accessed live backing, including slot elements and occupancy flags, must be disjoint from the receiver's complete inline bytes even when it is a subobject of a larger allocation. Output storage must also be distinct. The raw entry keeps its independent checks; a failed classification retains the unqualified typed entry.

The [receiver access model](../design/typed-receivers/WindowAccess.lean) proves the access condition for finite classified traces and slot-subobject bounds at arbitrary stride. Complete footprints, correct C pointer-origin attribution, bounded accesses and disjoint live storage are premises. Its counterexample shows that separating top-level arguments alone is insufficient when an independent pointer reads a modified receiver. Source review supplies the correspondence to emitted C; this is not a C-compiler or Rust-provenance refinement theorem. The [qualification account](../design/typed-receivers/README.md) retains its original product/compiler scope.

The [maintained build guide](../tools/host_owned/README.md) and [bounded component evidence](../../docs/spec/results/core-owning-host.json) describe the qualified Queue/Pair/Page/Packet cases. Model witnesses, native rendering, Rust validity and provider behavior retain separate trust boundaries. This route adds no automatic Surface connector, general Rust-value equivalence, whole-application acceptance or performance claim.

## Scoped traversal API

<a id="vc-014"></a>
### VC-014 - Structured traversal preserves access and indices

`Vive.ScopedTraversal` admits plans over chunks and indexed single-cell loans, connecting disjoint edits to the memory model. Under normal-completion conditions, traversal preserves original logical indices and exact visitation. The Rust adapter supplies scoped execution, a serial cutoff and spawn-refusal fallback under its contract.

The ordinary `.vive` parser does not produce this Plan. Surface's structured loop requires a connector preserving callback access, returned authority, captures, panic/failure policy and host boundaries. A serial threshold or refused spawn cannot justify skipped or duplicated completed work.

Surface separately composes ordinary count loops, private edit calls and checked
byte windows into a bounded serial traversal. Its [finite qualification](../../surface/tests/libraries/scoped-byte-traversal/QUALIFIED.json)
observes status, result words, retained byte writes and native canaries, with
callback counts unobserved. No Core rule or ABI changes are needed for this
composition; it does not supply the missing generic Plan connector.

Typed packed-byte maps are separate serial operations. Their optional `reverse` mode visits complete source elements from last to first while writing destination elements from first to last. Element byte order is still determined by each declared layout. The map's preflight and completed-prefix rules are specified under VC-016; this form does not implement the parallel traversal Plan.

## Admission and modeled execution

<a id="vc-015"></a>
### VC-015 - Surface must justify its translation

The common abstract instruction forms are primitive-with-two-successors, jump, external branch, call, tail call, structured fork and success/failure return. A machine contains an active task or a returned result; continuation frames retain saved callers and sibling/returned-child states. Local and shared worlds evolve through the supplied primitive runtime. Waiting preserves the admitted live state.

The checker validates instruction contexts and all legal continuations. Elaboration inference returns an independently checked graph whose erased instructions and signatures match the resolved input. Parsing, source-name resolution and the selected library semantics are inputs to these statements.

Typed-storage declaration checks and instruction resolution are available in the Lean [`Vive.Core.Check.Resolve`](../Vive/Core/Check/Resolve.lean) module. Its resolution helpers do not admit a program. `Vive.Core.withChecked` still checks control-flow custody, scalar calls, finite native instantiations, disposal and tables before returning a checked program. The module split changes no ordinary source syntax, outcomes or Surface admission requirements.

For accepted common programs, represented entry states, a valid initial world and the library laws, every finite scheduler/environment choice sequence retains the modeled typing/custody properties. Any completed return has its declared type. This is prefix safety, including executions that wait forever. It is not arbitrary termination, general deadlock freedom or correctness of every foreign runtime.

`Vive.Core.Checked.checkExecutable` selects `main` and checks its entry and exits. A closed service starts with vacant data slots and fresh declared protocol grants, then releases owners and settles grants on both exits. Library admission accepts reusable procedures with incoming data and authority. C emission uses the common checked graph and the admission for the selected entry.

![Elaboration, Core admission and execution are separate checked stages](../../assets/spec/admission.svg)

![Conceptual pipeline animation, with a static alternative in the HTML reader](../../assets/spec/lowering.gif)

## Optimization and native rendering

<a id="vc-016"></a>
### VC-016 - Profiles preserve semantics

A loop can reuse a view's entry extent if every edge continuing inside the
loop preserves that descriptor. A call may replace the descriptor on an
exit from the loop. Writes to the payload affect which accesses may be
reordered. The planner accounts for the observable prefix of a call even
when the call faults or never returns. Callbacks, allocation, release,
ownership transfers and floating environment observations constrain the
schedule. [Region effects](../Vive/Core/Optimize/Loops/Effects.lean)

Several stores can address fields of one output record on each iteration.
The planner measures their footprint from the lowest field offset to
the furthest field end, including gaps. If this fits the stride, the planner
can group writes subject to the dependencies of every read and write.
Each field keeps its width, byte order and position in the sequence of
stores. A helper that borrows an eight-byte window still requires all
eight bytes even if it writes only three. If an iteration can refuse, a
group may publish its stores after all checks for the group succeed. If
a check fails, the ordinary loop resumes at the first uncommitted iteration.
This preserves the writes preceding refusal within a partially written
record. [Record stores through a borrowed window](../tests/integration/typed_lanes/maps.vive)

Run `vive loops FILE ROOT --json` or `vive opt inspect FILE ROOT --through loops --json`
to see the plan for each worker. Supply the declaring module's
`--trust-foreign-module FILE` grant for ambient providers. A region's `effects` lists the effects
throughout the region and those on edges that continue within it. Its first
ordering barrier identifies the operation, source location and reason.
`laneOutput` describes the offsets and layouts of grouped stores and the
evidence or guard needed to separate them from reads. `arithmeticRegion`
reports whether a worker can attempt a native arithmetic region and which
operations determine that decision. An eligible worker still checks its
inputs at runtime. [Reading the report](../bench/optimizer/README.md)

For an unsigned minimum, either bounded operand suffices to bound the result. A maximum needs bounds for both operands. This permits narrower ordered map operations while preserving the original stored word, extent checks and refusal paths.

A borrowed Rust record scan may return the fields used by a straight-line terminal directly from the last complete row when its checked cursor and extent justify every read. If no row is visited, the terminal sees its incoming words. If a partial row can expose intermediate assignments on refusal, the original checked reads preserve those assignments. Arbitrary continuations use the scalar path.

When both ordinary Rust block layouts would need a program-counter dispatcher, the renderer may place one copy of a loop body before its header. Side entries may enter the reachable copies while the original loop keeps its single entry. The copied graph preserves the ordered source destinations for every emitted edge. [Control-flow proof](../Vive/ControlFlow/LoopEntry.lean)

For square root, the reference brackets the exact integer radicand between adjacent squared significands, chooses the nearest significand, and packs it once. The decoded-input proof covers every finite nonzero operand's shift onto the significand grid. Native conformance also depends on the selected floating-point environment and the platform square-root routine. [Integer bounds and rounding](../Vive/IEEE/Sqrt.lean) · [Decoded grid](../Vive/IEEE/SqrtBounds.lean)

The [byte-loop proof](../Vive/Core/EqualFieldBounds.lean) establishes ordinary Core success and mismatch continuations for complete reads whose private scratch and exit results meet its premises. The native worker can compare the original borrowed bytes on those spans. If a bound or either view cannot cover the span, the scalar path retains the original checked reads and refusal edges. The proof concerns the Core machine. C and Rust callers exercise the compiled worker in separate execution tests.

The Core optimizer applies constant propagation, access and owner-cell analysis, saved-word analysis and call-graph refinement to each concrete checked procedure. A bounds fact identifies the descriptor, index and complete access width. Each ordinary incoming edge must establish the fact, or a guarded body must establish it at its entry and preserve it to the use. Calls invalidate facts about writable actual slots and preserve facts about unpassed slots and retained formals. Byte stores retain their independent value-range refusal. The C emitter consumes the selected decisions for every native caller. Rust borrows reach the same bounds checks and optimized instructions. Native rendering and host toolchains remain in the trusted boundary. [Optimizer](../Vive/Core/Optimize/Pipeline.lean) · [Width and call-footprint proofs](../Vive/Analysis/Bounds.lean)

The [loan-state proofs](../Vive/Core/Loans.lean) establish immediate-parent retention and the universal origin-coverage test. `SlotState.joinReads_retains` requires a valid parent index below the slot-table size; alternative-parent protection and successful coverage retain their stated premises. These results and `BorrowPath.protects_root` do not establish complete checker correctness, native pointer lifetimes or provider refinement. The origin union is checked metadata; the runtime still carries one reference or slice, with no additional origin tag or host ABI change.

A word-width analysis may emit a 32-bit right shift when its closed analysis proves the source word fits 32 bits at that instruction. The selected literal count still follows the source word's modulo 64 rule: effective counts 32..63 yield zero for a proven 32-bit value. Unknown or invalidated facts keep ordinary 64-bit lowering. The analysis follows actual call/refusal histories; it does not infer a floating arithmetic contract from raw binary32 transport. This is an internal selection with no source, custody, host-ABI or Surface change; its model proof and native measurements remain separate.

A separate `LowWord.select` analysis may keep a private word local in 32-bit storage on speed-optimized x86-64 GCC when every use is insensitive to its upper bits. This is a property of uses, not a bound on the source value: arithmetic still evaluates on widened 64-bit operands before a selected local assignment discards upper bits. Full-width observations, escapes and unsupported operations prevent selection; formal parameters retain their original representation. Under its local-state relation and an original nonfaulting step, `LowWord.selected_step` preserves the control-flow edge, memory and formal slots while allowing low-word representatives for selected locals; an ordinary refused byte read is included. It is a per-step representation result, not a native-renderer or C-compiler proof. [Selection](../Vive/Core/LowWordPlan.lean) · [Reference relation](../Vive/Core/LowWordBounds.lean)

For bitwise OR, [`WordNarrow`](../Vive/Core/WordNarrow.lean) bounds the result below `2^32` only when both read operands are established below that bound. The separate private OR recurrence selection through `LowWord.select` relies on uses that discard the upper bits; it leaves the logical word and formal parameters at full width. These are distinct analysis premises, and neither result is a general proof of emitted C or the host toolchain.

`StripLoop` may select an inclusive counted loop with a positive fixed stride, straight-line local-word operations and reads from at least two distinct input-view slots. The views remain read-only and may alias. Its speed-only x86-64 GCC path checks every final read extent and the nonwrapping exit index, then visits groups of eight iterations followed by a scalar tail. A failed guard or unsupported target keeps the original scalar loop, including its successful prefix and original refusal edge. Selection retains the source header, increment, latch, read layouts and destinations. The selected-load and frame theorems cover individual reference steps; `schedule_eq` and `fold_eq` preserve the iteration order under an arbitrary transition. These results do not establish whole-procedure native refinement, vectorizer correctness or a general speed improvement. Other compilers and size profiles retain scalar execution. [Loop selection](../Vive/Core/StripLoop.lean) · [Schedule and load proofs](../Vive/Core/StripLoopBounds.lean) · [Focused checks](../bench/optimizer/strip-loops/README.md)

A guarded directional byte-scan selection may lower a checked load/store loop to `memmove` while preserving its final loaded byte and scalar cursor/count results. The bulk path requires nonwrapping complete source/destination extents and direction-safe overlap. Failed guards retain the original scalar control flow, including byte propagation and partial-write refusal. The [memory-snapshot results](../Vive/Core/ByteMoveMemory.lean) and [loop selection](../Vive/Core/Optimize/ByteMoveRuns.lean) retain their local premises; they do not prove whole-procedure native refinement or the C toolchain. This adds no source operation, host ABI or Surface syntax. [Directional checks](../bench/byte-ranges/README.md)

An individual checked exchange or swap can lower recursively into scalar field transfers. Record and storage-descriptor fields retain their original values and pairings; the original bounds checks precede all transfers. This changes the representation of one instruction, without replacing a library loop or changing its outcomes. The C renderer and compiler remain trusted.

For a certified read-only call input, `readOnly_reference_slot` preserves the complete value and occupancy of its slot at every finite, reachable reference-machine visit. `readOnly_pair` preserves the equality of two certified inputs that start equal. `restore_pair` shows that writing back the two unchanged copies to a repeated caller slot has the same effect as writing once. These lemmas do not prove termination, whole-procedure purity or native-renderer refinement.

`ScalarInputs.preserves_slot` covers actual checked reference histories for the forwarding certificate. The separate `relation_lowering_keeps` lemma proves that comparison-result initialization and restoration of the two operands and result leave every outside caller slot unchanged, for identical operands or either ordinary call return. This is a local property of that expansion, not a proof of the complete key-lowering pass, C emission or a foreign provider. It supplies no restored caller continuation after a fault. Existing native argument selection and host ABI requirements are unchanged.

The [reference frame result](../Vive/Core/RangeReference.lean) also preserves every slot outside the record and field footprint of checked `pack` and `unpack`. This supports the scalar-input certificate through disjoint record movement; it does not certify writes to a selected input or establish native-renderer refinement.

The native renderer supplies a distinct C scalar object for each repeated input at an internal `restrict` pointer boundary. A floating input copies its representation bits. The public host ABI stays the same. The reference theorems cover the modeled machine. The C renderer and platform retain their existing trust boundary.

The fresh sparse-storage certificate concerns admission at existing `slots.put` failure edges. `VacantSuffix.Certificate.on_prefix` assumes an actual finite reachable reference execution and a normal operation outcome; it proves that the certified put succeeds, without proving progress or excluding later faults. The checker uses the executable analysis while the reference proof retains its separate module.

The checked shift-to-zero loop analysis can summarize an exact two-update loop using the incoming word's bit length and wrapping accumulator arithmetic. Its witness includes the header, both instruction orders and intervening jumps; retained interior labels still execute their ordinary source instructions. A zero input exits without reading or initializing the accumulator. `ShiftRuns.history_zero` and `history_total` relate the selected exit to actual reference histories, memory and untouched slots. The native renderer and compiler-specific choice to keep or summarize the loop remain separate obligations; neither analysis recognizes a container name or supplies a replacement container algorithm.

The indexed-row analysis admits whole-row extent guards that divide the available capacity before forming row offsets. A failed guard retains the original scalar path, including partial writes and the first refusal. For selected nested loops with at most two remaining trips, a checked lap advances the counter once and preserves the dynamic bound. `StructuredLoop.ShortTrip.afterSecond` relates skipping the final header to the original modeled step, including maximum-word limits. The selector-to-renderer connection and native toolchain remain trusted. Source admission and the callable ABI are unchanged.

For fixed-width byte accesses, `Remaining.Plan` can establish an extent from a measured limit, checked cursor order, subtraction and a sufficient-width comparison. Cursor order must hold before interpreting wrapping subtraction as a distance. Facts intersect at all incoming edges, including refusals and loop backedges; calls invalidate affected argument facts on both outcomes. `Plan.byte_fits` relates an admitted access to the actual borrowed byte extent at a reachable reference-machine instruction. `reference_load` gives the resulting read, while `oversized_store` retains exact unchanged-state refusal for an out-of-range value. Native lowering may remove only the established extent check; store value-width checks remain. These [source/model and finite native checks](../bench/optimizer/remaining-bounds/README.md) do not prove native rendering, pointer validity or a performance result for a later source revision.

The certificate may carry a measured upper bound through word copies and the appropriate unsigned-comparison edge, and track a proven zero cursor separately. Discovery only proposes candidates; the closed certificate must establish each use after joins and invalidation. Owning workers use the same remaining-byte analysis. These internal admissions preserve source outcomes, value-width checks and the checked fallback, and add no public range precondition or timing promise.

Literal and computed byte offsets use the same difference analysis. Independent groups of queries can each have a closed certificate. A successful window of length `n` supplies its extent. A length comparison or a subtraction with a proved lower bound can establish the same fact. The proof follows reachable Reference executions through joins and calls. It covers the read or write and preserves the independent refusal for an oversized store, including any earlier successful writes. [Difference proof](../Vive/Core/Difference/Reference.lean) · [Executable byte fixtures](../bench/optimizer/fixed-byte-bounds/README.md)

A separate `StoredWord.Plan` can discharge a store's value-width test when unsigned literal comparisons establish an upper bound for that word. Joins retain the larger incoming bound; writes, unknown effects and passed call arguments invalidate it on either outcome. A missing or exhausted closed analysis keeps the ordinary test. `Plan.value_fits` concerns every actual reachable reference visit, including restored call histories. Given readable view, index and word operands, `Plan.reference_store` retains the independent short-view refusal and its unchanged slots and memory, or the successful byte write. Only a justified value test disappears; address/extent admission remains separate. Earlier admitted writes remain visible after a later refusal. Ordinary and owning workers use this selector. These results establish neither host-pointer lifetime nor C-renderer or compiler refinement. [Plan](../Vive/Core/StoredWordPlan.lean) · [Proof](../Vive/Core/StoredWordBounds.lean) · [Fixtures](../bench/optimizer/fixed-byte-bounds/words.vive)

Word multiplication returns the low 64 bits of the product. For two sign-extended 16-bit operands, the complete signed 32-bit product has the same 64-bit encoding. Both backends can use ordinary wrapping word multiplication, including at control-flow joins and after calls that replace an operand. The native compiler selects the machine multiply. [Arithmetic](../Vive/Core/SignedProductArithmetic.lean) · [Fixtures](../bench/optimizer/word-narrow/words.vive)

The [foreign word-return model](../Vive/Core/ForeignWords.lean) constructs the Core slots for either ordinary word-ABI completion. The host chooses status, staged words and external effects. `staged_word` relates populated originally vacant slots to the existing selected write list; `returned_input` and `caller_input` preserve each retained input and restore the complete caller slot for repeated occurrences. These are conditional return-projection results, not execution of arbitrary C providers. Ordinary and opaque reference execution still reject reachable foreign leaves; provider initialization, ABI, nounwind and external effects remain trusted.

The reference machine now resides in `Vive.Core.Reference.Machine`; `Vive.Core.Run` imports it and retains the host driver. This module split preserves the machine definitions and host entry contracts.

The privileged `runOpaqueObserved` reference entry accepts logical opaque identities and custody tokens, checks entry occupancy and records logical drops. It does not interpret Rust object bytes, authenticate host grants or prove that a native allocator/destructor implements those receipts. The owning-host component checks in VC-013 remain finite integration evidence, not a C/Rust refinement or terminal-protocol theorem.

Fixed-offset byte reads and writes can use a compile-time extent instead of runtime offset arithmetic. A bounded initial chain of fixed-field reads and literal comparisons can share one entry length guard only when a short view must reach the same ordinary refusal without observable partial effects. `BytePrefix.Chain.short` relates that refusal to actual reference execution, and `Entry.called_refuses` preserves restored parent views and formal slots. Original body labels retain their checks for other incoming branches. Variable offsets, unsupported prefixes and stores retain their ordinary checks. The [fixed-field fixture](../bench/optimizer/literal-bytes/README.md) records the precise selection and native trust boundaries.

Eliminating a loop or access check must preserve the failing iteration, successful-write prefix and endpoint behavior, including strict and equality-bounded loops. A version's bounds evidence applies after its guard succeeds. Grouped validation may resume at the first uncommitted iteration. Reordering a region requires preserving its observable exits, live values, ownership and effects. Inspect the chosen schedule and its guards under the actual export root with `vive loops FILE ROOT --proc INSTANCE --target c`. [Loop diagnostics](../bench/optimizer/README.md)

The typed-storage emitter can omit an interior word-span probe when a closed forward analysis proves a nonempty shrinking window on every incoming path. The current analysis handles procedures with at most 96 instructions and 32 slots; calls or unsupported operations leave the original checks in place. `span.open`, `move` or `drop` clears all analysis facts. The covered search implementation keeps its final probe checked. `Window.Plan.reference_load` relates each admitted load to the original interpreter's cell, slot update and successful continuation over every reachable intraprocedural prefix, assuming readable span/index operands and the declared frame size. This does not prove the C renderer or arbitrary host-pointer validity.

The typed-storage Range pass can separately prove word loads and owner stores within bounds, including across calls that leave the relevant slots unpassed. It considers at most eight storage/index/limit candidates in a procedure with at most 96 instructions and 32 slots. Unconditional certificates need no new entry test. Guarded specialization requires at least two distinct live owner/span and word-limit pairs and a useful loop check to remove; all selected limits must be within their storage extents before the specialized body runs. When all selected bounds use the same limit word, a failed gate continues in the original checked body. With distinct limit words, failure calls an outlined checked helper. The earlier Window pass remains active for word loads; byte accesses retain their existing checks.

`Range.Plan.reference_load` and `Range.Plan.reference_store` relate admitted operations to the original value interpreter along a reachable prefix, assuming the operation's readable operands and storage and, for a specialized path, the selected entry bounds. Calls may return arbitrary values into passed slots on success or refusal; the model uses the interpreter's ordered move/restore operations and preserves facts only where justified. A fault has no continuation in the caller. These theorems do not prove C rendering, compiler behavior or host-pointer validity.

The outlined checked fallback may receive a live word input by value when every instruction preserves that slot. Range analysis and `WordInputs.select` share a per-exit write footprint; passed call arguments and operations with unknown effects exclude a word from selection. `WordInputs.reference_slot` preserves the selected slot's exact value and occupancy across reachable reference-machine visits, including either normal call return. Only the private checked helper uses these copies; the public entry and specialized range body retain their existing calling conventions. This does not prove native rendering or change caller-visible writes, refusal or cleanup obligations.

A caller may select a private merge/weave worker without repeated access checks when the compiler proves both ordered, clamped run endpoints, the required owner extents and every selected output store. The proof follows actual interpreter prefixes, including prefixes before a later fault; its frame-size facts require the declared root and call arities. Byte-window calls clear the tracked owner-capacity facts and retain normal window preflight/restoration. Unproved sites keep the ordinary checked worker. The public ABI and source-order refusal/fault effects remain unchanged. These model results do not establish general C-renderer refinement; the [call-bounds fixture](../bench/optimizer/call-bounds/README.md) separately compares native and reference outcomes.

A typed procedure may declare `tabulate u8|u16|u32|u64 count` before instructions/labels. The decimal count is 1..65,536. The root is nongeneric with one live in-place word argument retained on both exits; every reachable concrete helper uses only word slots. The native emitter evaluates each input from zero through `count - 1` with fresh interpreter state and 100,000 instruction fuel per row. Refusal, fault, fuel exhaustion or storage-width overflow rejects emission with the original source location/name and failing index. Accepted rows become immutable C data; out-of-domain inputs execute the ordinary body. Reference execution always uses the checked body. This adds no effectful compile-time execution or external ABI.

`[private] table name width`, followed by rows and `end`, declares 1..65,536 immutable words. Whitespace separates entries. Outside quotes, `#` begins a comment. A decimal or hexadecimal integer MUST fit the table's declared width.

A quoted byte sequence (`QUOTED-BYTES`) in a `u8` table contributes one entry per decoded byte, with no trailing terminator. It uses the UTF-8 and escape rules for [quoted byte arguments](#quoted-byte-arguments). Numeric entries and strings can appear together. For example, `0 "é"` contributes `0 195 169`. The 65,536-entry limit applies after decoding.

A table row also accepts the single token `be"..."` (`BE-QUOTED-BYTES`). Core decodes the quoted contents using the UTF-8 and escape rules for [quoted byte arguments](#quoted-byte-arguments). The decoded bytes MUST fill the declared width exactly. The first byte occupies the most significant eight bits, independent of the target's byte order. For example, `be"(c) "` in a `u32` table denotes `0x28632920`. The trailing space supplies the low byte. This spelling is local to table rows. [Checked table examples](../bench/tabulate/literals.py)

The optional header clause `offsets index index-width` declares a second table with the same visibility. Its first value is zero. Each subsequent entry is the number of elements through the end of the corresponding data row. A quoted byte sequence in a u8 table contributes its decoded length. An empty string can delimit an empty fragment. Blank and comment-only lines contribute no row. Both tables obey ordinary entry-count and width checks. For example, rows `"é"` and `7 8` produce endpoints `0 2 4`.

The declaration defines a nongeneric, in-place word procedure. `call name index else outside` replaces an in-range index with its table value. An out-of-range lookup takes the refusal edge and preserves the index. A live read loan prevents overwriting the index. A public table can be called across imports, and `private` limits it to its declaring module. Native code emits a read-only array and a bounds check. The checker records the lookup internally as `table.lookup`.

`nativeC tables FILE` writes public literal and computed tables in declaration order as tab-separated names, word widths and unsigned decimal entries. Private tables are omitted. A refused computed initializer rejects the command before any table output. The listing uses the same checked values as native C data.

`[private] map name [reverse] input-layout output-layout mapper` defines a nongeneric procedure with `src:bytes`, `dst:mutbytes` and a vacant word result. `[private] map name inplace layout mapper` takes one exclusive `plane:mutbytes` and updates each element in that layout. Only a separate-output map admits `reverse`. Either form may add `with word` or `with bytes` after the mapper name. The generated map accepts the corresponding live context immediately before its result. The mapper must be nongeneric and retain the live element word and any context on both ordinary exits. It may allocate, refuse or fault.

With `word`, each element receives a fresh copy of the caller's original context. With `bytes`, each element borrows the same read-only view. The mapper may read it or pass a checked subwindow to another procedure. Its borrow ends with the call. The caller may lend a mutable actual read-only. A read-only source and context may overlap. A writable destination and context may use disjoint ranges of one allocation. At the native boundary the provider must keep every supplied extent valid during the call. Overlap of a nonempty writable range with a nonempty context refuses before processing, including for an in-place plane.

Maps with no capture and maps with a word capture retain their existing Reference instruction sequences. Maps with a byte capture use checked reads and writes in the declared element layouts. Mapper refusal leaves the current element untouched and preserves the completed output prefix. A fault follows the enclosing cleanup rules. [Read-only lookup example](examples/storage-byte-map-context.vive) · [Reference and native cases](../bench/byte-map/README.md)

`layouts Name tag:layout ...` declares a nonempty finite set of concrete byte layouts. Tags are unique within a set. Set names are unique across the linked modules. A map binds a layout parameter with `I:Name` and can use `I` again for the same choice. Independent parameters expand over every combination. In the procedure name, `{I}` expands to the selected tag. Each expanded name must pass ordinary identifier, scope and uniqueness checks.

For example, `map reorder_{I}_{O} I:U16Order O:U16Order increment` imports the two 16-bit byte orders from `std/byte_layouts.vive`. It declares four ordinary procedures. Each has concrete byte layouts and uses the same checked mapper and map ABI as an individually declared map. The reference and native examples exercise all four with an increment that distinguishes the input order, output order and carry. [Layout-family example](examples/storage-layout-family.vive)

Maps read unsigned elements in the declared byte order and write the mapped values in the output layout. The 24-bit layouts access exactly three bytes per element, and the 48-bit layouts access exactly six. `U48Order` supplies both six-byte orders for map families. A map can use a six-byte input and a two-byte output with the same ordinary word mapper. [Six-byte field and maps](examples/storage-u48.vive) Incomplete input elements or insufficient separate output capacity refuse before any mapper call or write. A mapper refusal, fault or value wider than the output element leaves that element untouched and preserves the completed destination prefix. Success returns the number of bytes written; an unused output suffix is unchanged. Empty input succeeds with zero without calling the mapper. Borrowed views remain live on normal returns. Separate source and destination views must satisfy the host's disjointness rule; an in-place map uses one exclusive view. Core elaborates each declaration into a checked scalar source loop and compiles that same body through the ordinary instruction emitter. Its preflight, byte accesses and mapper calls are source instructions; there is no separate C map implementation. Fixed-width byte load/store primitives retain their ordinary native lowering. This introduces no new ownership ABI.

Without `reverse`, source elements are visited in increasing order. With `reverse`, element `i` of the destination is mapped from source element `count - 1 - i`; the destination cursor still increases. Reversal changes element visitation, not byte order within an element. Captured words, mapper effects, refusal and fault follow this visitation order. Reverse in-place declarations and repeated mutable actuals are rejected, including two windows of the same mutable view; the existing host-entry overlap checks remain in force. `reverseElementBounds` proves the mirrored index identity and that its element lies within the input, assuming `i < count` and `count * width ≤ length`. This arithmetic result does not establish interpreter/native correspondence or C-renderer correctness. The [reverse-map replay](../bench/byte-map/README.md) separately exercises reference and native behavior.

Allocation refusal is observable even if a value is immediately dropped. The current shared allocation boundary preserves the actual allocator result under optimization, including LTO, without requiring unused payload stores to survive. A result-only optimization cannot silently remove a declared failure path. Placement and preservation of this boundary are native-adapter obligations.

Vector shifts, sparse gap growth, packed-byte maps and compaction finalization compile their ordinary Vive bodies. General compiler analyses may simplify their instructions when they preserve the observable effects. Native compaction operations retain their index and vacancy checks unless a closed control-flow certificate proves the corresponding refusal impossible on actual interpreter histories. A certified exhausted `compact.close` transfers the existing backing and kept length; other closes check the cursor indices. These internal analyses change no dynamic contract or Surface capability. Allocation, growth, occupancy bookkeeping and compiler-derived structural disposal use native support. The [runtime boundary](../runtime/README.md) identifies those operations and the scope of historical benchmarks.

The language does not promise a particular optimization, instruction count or benchmark ratio. A missing optional analysis retains the operation/check. `cold` changes placement advice without changing type checking or interpretation. Theorems for an analysis/model do not automatically prove its C rendering, compiler flags, runtime adapter or hardware implementation.

## Runtime and target boundaries

<a id="vc-017"></a>
### VC-017 - Runtime roots are explicit

The ordinary native C path uses the declared runtime and target capabilities, with `-pthread` for its supported concurrency runtime. Observation output is opt-in through `VIVE_OBSERVE`; it does not define the language's value semantics. Exact host behavior and linked components must be included in deployment accounting.

The ordinary reference CLI alternates unfinished siblings, chooses the first external branch unless configured otherwise, and reports failure to return after 100,000 steps. Options exercise environment paths such as allocation refusal, lost acknowledgement and cancellation. This reference policy is not the all-schedules theorem's only allowed schedule.

Typed-storage interpretation defaults to 100,000 instructions and 1,048,576 live owner words plus buffer slots. `--fuel`, `--max-elements` and `--deny-allocation` configure the documented reference limits/fault injection. Fuel exhaustion is a tool error; allocation-budget refusal takes the ordinary typed failure edge. Native allocation uses the real allocator and has neither reference limit.

## Diagnostics and observable results

<a id="vc-018"></a>
### VC-018 - Errors retain the source cause

Source diagnostics retain file/line, procedure and relevant block/instruction where available. Dispatch lowering maps synthesized tests back to their source call site. Compiler parse/name/type/admission failures are distinguished from program error returns and reference fuel limits.

`./dev signature FILE [NAME]` describes calls in the entry file's scope.
The query reports the declaration location, visibility, parameters and
their modes, ordered results on success and refusal, and example call
forms. A framed declaration also exposes its physical entry and exit
places. A call with concrete operands still undergoes type, effect and
loan checking. [Signature query](../../surface/README.md)

The Core `declarations` command writes the checked interface to standard output and exits 0 on success. Source parse or type rejection exits 65 and reports its diagnostic on standard error. File or import I/O failure exits 1, and invalid command usage exits 2. A failed query yields no interface. [Declaration command](../design/checked-declarations.md)

The common reference JSON reports status and physical rows, with optional imported resource observations. Typed-storage scalar entries return `{"status":"ok","result":N}` or `{"status":"err","result":null}`. These are tool observation formats, not a new shared wire ABI for Surface values.

## Compiler work and capabilities

<a id="vc-019"></a>
### VC-019 - Checking is bounded and reproducible

Common context inference and typed generic checking must terminate or report an implementation limit. Arbitrary program safety and eventual resource release are not decidable by one complete effective checker. Required evidence can be supplied by admitted library laws and supported dynamic checks; unsupported programs may be rejected conservatively.

Core checks the captures, mobile types and ordinary exit states of joined workers. Running the compiler’s own declaration checks in parallel is a separate scalability goal. A future connector must record source and reviewed Git revisions, Core/toolchain versions, target, flags and selected profile. [Worker rule](#vc-008)

## Editions and cross-layer compatibility

<a id="vc-020"></a>
### VC-020 - Both layers evolve under one contract

The paired specs and shared manifest describe one reviewed contract revision. Any change to observable semantics, input/output contexts, capabilities, private visibility, host transport or supported admission paths requires a paired review and conformance update. Pure placement/performance changes may preserve the contract but must not inherit unrelated new proof claims.

A version match checks editorial alignment, not compiler refinement. The source-review record names inspected paths at a Git revision; it does not compute custom source hashes or certify uncommitted edits. Review the Git changes when updating it. Executable fixtures detect named regressions; they do not prove an unimplemented Surface connector. The maintenance guide requires source/spec updates in the same logical change and identifies which checks to run.

<!-- compatibility:start -->
| Contract | Surface | Core target / current boundary | Connector |
| --- | --- | --- | --- |
| [VC-001](../../surface/spec/SPEC.md#vc-001) - Meaning and representation | scalar-0-subset | wrapping Core words; typed explicit-width signed operations and binary32/64 arithmetic; scalar-0 emits integer range guards; full-u64 bitwise OR in checked Core procedures. A private single-parameter float family checks both f32 and f64 at definition and selects a concrete body at each call. Typed storage reads the upper word of unsigned multiplication with mulhi. Explicit unsigned full-word Surface arithmetic and packed byte projections lower to native Core operations. | scalar-0-only |
| [VC-002](../../surface/spec/SPEC.md#vc-002) - Evaluation and control | scalar-0-subset | linked checked procedures with named operands, private by-value words, ownership, protocol grants and ordinary success/refusal exits; bounded structured scalar lowering Certified repeated/literal scalar inputs also close through immutable host field/get/text-equality operations; actual non-val writebacks remain excluded. A framed condition can transfer to a loop, label or exit on the same line. | scalar-0-only |
| [VC-003](../../surface/spec/SPEC.md#vc-003) - Every outcome has a contract | scalar-and-stored-nominal-outcomes | checked outcome contexts; ordinary refusal propagation without implicit cleanup; owning-host no-transfer and separate worker live sets. A joined storage scope distinguishes four ordinary worker outcome combinations and retains its entire incoming state on launch refusal. A direct unwindowed call to a resolved nonempty local body with no ordinary refusal omits its unreachable refusal continuation during custody checking. Fault and byte-window preflight retain their own paths. Typed storage can explicitly discard a vacant scalar returned only on success. Checked storage producers can stage fresh success-only scalar outputs in private slots until successful return. An ordinary call may name one continuation for both outcomes. Each edge contributes its own checked state at the join. A trusted ordinary C provider can stage a fresh record of words on success. A refusal publishes none of its fields. Named alternatives carry the same checked payloads in storage and direct call matches. Borrowed cases retain the variant on both exits and lend payloads on a hit. Local, imported and foreign logical calls retain ordered results on both exits through lowering. | word-and-nominal-variant-results |
| [VC-004](../../surface/spec/SPEC.md#vc-004) - Custody survives every path | bounded-synchronous-and-view-dependent-owners | System receipts, typed-storage ownership checks and explicit nominal host disposal grants. For a whole word buffer at a foreign leaf, success changes custody and refusal preserves entry occupancy. Checked buffer contraction preserves every initialized element owner on either exit and retains the original backing on refusal. A mobile whole buffer may change worker or enter a capacity-one queue. A refused send retains its original descriptor and payload. A framed refusal handler lowers to checked branches through the active lexical handlers. | bounded-owners-and-private-typed-units |
| [VC-005](../../surface/spec/SPEC.md#vc-005) - Loans refer to actual backing | private-incoming-view-duty-and-operation-continuations | common partitions, typed word/byte views, collection-rooted reference results and checked call-scoped byte windows with disjoint literal or matching-cut prefix/suffix sibling loans; private-field read grants; owning-host synchronous shared bytes and receiver-rooted resident loans; exact-view anchored local records and borrowed collection iterators preserve their declared parent on both ordinary exits; a private one-field scoped wrapper may retain the identical immutable view; a wrapper declared via a field requires a direct projection of that exact field from the exact outer view; joins may forget field identity for ordinary reads; shared-reference and typed-slice results may retain multiple declared input origins; local read-loan joins retain every possible parent, with exact-view scoped records and single-receiver owning-host limits unchanged; private paired positions retain two ordered exact views through packing, movement, calls and returns; alternative-origin items remain independent of the position; typed slices of owned or shared compaction cursors borrow only their unread elements. Single private positions can bind an exact slice descriptor. Equal ranges in distinct slots cannot substitute, and double-ended library windows retain the original backing. A synchronous split lends two distinct mutable child ranges over the initialized buffer and restores the one owner on either ordinary exit. A live resident loan excludes buffer contraction because the backing may relocate. Typed-storage joins use distinct slots for custody transfers and borrowed views. Workers may borrow incoming word spans, compatible byte views, and shared references or slices of word, f32, or f64 until both arms join. Direct local captures and typed views of resources remain excluded. A generic joined reader infers the scalar element requirement and passes it to its callers. A mutable byte parent can share a call with its own literal zero-count window in either argument order. The offset still has to fit the parent. An immutable byte descriptor can anchor a private position. Its exact bare root must cross every call where the position enters or leaves. The rule applies to both roots of a pair. An ordinary typed-storage call can borrow the exact bytes of a quoted argument synchronously. A mutable formal rejects the literal. A private synchronous noescape foreign provider may borrow shared or exclusive byte views. The caller keeps each descriptor on both exits. A writable range must be disjoint from all other active ranges. A private position can retain two ordered immutable typed slice descriptor slots. Each remains live on both ordinary exits. A private position can bind one exact mutable byte descriptor. Calls transfer its exclusive position before changing the bytes. A mutable child may swap two indices inside that child. An active destination loan excludes a disjoint scalar slice copy. Reversing an initialized interval or an exclusive child preserves every resident and requires exclusive access. A shared view of a scoped mutable child borrows its root buffer until the view and derived references end. A nested split checks its cut against the selected parent and lends two disjoint descendants of the original backing. Scoped resident edits check child-relative indices and restore the current element and state on each ordinary exit. A statically bound method may borrow one mutable child or two distinct children. Each keeps its relative bounds and returns to the caller on either ordinary exit. Rotating two adjacent occupied runs requires exclusive sparse storage and checks both bounds and occupancy before any write. Two runtime-selected disjoint ranges lend their exact windows of one buffer or live child in request order. Projected places track partial moves, field conflicts and edge-local loan ends. Checked byte windows retain the backing and declared extent on success. Borrowed variant payloads retain the declared input root through their last use. Indexed byte windows validate complete signed-pitch layouts. An incoming mutable position can lend a byte window rooted in its exact descriptor. Byte planes distinguish logical width from readable padding. Byte and bit cursors anchor two-ended reads and trial commits to one descriptor. | private-typed-unit-only |
| [VC-006](../../surface/spec/SPEC.md#vc-006) - Liveness is not validity | specified-candidate | retained-reference, arena and generation models; integration scoped | pending |
| [VC-007](../../surface/spec/SPEC.md#vc-007) - Values compose their duties | stored-nominal-payload-custody | generic typed storage with explicit binary32/64 scalars, checked sparse-gap growth, positioned double-ended cursor compaction, explicit resources, structural keys and borrowed ordering by selected fields, stable key sorting and borrowed PackedBytes lookup; separate from concurrent System programs; certified literal and repeated read-only scalar call inputs through checked recursive Vive helpers; concrete opaque host values with no source representation or key operations; typed clz/ctz word operations and certified fresh literal puts; borrowed vector/deque/hash iteration, B-tree bounds/ranges/directional readers and checked packed-byte writing under explicit library invariants; bounded occupied-slot search, shared/consuming LinkedList iteration and ordinary word population count; direct trusted C word leaves admit literals/repeated inputs only when each selected live word survives both ordinary exits; 64-bit occupancy masks on owned/shared sparse storage and shared double-ended BTreeSet ranges; checked resident borrowing remains separate; unrelated scalars remain certifiable across shared field/word reads, borrowed comparisons and other supported primitives using known writes where available or disjoint explicit operands and destinations otherwise, subject to both-exit forwarding and byte-window exclusions; ordered-map/set consuming resource iterators with named ordinary disposal, explicit settlement and empty-only release; unchanged scalars remain certifiable across disjoint record pack/unpack footprints; B-tree map/set ordering admits projected K:ord keys while retaining payload duties and API-specific disposer requirements; private paired scoped records and lazy ordered-set union, intersection, difference and symmetric difference; independent copies of map readers and set-algebra cursors retain their views, and allocation refusal preserves the original without returning a copy; retained by-value foreign word leaves may close a certified ordinary forwarding path; ordinary i64_to_f64 interprets full signed words with nearest-even binary64 rounding; explicit live-word inputs give checked procedure bodies writable local copies and retain each caller word on both ordinary exits, including exact six-byte unsigned fields in either byte order; owned and shared compaction cursors expose their unread element count as a word; read-only storage leaves can expose words and shared bytes directly to Rust. A slice position can hold an affine file obligation. Its declared refusal can return the position for a retry. Typed storage admits unary same-precision binary32 and binary64 square root with existing arithmetic NaN observations. An ordinary generic call can infer its whole type list from consistent declared slot types, including vacant outputs. An owning buffer may contract to a capacity bounded below by its initialized prefix, including when the elements themselves own storage. Generic concurrent transports accept a common mobile element type. Successive protocol phases can choose different element layouts. An exclusive word, f32 or f64 buffer can copy an overlapping range from its original contents. Invalid extents preserve all residents. A private record may anchor its fields to an immutable bytes descriptor and retain that dependency on either ordinary exit. An exclusive sparse backing can move an occupied run, including overlapping ranges, into vacant newly covered cells without duplicating or releasing a resident. An exclusive word, f32 or f64 buffer can append original elements into its reserved tail without allocating. Invalid bounds or insufficient capacity preserve the buffer. An exclusive word, f32 or f64 buffer can replace an initialized interval from a disjoint shared slice of the same length. A mutable child can exchange two residents without duplicating their duties. A visible word field may supply a scalar snapshot before an ordinary call transfers its inputs. Direct field arguments require a read-only formal on both ordinary exits. In a scalar read, a local record and a byte layout with the same name make the qualified extent ambiguous. A checked buffer reversal validates the complete interval before moving its elements. A record may own descendants through fixed-size storage and generic wrappers when the reachable specializations are finite. A transferred child retains its own duties. Native disposal traverses recursive stores without allocation or stack growth proportional to the live depth. A nominal policy can bind a generic method to one checked concrete procedure per type tuple. Calls infer ordinary type arguments and specialize directly. The slice comparator returns a private nominal Ordering with three library constructors. Scoped mutable children can lend their exact range to ordinary shared-slice helpers. A nested callback restores its parent on both ordinary exits and preserves completed edits and outstanding disposal duties. Ordinary cached-key slice sorting requires only K:ord, projects at most once per resident and finishes disposal or explicit settlement of every acquired key before moving residents. Projection, scratch-allocation and settlement refusal preserve the original child order. A bound child procedure must match the authored child types and both exit dispositions. Declaration queries retain the authored formals and concrete policy tuples. Occupied-run rotation preserves the original residents and changes only their order. A shared view of one checked split child may stay live across a bounded edit, reversal or nested split of its sibling. The checker rejects overlapping and whole-backing mutations. The checked pair restores its parent on both outcomes and preserves earlier visitor edits. Checked generic requirements propagate key, ordering, disposal, worker transfer, shared-element and static-binding obligations through calls. Static copy and forget permissions derive through opted-in records and alternatives. Generic callers inherit only the required permissions. Copying a buffer element into vacant storage requires copy. Replacing a resident also requires forget. | checked-variant-case-transfer |
| [VC-008](../../surface/spec/SPEC.md#vc-008) - Scopes own child work | specified-candidate | System binary fork/join and typed storage dispatch of two checked procedures with distinct slots for whole mobile transfers and borrowed views. Certified scalar inputs may use repeated words or literals. Workers may borrow compatible incoming word spans, byte views, and shared references or slices of word, f32, or f64 until the join. Overlapping reads are allowed and writable byte ranges must be disjoint from other accesses. Ordinary and recursive calls propagate scalar-element and custody-transfer requirements separately. Four ordinary outcome combinations and an unchanged launch-refusal state are checked. General observation collections remain open. A synchronous noescape provider cannot be reached from a parallel worker. The same live incoming immutable bytes formal can supply several worker reads within or across arms. Each capture has its own logical slot. | pending |
| [VC-009](../../surface/spec/SPEC.md#vc-009) - Cancellation is a protocol | specified-candidate | Transaction and named I/O/reactor models, plus native typed storage dispatch that defers pthread cancellation until workers join and ownership is restored. General device cancellation remains scoped to its model or provider contract. | pending |
| [VC-010](../../surface/spec/SPEC.md#vc-010) - Protocol safety and progress are distinct | specified-candidate | Linked System resources, the bounded network-progress API and ordinary storage channel libraries. Capacity-one source endpoints transport a whole mobile buffer with exact custody on success or refusal. Liveness depends on peers and the provider. | pending |
| [VC-011](../../surface/spec/SPEC.md#vc-011) - Libraries declare the protocol once | specified-candidate | Unique explicit frame layouts and nominal phases. In ordinary typed storage a source library declares a phase tag, exact element type and tail for each endpoint. Successful use advances the endpoint, refusal preserves its phase, and ordinary finish requires the end phase. A construction library can bind a publisher that returns the unfinished owner on refusal and a disposer that consumes it on either ordinary exit. | pending |
| [VC-012](../../surface/spec/SPEC.md#vc-012) - Public contracts are closed | bounded-value-and-opaque-resource-modules | module/frame privacy, scoped field grants and eligible derived keys; opaque host bindings require their exact declaring module; raw IR has no source visibility; checked public/lexical typed declaration projections retain source names, readable fields and ordinary-exit masks; scalar-call preservation is certified from the complete checked Vive body graph; nullable nominal anchor types and scoped-formal loanFrom associations remain distinct from caller view identity and export authority; direct foreign retention is a separate declared word-ABI boundary, without a checked Vive body; projected wrappers expose anchorField only to a caller allowed to pack/unpack, independently of the public outer anchor; shared-read and comparison write footprints and the disjoint operand check for other supported primitives depend on complete bodies, independently of public signatures or exit masks; record pack/unpack footprints include the record and every field slot, independently of public signatures; multiple returned origins are reported as loanFromAny source names with loanFrom null, preserving the single-origin loanFrom and exact scoped-view association; pairedFrom records ordered source names with loanFrom null and loanFromAny omitted; nominal pairedRoots exposes ordered root types while pairedFields retains lexical construction visibility; null anchor does not rule out scoped dependencies; checked declaration queries identify marked word inputs under their declared names. The nominal query exposes the required slot type of a single anchor in anchorView. The public declaration query hides private float families. In the defining module, each authored family has a finiteDomains entry for its two permitted precisions. Mobile nominal and concurrent foreign contracts are declared by the owning module. Private source wrappers can expose typed endpoints while retaining their raw provider grants. A checked provider snapshot returns the public interface and its exact ordered source texts. A source-only query returns the same source identity without checking procedure bodies. Actual borrowed host declarations, including unused/empty schemas, report optional hostView:true; ordinary/resource/opaque rows remain unchanged. This checked classification preserves order, field filtering and constructible facts without granting packing or host execution. A framed module may expose a trusted C binding to direct importers with pub extern c. The declaring module owns its grant. Native batch and embedded exports can select public roots by prefix and report transitive sources, worker origins and provider declarations. Batch exports can generate matching ABI headers. | closed-values-and-opaque-resource-modules |
| [VC-013](../../surface/spec/SPEC.md#vc-013) - The selected host path must admit the values | scalar-0-subset | C-backed Rust bindings for synchronous borrows, mutable byte views and exit-specific scalar payloads; typed C named words/spans/byte views, module-authorized native assembly, binary32/64 ambient operations and single-expression contraction, and foreign leaves and checked local C packaging with per-group grants; typed floating-control admission; separate experimental nominal owning-host export with synchronous shared bytes and explicit provider obligations; additive occupancy-checked Rust Slot companions with separate typed-placement and address-observer limits; internal scalar-forwarding admission retains the existing ABI and foreign boundary; owning-host admission refuses freestanding anchored records, including word-only disposable representations; exact sparse-search provider reservation and C11-safe foreign/destructor symbols; typed C exports may have zero results and use void for an empty parameter list; hidden owning receiver qualification requires whole-graph classification and disjoint live backing; exact occupancy-mask provider reservation; projected scoped wrappers retain the owning-export refusal; paired positions retain the freestanding owning-export refusal and existing host ABI; public monomorphic Values entries borrow Rust byte or word slices for one call, may call checked helpers, including recursive ones, and return the declared scalar results for either exit in declaration order. A direct slice anchor stays outside standalone C, Rust borrowing bindings and owning-host value transport. Local C packages can repeat --inline-root before the first file and mix it with --host-prototypes. Individually granted private C leaves may move initialized owned word buffers by value or return them through staged success-only outputs. Reachable typed square root uses Core native floating-control admission and reserves its two libm names in rendered C. Concurrent trusted leaves require an explicit threadsafe or transfer contract. The generic transfer ABI stages vacant outputs and keeps the original descriptor on refusal. Joined scopes are excluded from owning-host export. A byte-view position may be used locally inside a typed C word export and cannot be returned as a freestanding host value. A granted private noescape C declaration admits shared or writable byte views and words. Each view crosses as its original pointer and byte length. Writes to a mutable range remain visible on refusal. The provider must stay within each extent, preserve read-only bytes, return without unwinding and release access without retaining the pointer. Typed C word exports may select a C11 struct carrier with status and declaration-order result words; false returns zero result words while retaining existing input-view admission and visible prior writes. Opt-in Rust bindings for typed C value roots use call-scoped Rust slices and return the same C-layout status and word fields. An export with a reachable foreign provider requires an unsafe Rust call and its declaring-module grant. The external C batch admits one consistent signature per provider and reserves every public export name against provider aliases. Banked/copied-owner C wrapper symbols reserve vive_allocation_policy; pure allocation-policy and output-publication contracts remain unchanged when unused bank frames are omitted. Concrete Rust bindings may declare typed member projections. Target-library loads and layout specialization preserve the same borrowed objects and exit payloads. Private ambient expressions add exact bits/select/math calls and private scalar call policies; explicit region arithmetic admits mixed inputs and ordered scalar or memory recurrences in a checked loop with shape-only geometry preflight and original-worker fallback; other policies, scoped compiler settings and reserved math C symbols remain. Typed positional conversions keep one consistent source kind per consecutive input index, guard integer32 word representations before conversion, and permit mixed private helper parameters. Shared Core ambient header parsing adds checked logical call notation without changing public word transport or Source resource authority. Native-call expressions may return several floating or normalized predicate results through one private aggregate. Checked floating-to-unsigned-word conversion admits exactly the finite operands with representable integer parts. Framed procedures read nominal host fields and index borrowed slices. C exports map those fields to application members, check their declared borrow ranges and track callback invalidation through checked calls. | scalar-0-only |
| [VC-014](../../surface/spec/SPEC.md#vc-014) - Structured traversal preserves access and indices | specified-candidate | admitted traversal Plan and Rust adapter; serial byte maps with copied word or borrowed read-only byte contexts, forward/reverse forms and finite layout families; Surface connector pending | pending |
| [VC-015](../../surface/spec/SPEC.md#vc-015) - Surface must justify its translation | scalar-0-subset | common graph admission and model theorems; profile trust limits. The per-step phase-erasure and receive-phase alignment theorems assume admitted payloads and a serialized capacity-one queue. | scalar-0-only |
| [VC-016](../../surface/spec/SPEC.md#vc-016) - Profiles preserve semantics | scalar-0-subset | native analyses, proved call-site workers, word tables with quoted u8 byte sequences and byte maps with synchronous read-only captures; certified scalar input preservation and distinct C scalar objects; opaque logical custody observations and finite owning-host component evidence, with native/provider trust boundaries retained; finite-prefix vacancy and checked shift-loop results; remaining-byte extent certificates on reachable reference histories, with native and placement refinement separate; remaining-byte certificates propagate measured upper bounds through copies/comparison edges, with the same source outcomes and native trust boundary; closed measured-minimum certificates for literal byte accesses discharge extent checks only; conditional foreign word-ABI return/restoration model and finite-trace hidden-receiver access model retain complete-footprint, pointer-origin and provider premises; closed compared-word upper bounds separately discharge justified store value-width tests while retaining independent address checks; closed signed-byte/halfword facts justify a representable int32 product with exact full-word reference behavior, while renderer/toolchain refinement remains separate; local comparison initialization/restoration preserves outside caller slots on ordinary returns, separately from full key-lowering and native refinement; low-word local representation and guarded read-only counted loops on speed-optimized x86-64 GCC, with scalar refusal fallback and separate per-step/schedule versus native trust boundaries; checked record movement preserves slots outside its footprint; guarded directional byte scans retain scalar propagation/refusal fallback and final byte/cursor/count results, with local memory proofs separate from native refinement; local join-retention and universal origin-coverage proofs retain slot-table premises and do not establish full checker/native refinement; origin unions add no runtime tag or host ABI; paired dependency identity and separate bounded closed-jobs/FIFO model evidence retain their assumptions and native trust boundaries, including six-byte field maps; complete checked equality spans can use Rust slice equality, with scalar execution for partial bounds and separate native trust. Borrowed Rust helpers restore parent byte views and observable word arguments on both ordinary returns. Reordered control-flow edges preserve their destinations, with compiled behavior checked separately. Whole-buffer staging selection is proved against the declared exit, with separate physical pthread/pipe provider evidence. Integer floor, midpoint and decoded-grid lemmas cover the square-root reference, with native libm agreement tested separately. Region planning tracks descriptor stability on continuing edges and effects on every observable prefix. Grouped record stores preserve borrowed windows and writes before refusal. | scalar-0-only |
| [VC-017](../../surface/spec/SPEC.md#vc-017) - Runtime roots are explicit | specified-candidate | profile-specific native/runtime/target and interpreter limits. Typed storage launches two joined pthread workers on the supported native path. Queue serialization, wakeup and correct foreign disposal are provider obligations. | pending |
| [VC-018](../../surface/spec/SPEC.md#vc-018) - Errors retain the source cause | scalar-0-subset | source-aware Core diagnostics and scalar source mappings; richer cross-layer mappings pending. The signature query reports visible calls, parameter modes, both result lists and example call forms. | scalar-0-only |
| [VC-019](../../surface/spec/SPEC.md#vc-019) - Checking is bounded and reproducible | scalar-0-subset | bounded inference, generic checks and table evaluation. Declaration queries use the whole-program check and its name scope. Core checks joined worker captures and each exit state. Running the compiler’s own declaration checks in parallel remains a scalability goal. Generic requirement inference computes a least reachable set with checked substitutions. Declaration queries expose residual duties and lexical origins. | scalar-0-only |
| [VC-020](../../surface/spec/SPEC.md#vc-020) - Both layers evolve under one contract | scalar-0-subset | paired specs, reviewed Git source inventory and executable conformance records | scalar-0-only |
| [VC-003](../../surface/spec/SPEC.md#vc-003) - Every outcome has a contract | scalar-and-stored-nominal-outcomes | checked outcome contexts; ordinary refusal propagation without implicit cleanup; owning-host no-transfer and separate worker live sets. A joined storage scope distinguishes four ordinary worker outcome combinations and retains its entire incoming state on launch refusal. A direct unwindowed call to a resolved nonempty local body with no ordinary refusal omits its unreachable refusal continuation during custody checking. Fault and byte-window preflight retain their own paths. Typed storage can explicitly discard a vacant scalar returned only on success. Checked storage producers can stage fresh success-only scalar outputs in private slots until successful return. An ordinary call may name one continuation for both outcomes. Each edge contributes its own checked state at the join. A trusted ordinary C provider can stage a fresh record of words on success. A refusal publishes none of its fields. Named alternatives carry the same checked payloads in storage and direct call matches. Borrowed cases retain the variant on both exits and lend payloads on a hit. Local, imported and foreign logical calls retain ordered results on both exits through lowering. | word-and-nominal-variant-results |
| [VC-004](../../surface/spec/SPEC.md#vc-004) - Custody survives every path | bounded-synchronous-and-view-dependent-owners | System receipts, typed-storage ownership checks and explicit nominal host disposal grants. For a whole word buffer at a foreign leaf, success changes custody and refusal preserves entry occupancy. Checked buffer contraction preserves every initialized element owner on either exit and retains the original backing on refusal. A mobile whole buffer may change worker or enter a capacity-one queue. A refused send retains its original descriptor and payload. A framed refusal handler lowers to checked branches through the active lexical handlers. | bounded-owners-and-private-typed-units |
| [VC-012](../../surface/spec/SPEC.md#vc-012) - Public contracts are closed | bounded-value-and-opaque-resource-modules | module/frame privacy, scoped field grants and eligible derived keys; opaque host bindings require their exact declaring module; raw IR has no source visibility; checked public/lexical typed declaration projections retain source names, readable fields and ordinary-exit masks; scalar-call preservation is certified from the complete checked Vive body graph; nullable nominal anchor types and scoped-formal loanFrom associations remain distinct from caller view identity and export authority; direct foreign retention is a separate declared word-ABI boundary, without a checked Vive body; projected wrappers expose anchorField only to a caller allowed to pack/unpack, independently of the public outer anchor; shared-read and comparison write footprints and the disjoint operand check for other supported primitives depend on complete bodies, independently of public signatures or exit masks; record pack/unpack footprints include the record and every field slot, independently of public signatures; multiple returned origins are reported as loanFromAny source names with loanFrom null, preserving the single-origin loanFrom and exact scoped-view association; pairedFrom records ordered source names with loanFrom null and loanFromAny omitted; nominal pairedRoots exposes ordered root types while pairedFields retains lexical construction visibility; null anchor does not rule out scoped dependencies; checked declaration queries identify marked word inputs under their declared names. The nominal query exposes the required slot type of a single anchor in anchorView. The public declaration query hides private float families. In the defining module, each authored family has a finiteDomains entry for its two permitted precisions. Mobile nominal and concurrent foreign contracts are declared by the owning module. Private source wrappers can expose typed endpoints while retaining their raw provider grants. A checked provider snapshot returns the public interface and its exact ordered source texts. A source-only query returns the same source identity without checking procedure bodies. Actual borrowed host declarations, including unused/empty schemas, report optional hostView:true; ordinary/resource/opaque rows remain unchanged. This checked classification preserves order, field filtering and constructible facts without granting packing or host execution. A framed module may expose a trusted C binding to direct importers with pub extern c. The declaring module owns its grant. Native batch and embedded exports can select public roots by prefix and report transitive sources, worker origins and provider declarations. Batch exports can generate matching ABI headers. | closed-values-and-opaque-resource-modules |
| [VC-013](../../surface/spec/SPEC.md#vc-013) - The selected host path must admit the values | scalar-0-subset | C-backed Rust bindings for synchronous borrows, mutable byte views and exit-specific scalar payloads; typed C named words/spans/byte views, module-authorized native assembly, binary32/64 ambient operations and single-expression contraction, and foreign leaves and checked local C packaging with per-group grants; typed floating-control admission; separate experimental nominal owning-host export with synchronous shared bytes and explicit provider obligations; additive occupancy-checked Rust Slot companions with separate typed-placement and address-observer limits; internal scalar-forwarding admission retains the existing ABI and foreign boundary; owning-host admission refuses freestanding anchored records, including word-only disposable representations; exact sparse-search provider reservation and C11-safe foreign/destructor symbols; typed C exports may have zero results and use void for an empty parameter list; hidden owning receiver qualification requires whole-graph classification and disjoint live backing; exact occupancy-mask provider reservation; projected scoped wrappers retain the owning-export refusal; paired positions retain the freestanding owning-export refusal and existing host ABI; public monomorphic Values entries borrow Rust byte or word slices for one call, may call checked helpers, including recursive ones, and return the declared scalar results for either exit in declaration order. A direct slice anchor stays outside standalone C, Rust borrowing bindings and owning-host value transport. Local C packages can repeat --inline-root before the first file and mix it with --host-prototypes. Individually granted private C leaves may move initialized owned word buffers by value or return them through staged success-only outputs. Reachable typed square root uses Core native floating-control admission and reserves its two libm names in rendered C. Concurrent trusted leaves require an explicit threadsafe or transfer contract. The generic transfer ABI stages vacant outputs and keeps the original descriptor on refusal. Joined scopes are excluded from owning-host export. A byte-view position may be used locally inside a typed C word export and cannot be returned as a freestanding host value. A granted private noescape C declaration admits shared or writable byte views and words. Each view crosses as its original pointer and byte length. Writes to a mutable range remain visible on refusal. The provider must stay within each extent, preserve read-only bytes, return without unwinding and release access without retaining the pointer. Typed C word exports may select a C11 struct carrier with status and declaration-order result words; false returns zero result words while retaining existing input-view admission and visible prior writes. Opt-in Rust bindings for typed C value roots use call-scoped Rust slices and return the same C-layout status and word fields. An export with a reachable foreign provider requires an unsafe Rust call and its declaring-module grant. The external C batch admits one consistent signature per provider and reserves every public export name against provider aliases. Banked/copied-owner C wrapper symbols reserve vive_allocation_policy; pure allocation-policy and output-publication contracts remain unchanged when unused bank frames are omitted. Concrete Rust bindings may declare typed member projections. Target-library loads and layout specialization preserve the same borrowed objects and exit payloads. Private ambient expressions add exact bits/select/math calls and private scalar call policies; explicit region arithmetic admits mixed inputs and ordered scalar or memory recurrences in a checked loop with shape-only geometry preflight and original-worker fallback; other policies, scoped compiler settings and reserved math C symbols remain. Typed positional conversions keep one consistent source kind per consecutive input index, guard integer32 word representations before conversion, and permit mixed private helper parameters. Shared Core ambient header parsing adds checked logical call notation without changing public word transport or Source resource authority. Native-call expressions may return several floating or normalized predicate results through one private aggregate. Checked floating-to-unsigned-word conversion admits exactly the finite operands with representable integer parts. Framed procedures read nominal host fields and index borrowed slices. C exports map those fields to application members, check their declared borrow ranges and track callback invalidation through checked calls. | scalar-0-only |
<!-- compatibility:end -->

## Running the reference tools

From `core/`, with the toolchain in `lean-toolchain`:

```sh
lake build vive nativeC
lake exe vive check examples/split-view.vive
lake exe vive check-exe examples/split-view.vive
lake exe vive run examples/split-view.vive
lake exe nativeC examples/split-view.vive > /tmp/vive-view.c
clang -std=c11 -O2 -pthread -Iruntime /tmp/vive-view.c runtime/runtime.c -o /tmp/vive-view
lake exe nativeC bind-rust spec/examples/host.vive /tmp/vive-host read_point vive_read_point
```

Use the repository's [spec checks](../../docs/spec/README.md) for the paired documents, generated HTML, source lock and selected conformance fixtures. The [source guide](../examples/README.md) and [Core design](../DESIGN.md) retain additional examples and rationale. These commands do not route Core through root `./vive`.

## Formal-model and proof boundaries

The common program theorem covers its modeled runtime under library laws. The typed-storage ownership/slot models, retained-reference/device/reactor studies, scoped traversal, native adapters and read-only host rules each retain their separate evidence. A frontend/native renderer requires its own correspondence evidence before claiming to inherit a model theorem end to end.

Core's two-counter simulations establish universality under unbounded abstract storage, with bounded-storage failures separately modeled. They do not turn finite machine words into unbounded integers. The independent `proofs/lean/` two-stack project has its own toolchain and theorem scope; it does not prove this source frontend or Surface's grammar/lowering.

Full database parity, a full Surface compiler, every platform/driver adapter and universal performance superiority are not consequences of Core admission. The [research evidence map](../../surface/FEATURES.md) records current proofs, experiments, proposed features and their limits without merging these claims.

## Interface source appendix

Standalone Lean clients import `Vive.Compiler.Program` to load and check a Core program, `Vive.Source.Module` to read its source files, or `Vive.Core.SourceScope` for procedure lookup and diagnostics. `Vive.Core.ByteRanges.Guards` contains the host overlap rows and their coverage theorem. The full byte-range model is available from `Vive.Core.ByteRanges`.

The following source inventory is generated from the review record. Its Git revision and paths identify the implementation reviewed for this edition. They do not replace behavioral conformance.

<!-- sources:start -->
| Reviewed interface source |
| --- |
| [core/lean-toolchain](../lean-toolchain) |
| [core/lakefile.toml](../lakefile.toml) |
| [core/FrontendMain.lean](../FrontendMain.lean) |
| [core/NativeMain.lean](../NativeMain.lean) |
| [core/Vive/Frontend.lean](../Vive/Frontend.lean) |
| [core/Vive/Source/Module.lean](../Vive/Source/Module.lean) |
| [core/Vive/Source/Ambient.lean](../Vive/Source/Ambient.lean) |
| [core/Vive/Source/PrivateTypes.lean](../Vive/Source/PrivateTypes.lean) |
| [core/Vive/Frontend/Frames.lean](../Vive/Frontend/Frames.lean) |
| [core/Vive/SourceSlots.lean](../Vive/SourceSlots.lean) |
| [core/Vive/FrameSyntax.lean](../Vive/FrameSyntax.lean) |
| [core/Vive/FrameCalls.lean](../Vive/FrameCalls.lean) |
| [core/Vive/SystemOps.lean](../Vive/SystemOps.lean) |
| [core/Vive/SystemBank.lean](../Vive/SystemBank.lean) |
| [core/Vive/Language.lean](../Vive/Language.lean) |
| [core/Vive/Model/Scheduler.lean](../Vive/Model/Scheduler.lean) |
| [core/Vive/Runtime/Observation.lean](../Vive/Runtime/Observation.lean) |
| [core/Vive/BufferExport.lean](../Vive/BufferExport.lean) |
| [core/Vive/Std/Manifest.lean](../Vive/Std/Manifest.lean) |
| [core/Vive/Std/Primitives.lean](../Vive/Std/Primitives.lean) |
| [core/Vive/HostView/Rust.lean](../Vive/HostView/Rust.lean) |
| [core/Vive/Core/Proofs.lean](../Vive/Core/Proofs.lean) |
| [core/Vive/Core/Optimize/EqualFields.lean](../Vive/Core/Optimize/EqualFields.lean) |
| [core/Vive/Core/EqualFieldBounds.lean](../Vive/Core/EqualFieldBounds.lean) |
| [core/Vive/ScopedTraversal.lean](../Vive/ScopedTraversal.lean) |
| [core/bench/defradb-slices/Emit.lean](../bench/defradb-slices/Emit.lean) |
| [core/Vive/Core/IR.lean](../Vive/Core/IR.lean) |
| [core/Vive/Model/Certificate.lean](../Vive/Model/Certificate.lean) |
| [core/Vive/Core/Syntax/CallResults.lean](../Vive/Core/Syntax/CallResults.lean) |
| [core/Vive/Core/ScalarInputs.lean](../Vive/Core/ScalarInputs.lean) |
| [core/Vive/Core/Aliases.lean](../Vive/Core/Aliases.lean) |
| [core/Vive/Core/Check.lean](../Vive/Core/Check.lean) |
| [core/Vive/Core/Instantiation.lean](../Vive/Core/Instantiation.lean) |
| [core/Vive/Compiler/Options.lean](../Vive/Compiler/Options.lean) |
| [core/Vive/Core/Run.lean](../Vive/Core/Run.lean) |
| [core/Vive/Core/Native.lean](../Vive/Core/Native.lean) |
| [core/Vive/Core/ByteMap.lean](../Vive/Core/ByteMap.lean) |
| [core/Vive/Core/LayoutFamilies.lean](../Vive/Core/LayoutFamilies.lean) |
| [core/Vive/Core/CByteIO.lean](../Vive/Core/CByteIO.lean) |
| [core/Vive/Core/BytePrefix.lean](../Vive/Core/BytePrefix.lean) |
| [core/Vive/Core/LiteralTable.lean](../Vive/Core/LiteralTable.lean) |
| [core/Vive/Core/WindowFacts.lean](../Vive/Core/WindowFacts.lean) |
| [core/Vive/Core/WindowTransfer.lean](../Vive/Core/WindowTransfer.lean) |
| [core/Vive/Core/WindowBounds.lean](../Vive/Core/WindowBounds.lean) |
| [core/Vive/Core/WindowReference.lean](../Vive/Core/WindowReference.lean) |
| [core/std/byte_layouts.vive](../std/byte_layouts.vive) |
| [core/std/owned-vector.md](../std/owned-vector.md) |
| [core/std/owned-collections.md](../std/owned-collections.md) |
| [core/Vive/Core/KeyLower.lean](../Vive/Core/KeyLower.lean) |
| [core/Vive/Core/KeyProcedures.lean](../Vive/Core/KeyProcedures.lean) |
| [core/Vive/Core/Keys/Kind.lean](../Vive/Core/Keys/Kind.lean) |
| [core/std/structural_keys.vive](../std/structural_keys.vive) |
| [core/runtime/allocation.h](../runtime/allocation.h) |
| [core/runtime/runtime.c](../runtime/runtime.c) |
| [core/runtime/vive_core.h](../runtime/vive_core.h) |
| [core/design/protocol-obligations/README.md](../design/protocol-obligations/README.md) |
| [core/design/protocol-obligations/Custody.lean](../design/protocol-obligations/Custody.lean) |
| [core/design/protocol-obligations/Instances.lean](../design/protocol-obligations/Instances.lean) |
| [core/Vive/Core/CLayout.lean](../Vive/Core/CLayout.lean) |
| [core/Vive/Analysis/Reachable.lean](../Vive/Analysis/Reachable.lean) |
| [core/Vive/Core/Requirements.lean](../Vive/Core/Requirements.lean) |
| [core/Vive/Core/Requirements/Predicate.lean](../Vive/Core/Requirements/Predicate.lean) |
| [core/Vive/Core/Requirements/Graph.lean](../Vive/Core/Requirements/Graph.lean) |
| [core/Vive/Core/Requirements/Sites.lean](../Vive/Core/Requirements/Sites.lean) |
| [core/Vive/Core/Requirements/Closure.lean](../Vive/Core/Requirements/Closure.lean) |
| [core/Vive/Core/Disposal.lean](../Vive/Core/Disposal.lean) |
| [core/Vive/Core/ByteRanges.lean](../Vive/Core/ByteRanges.lean) |
| [core/Vive/Core/ByteCalls.lean](../Vive/Core/ByteCalls.lean) |
| [core/Vive/Core/Foreign.lean](../Vive/Core/Foreign.lean) |
| [core/Vive/Core/IndexedBuffer.lean](../Vive/Core/IndexedBuffer.lean) |
| [core/Vive/Core/TableCheck.lean](../Vive/Core/TableCheck.lean) |
| [core/Vive/Core/Loans.lean](../Vive/Core/Loans.lean) |
| [core/std/stable_sort.vive](../std/stable_sort.vive) |
| [core/std/slice_natural_order.vive](../std/slice_natural_order.vive) |
| [core/std/slice_stable_by.vive](../std/slice_stable_by.vive) |
| [core/std/binary_heap.vive](../std/binary_heap.vive) |
| [core/std/search.vive](../std/search.vive) |
| [core/std/slice_match.vive](../std/slice_match.vive) |
| [core/std/rearrange.vive](../std/rearrange.vive) |
| [core/Vive/Core/ReferenceFacts.lean](../Vive/Core/ReferenceFacts.lean) |
| [core/Vive/Core/RangeFacts.lean](../Vive/Core/RangeFacts.lean) |
| [core/Vive/Core/RangeBounds.lean](../Vive/Core/RangeBounds.lean) |
| [core/Vive/Core/RangeReference.lean](../Vive/Core/RangeReference.lean) |
| [core/Vive/Core/WordInputs.lean](../Vive/Core/WordInputs.lean) |
| [core/design/protocol-obligations/ForkOutcomes.lean](../design/protocol-obligations/ForkOutcomes.lean) |
| [core/Vive/Core/ByteWindows.lean](../Vive/Core/ByteWindows.lean) |
| [core/Vive/Core/CallBounds.lean](../Vive/Core/CallBounds.lean) |
| [core/Vive/Core/Clamped.lean](../Vive/Core/Clamped.lean) |
| [core/Vive/Core/ConservedBounds.lean](../Vive/Core/ConservedBounds.lean) |
| [core/Vive/Core/ConservedFacts.lean](../Vive/Core/ConservedFacts.lean) |
| [core/Vive/Core/ConservedFrame.lean](../Vive/Core/ConservedFrame.lean) |
| [core/Vive/Core/ConservedReference.lean](../Vive/Core/ConservedReference.lean) |
| [core/Vive/Core/OwnerCapacity.lean](../Vive/Core/OwnerCapacity.lean) |
| [core/Vive/Core/OwnerHeaders.lean](../Vive/Core/OwnerHeaders.lean) |
| [core/Vive/Core/OwnerReturns.lean](../Vive/Core/OwnerReturns.lean) |
| [core/Vive/Core/ReferenceHistory.lean](../Vive/Core/ReferenceHistory.lean) |
| [core/Vive/Core/CursorFacts.lean](../Vive/Core/CursorFacts.lean) |
| [core/Vive/Core/CursorBounds.lean](../Vive/Core/CursorBounds.lean) |
| [core/Vive/Core/CursorReference.lean](../Vive/Core/CursorReference.lean) |
| [core/Vive/Core/CursorVacancy.lean](../Vive/Core/CursorVacancy.lean) |
| [core/Vive/Core/CursorClose.lean](../Vive/Core/CursorClose.lean) |
| [core/design/protocol-obligations/fork/JoinPlan.lean](../design/protocol-obligations/fork/JoinPlan.lean) |
| [core/std/owned_vector.vive](../std/owned_vector.vive) |
| [core/std/slice.vive](../std/slice.vive) |
| [core/std/vector_dedup_by.vive](../std/vector_dedup_by.vive) |
| [core/Vive/OwnedSlots.lean](../Vive/OwnedSlots.lean) |
| [core/std/owned_deque.vive](../std/owned_deque.vive) |
| [core/std/linked_list.vive](../std/linked_list.vive) |
| [core/std/sparse_gap.vive](../std/sparse_gap.vive) |
| [core/std/packed_bytes.vive](../std/packed_bytes.vive) |
| [core/std/owned_hash_map.vive](../std/owned_hash_map.vive) |
| [core/std/owned_hash_set.vive](../std/owned_hash_set.vive) |
| [core/Vive/Core/Compaction.lean](../Vive/Core/Compaction.lean) |
| [core/std/compaction.vive](../std/compaction.vive) |
| [core/std/dedup.vive](../std/dedup.vive) |
| [core/Vive/IEEE.lean](../Vive/IEEE.lean) |
| [core/Vive/Core/ScalarReference.lean](../Vive/Core/ScalarReference.lean) |
| [core/runtime/ieee.h](../runtime/ieee.h) |
| [core/Vive/Core/WordNarrow.lean](../Vive/Core/WordNarrow.lean) |
| [core/std/vector_into_iter.vive](../std/vector_into_iter.vive) |
| [core/HostOwnMain.lean](../HostOwnMain.lean) |
| [core/Vive/Core/HostOwned.lean](../Vive/Core/HostOwned.lean) |
| [core/Vive/Core/HostOwnedExport.lean](../Vive/Core/HostOwnedExport.lean) |
| [core/runtime/host_owned_storage.h](../runtime/host_owned_storage.h) |
| [core/tools/host_owned/render_rust.py](../tools/host_owned/render_rust.py) |
| [core/tools/host_owned/PROVIDER.md](../tools/host_owned/PROVIDER.md) |
| [core/Vive.lean](../Vive.lean) |
| [core/Vive/BitCount.lean](../Vive/BitCount.lean) |
| [core/Vive/Core/Optimize/ShiftRuns.lean](../Vive/Core/Optimize/ShiftRuns.lean) |
| [core/Vive/Core/VacantSuffix.lean](../Vive/Core/VacantSuffix.lean) |
| [core/Vive/Core/VacantSuffixProof.lean](../Vive/Core/VacantSuffixProof.lean) |
| [core/std/bit_reader.vive](../std/bit_reader.vive) |
| [core/std/deque_into_iter.vive](../std/deque_into_iter.vive) |
| [core/Vive/Core/Reference/WordEntry.lean](../Vive/Core/Reference/WordEntry.lean) |
| [core/Vive/Core/OutputPlacement.lean](../Vive/Core/OutputPlacement.lean) |
| [core/Vive/Core/Difference/Reference.lean](../Vive/Core/Difference/Reference.lean) |
| [core/Vive/Core/Declarations.lean](../Vive/Core/Declarations.lean) |
| [core/Vive/Core/Declarations/Requirements.lean](../Vive/Core/Declarations/Requirements.lean) |
| [core/Vive/Core/Declarations/Projection.lean](../Vive/Core/Declarations/Projection.lean) |
| [core/tools/declarations.lean](../tools/declarations.lean) |
| [core/Vive/Compiler/LocalExports.lean](../Vive/Compiler/LocalExports.lean) |
| [core/Vive/Core/TableRows.lean](../Vive/Core/TableRows.lean) |
| [core/Vive/Core/Difference/Plan.lean](../Vive/Core/Difference/Plan.lean) |
| [core/Vive/Core/Optimize/Compaction/Close.lean](../Vive/Core/Optimize/Compaction/Close.lean) |
| [core/Vive/Core/Optimize/Compaction/Vacancy.lean](../Vive/Core/Optimize/Compaction/Vacancy.lean) |
| [core/Vive/Core/ResultRanges.lean](../Vive/Core/ResultRanges.lean) |
| [core/Vive/Core/ScalarForwarding.lean](../Vive/Core/ScalarForwarding.lean) |
| [core/Vive/Core/ScopedRecords.lean](../Vive/Core/ScopedRecords.lean) |
| [core/std/vector_iter.vive](../std/vector_iter.vive) |
| [core/std/btree.vive](../std/btree.vive) |
| [core/std/btree_set.vive](../std/btree_set.vive) |
| [core/std/borrowed-iteration.md](../std/borrowed-iteration.md) |
| [core/design/checked-declarations.md](../design/checked-declarations.md) |
| [core/bench/btree-bounds/Bounds.lean](../bench/btree-bounds/Bounds.lean) |
| [core/bench/btree-bounds/Range.lean](../bench/btree-bounds/Range.lean) |
| [core/bench/shared-iteration/Reference.lean](../bench/shared-iteration/Reference.lean) |
| [core/bench/packed-bytes/WriteReference.lean](../bench/packed-bytes/WriteReference.lean) |
| [core/Vive/Std/Model.lean](../Vive/Std/Model.lean) |
| [core/std/bit_count.vive](../std/bit_count.vive) |
| [core/std/list_into_iter.vive](../std/list_into_iter.vive) |
| [core/std/linked-list.md](../std/linked-list.md) |
| [core/bench/slot-search/README.md](../bench/slot-search/README.md) |
| [core/bench/slot-search/Reference.lean](../bench/slot-search/Reference.lean) |
| [core/bench/slot-search/probe.vive](../bench/slot-search/probe.vive) |
| [core/bench/optimizer/fixed-byte-bounds/README.md](../bench/optimizer/fixed-byte-bounds/README.md) |
| [core/bench/optimizer/fixed-byte-bounds/Reference.lean](../bench/optimizer/fixed-byte-bounds/Reference.lean) |
| [core/bench/optimizer/fixed-byte-bounds/fields.vive](../bench/optimizer/fixed-byte-bounds/fields.vive) |
| [core/bench/linked-list/list_iterate.vive](../bench/linked-list/list_iterate.vive) |
| [core/Vive/Core/Reference/Machine.lean](../Vive/Core/Reference/Machine.lean) |
| [core/Vive/Core/ForeignWords.lean](../Vive/Core/ForeignWords.lean) |
| [core/design/typed-receivers/README.md](../design/typed-receivers/README.md) |
| [core/design/typed-receivers/WindowAccess.lean](../design/typed-receivers/WindowAccess.lean) |
| [core/bench/scalar-inputs/README.md](../bench/scalar-inputs/README.md) |
| [core/bench/scalar-inputs/foreign.vive](../bench/scalar-inputs/foreign.vive) |
| [core/bench/host-results/README.md](../bench/host-results/README.md) |
| [core/bench/host-results/Reference.lean](../bench/host-results/Reference.lean) |
| [core/bench/host-results/results.vive](../bench/host-results/results.vive) |
| [core/Vive/Core/RangeHistory.lean](../Vive/Core/RangeHistory.lean) |
| [core/Vive/Core/StoredWordPlan.lean](../Vive/Core/StoredWordPlan.lean) |
| [core/Vive/Core/StoredWordBounds.lean](../Vive/Core/StoredWordBounds.lean) |
| [core/bench/optimizer/fixed-byte-bounds/check.py](../bench/optimizer/fixed-byte-bounds/check.py) |
| [core/bench/optimizer/fixed-byte-bounds/words.vive](../bench/optimizer/fixed-byte-bounds/words.vive) |
| [core/Vive/Core/ByteLayout.lean](../Vive/Core/ByteLayout.lean) |
| [core/Vive/Core/ByteFields.lean](../Vive/Core/ByteFields.lean) |
| [core/Vive/Core/CopyBytes.lean](../Vive/Core/CopyBytes.lean) |
| [core/Vive/Core/FieldSlice.lean](../Vive/Core/FieldSlice.lean) |
| [core/Vive/Core/SignedProductArithmetic.lean](../Vive/Core/SignedProductArithmetic.lean) |
| [core/bench/scoped-records/projected.vive](../bench/scoped-records/projected.vive) |
| [core/bench/scoped-records/projected_check.py](../bench/scoped-records/projected_check.py) |
| [core/bench/slot-search/mask.vive](../bench/slot-search/mask.vive) |
| [core/bench/slot-search/MaskReference.lean](../bench/slot-search/MaskReference.lean) |
| [core/bench/slot-search/mask_check.py](../bench/slot-search/mask_check.py) |
| [core/bench/slot-search/mask_edges.c](../bench/slot-search/mask_edges.c) |
| [core/bench/slot-search/MASK.md](../bench/slot-search/MASK.md) |
| [core/bench/optimizer/word-narrow/README.md](../bench/optimizer/word-narrow/README.md) |
| [core/bench/optimizer/word-narrow/Reference.lean](../bench/optimizer/word-narrow/Reference.lean) |
| [core/bench/optimizer/word-narrow/check.py](../bench/optimizer/word-narrow/check.py) |
| [core/bench/optimizer/word-narrow/words.vive](../bench/optimizer/word-narrow/words.vive) |
| [core/std/btree.md](../std/btree.md) |
| [core/bench/btree-bounds/bounds.vive](../bench/btree-bounds/bounds.vive) |
| [core/bench/btree-bounds/range_check.py](../bench/btree-bounds/range_check.py) |
| [core/bench/btree-bounds/range_oracle.rs](../bench/btree-bounds/range_oracle.rs) |
| [core/Vive/Core/Compaction/Cursor.lean](../Vive/Core/Compaction/Cursor.lean) |
| [core/Vive/Core/Compaction/Unread.lean](../Vive/Core/Compaction/Unread.lean) |
| [core/bench/scalar-inputs/borrowed.vive](../bench/scalar-inputs/borrowed.vive) |
| [core/bench/scalar-inputs/check.py](../bench/scalar-inputs/check.py) |
| [core/bench/scalar-inputs/native.c](../bench/scalar-inputs/native.c) |
| [core/spec/examples/scalar-borrowed-write-refusal.vive](examples/scalar-borrowed-write-refusal.vive) |
| [core/Vive/Core/LowWordPlan.lean](../Vive/Core/LowWordPlan.lean) |
| [core/Vive/Core/LowWordBounds.lean](../Vive/Core/LowWordBounds.lean) |
| [core/Vive/Core/StripLoop.lean](../Vive/Core/StripLoop.lean) |
| [core/Vive/Core/StripLoopBounds.lean](../Vive/Core/StripLoopBounds.lean) |
| [core/bench/optimizer/strip-loops/README.md](../bench/optimizer/strip-loops/README.md) |
| [core/bench/optimizer/strip-loops/Reference.lean](../bench/optimizer/strip-loops/Reference.lean) |
| [core/bench/optimizer/strip-loops/check.py](../bench/optimizer/strip-loops/check.py) |
| [core/bench/optimizer/strip-loops/prefix.vive](../bench/optimizer/strip-loops/prefix.vive) |
| [core/bench/optimizer/word-narrow/accumulators.vive](../bench/optimizer/word-narrow/accumulators.vive) |
| [core/Vive/Core/Check/Arguments.lean](../Vive/Core/Check/Arguments.lean) |
| [core/Vive/Core/Check/Declarations.lean](../Vive/Core/Check/Declarations.lean) |
| [core/Vive/Core/Check/Resolve.lean](../Vive/Core/Check/Resolve.lean) |
| [core/bench/btree-into/README.md](../bench/btree-into/README.md) |
| [core/bench/btree-into/Shape.lean](../bench/btree-into/Shape.lean) |
| [core/bench/btree-into/check.py](../bench/btree-into/check.py) |
| [core/bench/btree-into/controls.cpp](../bench/btree-into/controls.cpp) |
| [core/bench/btree-into/controls.rs](../bench/btree-into/controls.rs) |
| [core/bench/btree-into/drop_order.rs](../bench/btree-into/drop_order.rs) |
| [core/bench/btree-into/host.c](../bench/btree-into/host.c) |
| [core/bench/btree-into/into.vive](../bench/btree-into/into.vive) |
| [core/bench/btree-into/map_into.vive](../bench/btree-into/map_into.vive) |
| [core/bench/btree-into/measure.py](../bench/btree-into/measure.py) |
| [core/bench/btree-into/oracle.rs](../bench/btree-into/oracle.rs) |
| [core/bench/btree-into/pending.vive](../bench/btree-into/pending.vive) |
| [core/bench/btree-into/set_into.vive](../bench/btree-into/set_into.vive) |
| [core/bench/btree-into/tagged.vive](../bench/btree-into/tagged.vive) |
| [core/bench/btree-into/workload.vive](../bench/btree-into/workload.vive) |
| [core/Vive/Model/Optimization/Constants.lean](../Vive/Model/Optimization/Constants.lean) |
| [core/tests/integration/source_forms/README.md](../tests/integration/source_forms/README.md) |
| [core/tests/integration/source_forms/word_or.py](../tests/integration/source_forms/word_or.py) |
| [core/bench/bit-reader/check_le.py](../bench/bit-reader/check_le.py) |
| [core/bench/byte-ranges/README.md](../bench/byte-ranges/README.md) |
| [core/bench/byte-ranges/Reference.lean](../bench/byte-ranges/Reference.lean) |
| [core/bench/byte-ranges/check.py](../bench/byte-ranges/check.py) |
| [core/bench/byte-ranges/host.c](../bench/byte-ranges/host.c) |
| [core/bench/byte-ranges/ranges.vive](../bench/byte-ranges/ranges.vive) |
| [core/std/README.md](../std/README.md) |
| [core/std/bit_reader_le.vive](../std/bit_reader_le.vive) |
| [core/std/byte_ranges.vive](../std/byte_ranges.vive) |
| [core/std/crc32.vive](../std/crc32.vive) |
| [core/bench/scalar-inputs/inputs.vive](../bench/scalar-inputs/inputs.vive) |
| [core/Vive/Core/ByteMoveMemory.lean](../Vive/Core/ByteMoveMemory.lean) |
| [core/Vive/Core/Optimize/ByteMoveRuns.lean](../Vive/Core/Optimize/ByteMoveRuns.lean) |
| [core/bench/byte-ranges/ScanReference.lean](../bench/byte-ranges/ScanReference.lean) |
| [core/bench/byte-ranges/scan.vive](../bench/byte-ranges/scan.vive) |
| [core/bench/byte-ranges/scan_host.c](../bench/byte-ranges/scan_host.c) |
| [core/Vive/Core/Reference/Operations.lean](../Vive/Core/Reference/Operations.lean) |
| [core/bench/btree-order/README.md](../bench/btree-order/README.md) |
| [core/bench/btree-order/check.py](../bench/btree-order/check.py) |
| [core/bench/btree-order/host.c](../bench/btree-order/host.c) |
| [core/bench/btree-order/keys.vive](../bench/btree-order/keys.vive) |
| [core/bench/btree-order/stock.rs](../bench/btree-order/stock.rs) |
| [core/bench/borrow-origins/README.md](../bench/borrow-origins/README.md) |
| [core/bench/borrow-origins/check.py](../bench/borrow-origins/check.py) |
| [core/bench/borrow-origins/choose.vive](../bench/borrow-origins/choose.vive) |
| [core/bench/borrow-origins/joins.vive](../bench/borrow-origins/joins.vive) |
| [core/bench/borrow-origins/ordered.vive](../bench/borrow-origins/ordered.vive) |
| [core/bench/borrow-origins/slices.vive](../bench/borrow-origins/slices.vive) |
| [core/bench/borrow-origins/union.rs](../bench/borrow-origins/union.rs) |
| [core/Vive/Core/Native/CSignatures.lean](../Vive/Core/Native/CSignatures.lean) |
| [core/Vive/Core/Native/HostABI.lean](../Vive/Core/Native/HostABI.lean) |
| [core/Vive/Core/Native/Target.lean](../Vive/Core/Native/Target.lean) |
| [core/std/int_float.vive](../std/int_float.vive) |
| [core/bench/ieee/signed64/bits.vive](../bench/ieee/signed64/bits.vive) |
| [core/bench/ieee/signed64/check.py](../bench/ieee/signed64/check.py) |
| [core/bench/paired-positions/README.md](../bench/paired-positions/README.md) |
| [core/bench/paired-positions/check.py](../bench/paired-positions/check.py) |
| [core/bench/paired-positions/walk.vive](../bench/paired-positions/walk.vive) |
| [core/bench/btree-set-algebra/README.md](../bench/btree-set-algebra/README.md) |
| [core/bench/btree-set-algebra/algebra.vive](../bench/btree-set-algebra/algebra.vive) |
| [core/bench/btree-set-algebra/set_algebra.vive](../bench/btree-set-algebra/set_algebra.vive) |
| [core/bench/btree-set-algebra/check.py](../bench/btree-set-algebra/check.py) |
| [core/bench/btree-set-algebra/stock.rs](../bench/btree-set-algebra/stock.rs) |
| [core/spec/examples/paired-order-refusal.vive](examples/paired-order-refusal.vive) |
| [core/Vive/Core/SourceScope.lean](../Vive/Core/SourceScope.lean) |
| [core/Vive/Core/SlotUse.lean](../Vive/Core/SlotUse.lean) |
| [core/Vive/Core/ByteRanges/Guards.lean](../Vive/Core/ByteRanges/Guards.lean) |
| [core/Vive/Core/Optimize/RepeatedStores.lean](../Vive/Core/Optimize/RepeatedStores.lean) |
| [core/Vive/Core/RepeatedStoreBounds.lean](../Vive/Core/RepeatedStoreBounds.lean) |
| [core/Audit.lean](../Audit.lean) |
| [core/Vive/System/SlotKind.lean](../Vive/System/SlotKind.lean) |
| [core/Vive/Core/IndexedFillBounds.lean](../Vive/Core/IndexedFillBounds.lean) |
| [core/Vive/C/Statement.lean](../Vive/C/Statement.lean) |
| [core/Vive/Core/Reference/Host.lean](../Vive/Core/Reference/Host.lean) |
| [core/Vive/Core/SlotUseReference.lean](../Vive/Core/SlotUseReference.lean) |
| [core/Vive/Core/Tabulate.lean](../Vive/Core/Tabulate.lean) |
| [core/Vive/Core/ValueInputs.lean](../Vive/Core/ValueInputs.lean) |
| [core/Vive/Core/WordInputs/Select.lean](../Vive/Core/WordInputs/Select.lean) |
| [core/bench/scalar-inputs/ValueBindings.lean](../bench/scalar-inputs/ValueBindings.lean) |
| [core/bench/scalar-inputs/value-bindings.vive](../bench/scalar-inputs/value-bindings.vive) |
| [core/Vive/Core/Span.lean](../Vive/Core/Span.lean) |
| [core/bench/vector-cursor-slice/View.lean](../bench/vector-cursor-slice/View.lean) |
| [core/spec/examples/compact-unread-slice.vive](examples/compact-unread-slice.vive) |
| [core/spec/examples/compact-slice-release.vive](examples/compact-slice-release.vive) |
| [core/bench/foreign/local_exports.py](../bench/foreign/local_exports.py) |
| [core/tests/integration/native_assembly/main.vive](../tests/integration/native_assembly/main.vive) |
| [core/tests/integration/native_assembly/check.py](../tests/integration/native_assembly/check.py) |
| [core/bench/scoped-records/slice-anchor/file/client.vive](../bench/scoped-records/slice-anchor/file/client.vive) |
| [core/bench/scoped-records/slice-anchor/file/file.vive](../bench/scoped-records/slice-anchor/file/file.vive) |
| [core/bench/scoped-records/slice-anchor/probe.vive](../bench/scoped-records/slice-anchor/probe.vive) |
| [core/bench/scoped-records/slice-anchor/windows.vive](../bench/scoped-records/slice-anchor/windows.vive) |
| [core/bench/slice-windows/Windows.lean](../bench/slice-windows/Windows.lean) |
| [core/bench/slice-windows/probe.vive](../bench/slice-windows/probe.vive) |
| [core/std/slice_windows.vive](../std/slice_windows.vive) |
| [core/Vive/Core/ByteRanges/AddressWord.lean](../Vive/Core/ByteRanges/AddressWord.lean) |
| [core/Vive/Core/ByteRanges/NativeWordBounds.lean](../Vive/Core/ByteRanges/NativeWordBounds.lean) |
| [core/Vive/Core/Optimize/WordUpdate.lean](../Vive/Core/Optimize/WordUpdate.lean) |
| [core/Vive/Core/WordUpdateBounds.lean](../Vive/Core/WordUpdateBounds.lean) |
| [core/Vive/IEEE/Sqrt.lean](../Vive/IEEE/Sqrt.lean) |
| [core/Vive/IEEE/SqrtBounds.lean](../Vive/IEEE/SqrtBounds.lean) |
| [core/bench/ieee/sqrt.vive](../bench/ieee/sqrt.vive) |
| [core/bench/foreign/owned-buffer/read.vive](../bench/foreign/owned-buffer/read.vive) |
| [core/bench/foreign/owned-buffer/provider.h](../bench/foreign/owned-buffer/provider.h) |
| [core/bench/foreign/owned-buffer/provider.c](../bench/foreign/owned-buffer/provider.c) |
| [core/bench/byte-windows/borrowed.vive](../bench/byte-windows/borrowed.vive) |
| [core/bench/read-span/host/calls.vive](../bench/read-span/host/calls.vive) |
| [core/std/vector_transfer.vive](../std/vector_transfer.vive) |
| [core/Vive/Core/Check/CallAccess.lean](../Vive/Core/Check/CallAccess.lean) |
| [core/Vive/Core/Check/SlotDeclarations.lean](../Vive/Core/Check/SlotDeclarations.lean) |
| [core/Vive/Core/Parallel.lean](../Vive/Core/Parallel.lean) |
| [core/Vive/Core/Optimize/Inputs.lean](../Vive/Core/Optimize/Inputs.lean) |
| [core/Vive/Core/Optimize/Workers.lean](../Vive/Core/Optimize/Workers.lean) |
| [core/Vive/Core/Optimize/RecordFields.lean](../Vive/Core/Optimize/RecordFields.lean) |
| [core/Vive/Core/Optimize/RecordFieldsProof.lean](../Vive/Core/Optimize/RecordFieldsProof.lean) |
| [core/runtime/owned_channel.c](../runtime/owned_channel.c) |
| [core/std/owned_channel.vive](../std/owned_channel.vive) |
| [core/std/buffer_session.vive](../std/buffer_session.vive) |
| [core/bench/concurrency/owned-channel/Queue.lean](../bench/concurrency/owned-channel/Queue.lean) |
| [core/bench/concurrency/owned-channel/Custody.lean](../bench/concurrency/owned-channel/Custody.lean) |
| [core/bench/concurrency/owned-channel/Reference.lean](../bench/concurrency/owned-channel/Reference.lean) |
| [core/Vive/Core/Reference/Primitive.lean](../Vive/Core/Reference/Primitive.lean) |
| [core/std/slice_range_transfer.vive](../std/slice_range_transfer.vive) |
| [core/Vive/Core/ByteLiterals.lean](../Vive/Core/ByteLiterals.lean) |
| [core/Vive/Core/Check/Effects.lean](../Vive/Core/Check/Effects.lean) |
| [core/Vive/Core/Check/SlotEffects.lean](../Vive/Core/Check/SlotEffects.lean) |
| [core/Vive/Core/Native/Instructions.lean](../Vive/Core/Native/Instructions.lean) |
| [core/Vive/Core/Native/Operands.lean](../Vive/Core/Native/Operands.lean) |
| [core/bench/byte-inputs/aliases.vive](../bench/byte-inputs/aliases.vive) |
| [core/bench/byte-inputs/host.c](../bench/byte-inputs/host.c) |
| [core/Vive/Core/WordDemand.lean](../Vive/Core/WordDemand.lean) |
| [core/Vive/Core/WordDemandBounds.lean](../Vive/Core/WordDemandBounds.lean) |
| [core/Vive/Core/Native/ForeignWorker.lean](../Vive/Core/Native/ForeignWorker.lean) |
| [core/Vive/Core/Native/Assembly.lean](../Vive/Core/Native/Assembly.lean) |
| [core/bench/foreign/readonly-view/views.vive](../bench/foreign/readonly-view/views.vive) |
| [core/bench/foreign/readonly-view/frontend.lean](../bench/foreign/readonly-view/frontend.lean) |
| [core/bench/foreign/readonly-view/native.c](../bench/foreign/readonly-view/native.c) |
| [core/bench/foreign/readonly-view/capture.c](../bench/foreign/readonly-view/capture.c) |
| [core/bench/foreign/readonly-view/check.py](../bench/foreign/readonly-view/check.py) |
| [core/bench/foreign/writable-view/writes.vive](../bench/foreign/writable-view/writes.vive) |
| [core/bench/foreign/writable-view/native.c](../bench/foreign/writable-view/native.c) |
| [core/bench/foreign/writable-view/check.py](../bench/foreign/writable-view/check.py) |
| [core/bench/mutable-records/swap.vive](../bench/mutable-records/swap.vive) |
| [core/bench/mutable-records/check_safety.py](../bench/mutable-records/check_safety.py) |
| [core/bench/mutable-records/Bounds.lean](../bench/mutable-records/Bounds.lean) |
| [core/spec/examples/mutable-position-call-bypass.vive](examples/mutable-position-call-bypass.vive) |
| [core/std/record_span.vive](../std/record_span.vive) |
| [core/bench/mutable-records/borrowed.vive](../bench/mutable-records/borrowed.vive) |
| [core/spec/examples/mutable-position-pair.vive](examples/mutable-position-pair.vive) |
| [core/spec/examples/storage-copy-from-slice.vive](examples/storage-copy-from-slice.vive) |
| [core/spec/examples/storage-copy-from-alias.vive](examples/storage-copy-from-alias.vive) |
| [core/bench/typed-slice-loans/lexical/swaps.vive](../bench/typed-slice-loans/lexical/swaps.vive) |
| [core/bench/typed-slice-loans/lexical/shared_swap.vive](../bench/typed-slice-loans/lexical/shared_swap.vive) |
| [core/Vive/Core/Check/BufferOps.lean](../Vive/Core/Check/BufferOps.lean) |
| [core/Vive/Core/IR/Declarations.lean](../Vive/Core/IR/Declarations.lean) |
| [core/Vive/Core/IR/Assembly.lean](../Vive/Core/IR/Assembly.lean) |
| [core/Vive/Core/Result.lean](../Vive/Core/Result.lean) |
| [core/Vive/Core/IR/Program.lean](../Vive/Core/IR/Program.lean) |
| [core/Vive/Core/IR/Operation.lean](../Vive/Core/IR/Operation.lean) |
| [core/Vive/Core/IR/Operands.lean](../Vive/Core/IR/Operands.lean) |
| [core/Vive/Core/SSA/Arguments.lean](../Vive/Core/SSA/Arguments.lean) |
| [core/Vive/Core/SSA/Build.lean](../Vive/Core/SSA/Build.lean) |
| [core/Vive/Core/SSA/Coalescing.lean](../Vive/Core/SSA/Coalescing.lean) |
| [core/Vive/Core/SSA/Correctness.lean](../Vive/Core/SSA/Correctness.lean) |
| [core/Vive/Core/SSA/Dependencies.lean](../Vive/Core/SSA/Dependencies.lean) |
| [core/Vive/Core/SSA/IR.lean](../Vive/Core/SSA/IR.lean) |
| [core/Vive/Core/SSA/Print.lean](../Vive/Core/SSA/Print.lean) |
| [core/Vive/Core/SSA/Substitution.lean](../Vive/Core/SSA/Substitution.lean) |
| [core/Vive/Core/ExclusiveSlices.lean](../Vive/Core/ExclusiveSlices.lean) |
| [core/Vive/Core/ExclusiveSliceBounds.lean](../Vive/Core/ExclusiveSliceBounds.lean) |
| [core/std/mutable_slice.vive](../std/mutable_slice.vive) |
| [core/spec/examples/storage-mutable-child-swap.vive](examples/storage-mutable-child-swap.vive) |
| [core/Vive/Core/FieldProjection.lean](../Vive/Core/FieldProjection.lean) |
| [core/spec/examples/scalar-field-owner.vive](examples/scalar-field-owner.vive) |
| [core/spec/examples/scalar-field-snapshot.vive](examples/scalar-field-snapshot.vive) |
| [core/spec/examples/scalar-field-private.vive](examples/scalar-field-private.vive) |
| [core/spec/examples/scalar-field-extent-clash.vive](examples/scalar-field-extent-clash.vive) |
| [core/spec/examples/storage-reverse-range.vive](examples/storage-reverse-range.vive) |
| [core/spec/examples/storage-reverse-shared.vive](examples/storage-reverse-shared.vive) |
| [core/bench/typed-slice-loans/lexical/borrowed_reverse.vive](../bench/typed-slice-loans/lexical/borrowed_reverse.vive) |
| [core/bench/typed-slice-loans/lexical/check_ranges.py](../bench/typed-slice-loans/lexical/check_ranges.py) |
| [core/bench/typed-slice-loans/lexical/RangeFrames.lean](../bench/typed-slice-loans/lexical/RangeFrames.lean) |
| [core/bench/typed-slice-loans/lexical/range_frames.c](../bench/typed-slice-loans/lexical/range_frames.c) |
| [core/bench/typed-slice-loans/lexical/range_frames.rs](../bench/typed-slice-loans/lexical/range_frames.rs) |
| [core/bench/typed-slice-loans/lexical/range_frames.vive.in](../bench/typed-slice-loans/lexical/range_frames.vive.in) |
| [core/Vive/Core/TypeBindings.lean](../Vive/Core/TypeBindings.lean) |
| [core/Vive/Core/TypeGrowth.lean](../Vive/Core/TypeGrowth.lean) |
| [core/bench/owned-vector/recursive.vive](../bench/owned-vector/recursive.vive) |
| [core/spec/examples/recursive-stored-record.vive](examples/recursive-stored-record.vive) |
| [core/spec/examples/recursive-expanding-record.vive](examples/recursive-expanding-record.vive) |
| [core/Vive/Core/CLayout/Types.lean](../Vive/Core/CLayout/Types.lean) |
| [core/Vive/Core/CLayout/Recursive.lean](../Vive/Core/CLayout/Recursive.lean) |
| [core/bench/owned-vector/recursive_driver.c](../bench/owned-vector/recursive_driver.c) |
| [core/Vive/Core/Methods.lean](../Vive/Core/Methods.lean) |
| [core/Vive/Core/CallEffects.lean](../Vive/Core/CallEffects.lean) |
| [core/std/slice_order_by.vive](../std/slice_order_by.vive) |
| [core/bench/static-methods/order.vive](../bench/static-methods/order.vive) |
| [core/bench/static-methods/callbacks.vive](../bench/static-methods/callbacks.vive) |
| [core/bench/static-methods/conditional-duties.json](../bench/static-methods/conditional-duties.json) |
| [core/bench/static-methods/effects.vive](../bench/static-methods/effects.vive) |
| [core/bench/static-methods/table.vive](../bench/static-methods/table.vive) |
| [core/std/ordering.vive](../std/ordering.vive) |
| [core/bench/static-methods/ordering.vive](../bench/static-methods/ordering.vive) |
| [core/spec/examples/storage-mutable-child-view.vive](examples/storage-mutable-child-view.vive) |
| [core/bench/slice-bound-sort/rejected/live-view.vive](../bench/slice-bound-sort/rejected/live-view.vive) |
| [core/spec/examples/storage-live-sibling-view.vive](examples/storage-live-sibling-view.vive) |
| [core/bench/slice-bound-sort/rejected/escape-view.vive](../bench/slice-bound-sort/rejected/escape-view.vive) |
| [core/std/slice_child_order.vive](../std/slice_child_order.vive) |
| [core/Vive/Core/ScalarInputs/Preservation.lean](../Vive/Core/ScalarInputs/Preservation.lean) |
| [core/spec/examples/storage-nested-split.vive](examples/storage-nested-split.vive) |
| [core/spec/examples/storage-nested-live-view.vive](examples/storage-nested-live-view.vive) |
| [core/bench/typed-slice-loans/lexical/nested_alias.vive](../bench/typed-slice-loans/lexical/nested_alias.vive) |
| [core/std/slice_rotate.vive](../std/slice_rotate.vive) |
| [core/bench/typed-slice-loans/lexical/end_exchanges.vive](../bench/typed-slice-loans/lexical/end_exchanges.vive) |
| [core/Vive/Core/Native/Region/Emit.lean](../Vive/Core/Native/Region/Emit.lean) |
| [core/Vive/Core/Native/WorkerBody.lean](../Vive/Core/Native/WorkerBody.lean) |
| [core/Vive/Core/Native/WorkerPrototype.lean](../Vive/Core/Native/WorkerPrototype.lean) |
| [core/std/slice_edit.vive](../std/slice_edit.vive) |
| [core/spec/examples/storage-resident-edit.vive](examples/storage-resident-edit.vive) |
| [core/bench/slice-edit/rejected/discard.vive](../bench/slice-edit/rejected/discard.vive) |
| [core/bench/slice-edit/rejected/outside.vive](../bench/slice-edit/rejected/outside.vive) |
| [core/bench/slice-edit/rejected/shared.vive](../bench/slice-edit/rejected/shared.vive) |
| [core/bench/slice-edit/rejected/foreign.vive](../bench/slice-edit/rejected/foreign.vive) |
| [core/bench/slice-edit/Fault.lean](../bench/slice-edit/Fault.lean) |
| [core/bench/slice-edit/exception.vive](../bench/slice-edit/exception.vive) |
| [core/bench/slice-edit/exception_host.c](../bench/slice-edit/exception_host.c) |
| [core/bench/slice-edit/owners.vive](../bench/slice-edit/owners.vive) |
| [core/bench/slice-edit/check.py](../bench/slice-edit/check.py) |
| [core/Vive/Core/IR/ResidentCall.lean](../Vive/Core/IR/ResidentCall.lean) |
| [core/std/slice_chunks_mut.vive](../std/slice_chunks_mut.vive) |
| [core/bench/slice-chunks/mutable/binding.vive](../bench/slice-chunks/mutable/binding.vive) |
| [core/bench/slice-chunks/mutable/left.vive](../bench/slice-chunks/mutable/left.vive) |
| [core/bench/slice-chunks/mutable/right.vive](../bench/slice-chunks/mutable/right.vive) |
| [core/bench/slice-chunks/mutable/pair-binding.vive](../bench/slice-chunks/mutable/pair-binding.vive) |
| [core/Vive/Core/Check/SparseOps.lean](../Vive/Core/Check/SparseOps.lean) |
| [core/spec/examples/storage-chunk-resident-edit.vive](examples/storage-chunk-resident-edit.vive) |
| [core/Vive/Core/Check/ChildLoans.lean](../Vive/Core/Check/ChildLoans.lean) |
| [core/Vive/Core/KeyLower/Concrete.lean](../Vive/Core/KeyLower/Concrete.lean) |
| [core/bench/slice-edit/sibling.vive](../bench/slice-edit/sibling.vive) |
| [core/bench/slice-edit/check_sibling_views.py](../bench/slice-edit/check_sibling_views.py) |
| [core/bench/slice-edit/ChildClaims.lean](../bench/slice-edit/ChildClaims.lean) |
| [core/Vive/Core/KeyLower/Clone.lean](../Vive/Core/KeyLower/Clone.lean) |
| [core/bench/word-division/divide.vive](../bench/word-division/divide.vive) |
| [core/bench/word-division/check.py](../bench/word-division/check.py) |
| [core/std/deque_iter_mut.vive](../std/deque_iter_mut.vive) |
| [core/std/deque_mut_slices.vive](../std/deque_mut_slices.vive) |
| [core/std/hash_policy.vive](../std/hash_policy.vive) |
| [core/std/slice_chunk_by_mut.vive](../std/slice_chunk_by_mut.vive) |
| [core/std/slice_clone.vive](../std/slice_clone.vive) |
| [core/std/slice_clone_by.vive](../std/slice_clone_by.vive) |
| [core/std/slice_split_mut.vive](../std/slice_split_mut.vive) |
| [core/std/slice_take_mut.vive](../std/slice_take_mut.vive) |
| [core/std/vector_splice.vive](../std/vector_splice.vive) |
| [core/std/slice_disjoint_mut.vive](../std/slice_disjoint_mut.vive) |
| [core/bench/slice-disjoint/Bounds.lean](../bench/slice-disjoint/Bounds.lean) |
| [core/std/slice_chunk_rows.vive](../std/slice_chunk_rows.vive) |
| [core/std/fixed_rows.vive](../std/fixed_rows.vive) |
| [core/std/byte_vector.vive](../std/byte_vector.vive) |
| [core/std/utf8.vive](../std/utf8.vive) |
| [core/std/utf16.vive](../std/utf16.vive) |
| [core/std/utf16_unit.vive](../std/utf16_unit.vive) |
| [core/std/utf8_ascii.vive](../std/utf8_ascii.vive) |
| [core/std/utf8_view.vive](../std/utf8_view.vive) |
| [core/bench/utf8-owned-bytes/PackedUtf8.lean](../bench/utf8-owned-bytes/PackedUtf8.lean) |
| [core/std/utf8_scalar.vive](../std/utf8_scalar.vive) |
| [core/bench/utf8-mutate/PackedCopy.lean](../bench/utf8-mutate/PackedCopy.lean) |
| [core/bench/utf8-mutate/word_equal.vive](../bench/utf8-mutate/word_equal.vive) |
| [core/bench/utf8-mutate/word-equal-float.vive](../bench/utf8-mutate/word-equal-float.vive) |
| [core/bench/utf8-mutate/word-equal-loan.vive](../bench/utf8-mutate/word-equal-loan.vive) |
| [core/bench/utf8-mutate/WordEqual.lean](../bench/utf8-mutate/WordEqual.lean) |
| [core/bench/utf8-mutate/literal.vive](../bench/utf8-mutate/literal.vive) |
| [core/bench/utf8-mutate/split.vive](../bench/utf8-mutate/split.vive) |
| [core/bench/utf8-mutate/literal-wrong-owner.vive](../bench/utf8-mutate/literal-wrong-owner.vive) |
| [core/Vive/Core/Check/Flow.lean](../Vive/Core/Check/Flow.lean) |
| [core/Vive/Core/Check/Operands.lean](../Vive/Core/Check/Operands.lean) |
| [core/Vive/Core/Native/RecordValidation.lean](../Vive/Core/Native/RecordValidation.lean) |
| [core/Vive/Core/Optimize/RecordReplay.lean](../Vive/Core/Optimize/RecordReplay.lean) |
| [core/Vive/Core/Optimize/RecordValidation.lean](../Vive/Core/Optimize/RecordValidation.lean) |
| [core/Vive/Core/Optimize/TerminalWords.lean](../Vive/Core/Optimize/TerminalWords.lean) |
| [core/Vive/Core/RecordAddressBounds.lean](../Vive/Core/RecordAddressBounds.lean) |
| [core/Vive/Core/RecordValidationBounds.lean](../Vive/Core/RecordValidationBounds.lean) |
| [core/Vive/Core/RecordReplayBounds.lean](../Vive/Core/RecordReplayBounds.lean) |
| [core/bench/concurrency/joined-bytes/fill.vive](../bench/concurrency/joined-bytes/fill.vive) |
| [core/bench/optimizer/byte-equality/cases.vive](../bench/optimizer/byte-equality/cases.vive) |
| [core/Vive/ControlFlow/LoopEntry.lean](../Vive/ControlFlow/LoopEntry.lean) |
| [core/std/word_byte_window.vive](../std/word_byte_window.vive) |
| [core/std/word_byte_search.vive](../std/word_byte_search.vive) |
| [core/std/utf8_search.vive](../std/utf8_search.vive) |
| [core/spec/examples/packed-word-window.vive](examples/packed-word-window.vive) |
| [core/bench/utf8-mutate/WordWindow.lean](../bench/utf8-mutate/WordWindow.lean) |
| [core/bench/utf8-mutate/LiteralSearch.lean](../bench/utf8-mutate/LiteralSearch.lean) |
| [core/bench/utf8-mutate/window-wrong-view.vive](../bench/utf8-mutate/window-wrong-view.vive) |
| [core/bench/utf8-mutate/window-live-root.vive](../bench/utf8-mutate/window-live-root.vive) |
| [core/bench/utf8-mutate/search-wrong-owner.vive](../bench/utf8-mutate/search-wrong-owner.vive) |
| [core/bench/utf8-mutate/word_window.vive](../bench/utf8-mutate/word_window.vive) |
| [core/bench/utf8-mutate/word_find.vive](../bench/utf8-mutate/word_find.vive) |
| [core/bench/utf8-mutate/search_case.vive](../bench/utf8-mutate/search_case.vive) |
| [core/bench/utf8-mutate/view_fixture.vive](../bench/utf8-mutate/view_fixture.vive) |
| [core/bench/utf8-mutate/window_fixture.vive](../bench/utf8-mutate/window_fixture.vive) |
| [core/std/utf8_matches.vive](../std/utf8_matches.vive) |
| [core/bench/utf8-mutate/matches_case.vive](../bench/utf8-mutate/matches_case.vive) |
| [core/bench/utf8-mutate/matches.rs](../bench/utf8-mutate/matches.rs) |
| [core/bench/utf8-mutate/check_matches.py](../bench/utf8-mutate/check_matches.py) |
| [core/spec/examples/utf8-match-outlives-pattern.vive](examples/utf8-match-outlives-pattern.vive) |
| [core/bench/utf8-mutate/matches-wrong-owner.vive](../bench/utf8-mutate/matches-wrong-owner.vive) |
| [core/bench/utf8-mutate/matches-reversed-roots.vive](../bench/utf8-mutate/matches-reversed-roots.vive) |
| [core/bench/utf8-mutate/matches-live-pattern.vive](../bench/utf8-mutate/matches-live-pattern.vive) |
| [core/Vive/Core/Optimize/BytePredicates.lean](../Vive/Core/Optimize/BytePredicates.lean) |
| [core/Vive/Core/ExclusiveSlices/Lines.lean](../Vive/Core/ExclusiveSlices/Lines.lean) |
| [core/bench/concurrency/joined-scalar-views/vector.vive](../bench/concurrency/joined-scalar-views/vector.vive) |
| [core/Vive/Core/Native/Scalar.lean](../Vive/Core/Native/Scalar.lean) |
| [core/tests/integration/ambient_f32/operations.vive](../tests/integration/ambient_f32/operations.vive) |
| [core/tests/integration/ambient_f32/probe.c](../tests/integration/ambient_f32/probe.c) |
| [core/tests/integration/ambient_f32/check.py](../tests/integration/ambient_f32/check.py) |
| [core/std/ambient_f32.vive](../std/ambient_f32.vive) |
| [core/std/utf8_split.vive](../std/utf8_split.vive) |
| [core/bench/utf8-mutate/split_iter.rs](../bench/utf8-mutate/split_iter.rs) |
| [core/bench/utf8-mutate/split_iter_case.vive](../bench/utf8-mutate/split_iter_case.vive) |
| [core/bench/utf8-mutate/check_split_iter.py](../bench/utf8-mutate/check_split_iter.py) |
| [core/spec/examples/utf8-split-outlives-pattern.vive](examples/utf8-split-outlives-pattern.vive) |
| [core/bench/utf8-mutate/split-iter-wrong-owner.vive](../bench/utf8-mutate/split-iter-wrong-owner.vive) |
| [core/bench/utf8-mutate/split-limit-live-pattern.vive](../bench/utf8-mutate/split-limit-live-pattern.vive) |
| [core/Vive/Core/Native/CallOperands.lean](../Vive/Core/Native/CallOperands.lean) |
| [core/bench/concurrency/mobile-buffer/admission.py](../bench/concurrency/mobile-buffer/admission.py) |
| [core/bench/concurrency/mobile-buffer/Axioms.lean](../bench/concurrency/mobile-buffer/Axioms.lean) |
| [core/bench/utf8-mutate/ShortPattern.lean](../bench/utf8-mutate/ShortPattern.lean) |
| [core/bench/byte-map/Continuation.lean](../bench/byte-map/Continuation.lean) |
| [core/bench/byte-map/SwapPair.lean](../bench/byte-map/SwapPair.lean) |
| [core/bench/byte-map/continuation.vive](../bench/byte-map/continuation.vive) |
| [core/Vive/Core/Optimize/ReadWindows.lean](../Vive/Core/Optimize/ReadWindows.lean) |
| [core/Vive/Core/ScalarInputs/Forwarding.lean](../Vive/Core/ScalarInputs/Forwarding.lean) |
| [core/Vive/Core/ScalarInputs/Plan.lean](../Vive/Core/ScalarInputs/Plan.lean) |
| [core/Vive/Core/Native/Emitter.lean](../Vive/Core/Native/Emitter.lean) |
| [core/Vive/Core/Native/Module.lean](../Vive/Core/Native/Module.lean) |
| [core/bench/byte-map/host.c](../bench/byte-map/host.c) |
| [core/bench/byte-map/native.py](../bench/byte-map/native.py) |
| [core/bench/utf8-mutate/ascii_region.vive](../bench/utf8-mutate/ascii_region.vive) |
| [core/bench/utf8-mutate/ascii_regions.rs](../bench/utf8-mutate/ascii_regions.rs) |
| [core/bench/utf8-mutate/ascii_words.rs](../bench/utf8-mutate/ascii_words.rs) |
| [core/bench/utf8-mutate/ascii_words.vive](../bench/utf8-mutate/ascii_words.vive) |
| [core/bench/utf8-mutate/check_ascii_words.py](../bench/utf8-mutate/check_ascii_words.py) |
| [core/bench/utf8-mutate/profile_ascii.py](../bench/utf8-mutate/profile_ascii.py) |
| [core/spec/examples/utf8-ascii-whitespace.vive](examples/utf8-ascii-whitespace.vive) |
| [core/bench/utf8-mutate/ascii-words-wrong-owner.vive](../bench/utf8-mutate/ascii-words-wrong-owner.vive) |
| [core/bench/host-results/check.py](../bench/host-results/check.py) |
| [core/bench/host-results/host.c](../bench/host-results/host.c) |
| [core/spec/examples/ordered-iterator-clone.vive](examples/ordered-iterator-clone.vive) |
| [core/bench/btree-iteration/Reference.lean](../bench/btree-iteration/Reference.lean) |
| [core/bench/btree-iteration/caller.c](../bench/btree-iteration/caller.c) |
| [core/bench/btree-iteration/check.py](../bench/btree-iteration/check.py) |
| [core/bench/btree-iteration/cost.rs](../bench/btree-iteration/cost.rs) |
| [core/bench/btree-iteration/map.vive](../bench/btree-iteration/map.vive) |
| [core/bench/btree-iteration/set.vive](../bench/btree-iteration/set.vive) |
| [core/bench/btree-iteration/stock.rs](../bench/btree-iteration/stock.rs) |
| [core/bench/btree-iteration/trace.h](../bench/btree-iteration/trace.h) |
| [core/bench/btree-iteration/trace.rs](../bench/btree-iteration/trace.rs) |
| [core/bench/btree-iteration/profile.py](../bench/btree-iteration/profile.py) |
| [core/bench/btree-iteration/incompatible-owner.vive](../bench/btree-iteration/incompatible-owner.vive) |
| [core/bench/btree-iteration/README.md](../bench/btree-iteration/README.md) |
| [core/Vive/Core/FiniteWorker/Captures.lean](../Vive/Core/FiniteWorker/Captures.lean) |
| [core/bench/owned-octets/Collections.lean](../bench/owned-octets/Collections.lean) |
| [core/bench/owned-octets/README.md](../bench/owned-octets/README.md) |
| [core/bench/owned-octets/Reference.lean](../bench/owned-octets/Reference.lean) |
| [core/bench/owned-octets/caller.c](../bench/owned-octets/caller.c) |
| [core/bench/owned-octets/check.py](../bench/owned-octets/check.py) |
| [core/bench/owned-octets/check_collections.py](../bench/owned-octets/check_collections.py) |
| [core/bench/owned-octets/collection_history.rs](../bench/owned-octets/collection_history.rs) |
| [core/bench/owned-octets/collection_region.c](../bench/owned-octets/collection_region.c) |
| [core/bench/owned-octets/collection_regions.rs](../bench/owned-octets/collection_regions.rs) |
| [core/bench/owned-octets/collections.c](../bench/owned-octets/collections.c) |
| [core/bench/owned-octets/collections.rs](../bench/owned-octets/collections.rs) |
| [core/bench/owned-octets/collections.vive](../bench/owned-octets/collections.vive) |
| [core/bench/owned-octets/empty-owner.vive](../bench/owned-octets/empty-owner.vive) |
| [core/bench/owned-octets/measure.vive](../bench/owned-octets/measure.vive) |
| [core/bench/owned-octets/observer.h](../bench/owned-octets/observer.h) |
| [core/bench/owned-octets/oracle.rs](../bench/owned-octets/oracle.rs) |
| [core/bench/owned-octets/profile_append.py](../bench/owned-octets/profile_append.py) |
| [core/bench/owned-octets/profile_collections.py](../bench/owned-octets/profile_collections.py) |
| [core/bench/owned-octets/text.vive](../bench/owned-octets/text.vive) |
| [core/bench/owned-octets/word-is-not-u8.vive](../bench/owned-octets/word-is-not-u8.vive) |
| [core/spec/examples/owned-octet-cell.vive](examples/owned-octet-cell.vive) |
| [core/bench/owned-octets/joined-ref.vive](../bench/owned-octets/joined-ref.vive) |
| [core/bench/owned-octets/joined-slice.vive](../bench/owned-octets/joined-slice.vive) |
| [core/spec/examples/utf8-owned-octets.vive](examples/utf8-owned-octets.vive) |
| [core/bench/owned-octets/real_string.vive](../bench/owned-octets/real_string.vive) |
| [core/bench/owned-octets/empty-string-owner.vive](../bench/owned-octets/empty-string-owner.vive) |
| [core/bench/owned-octets/view_fixture.vive](../bench/owned-octets/view_fixture.vive) |
| [core/bench/owned-octets/FieldReference.lean](../bench/owned-octets/FieldReference.lean) |
| [core/bench/owned-octets/check_fields.py](../bench/owned-octets/check_fields.py) |
| [core/bench/owned-octets/field.c](../bench/owned-octets/field.c) |
| [core/bench/owned-octets/field.vive](../bench/owned-octets/field.vive) |
| [core/bench/owned-octets/fields.rs](../bench/owned-octets/fields.rs) |
| [core/bench/owned-octets/word-slice-field.vive](../bench/owned-octets/word-slice-field.vive) |
| [core/bench/owned-octets/seek.vive](../bench/owned-octets/seek.vive) |
| [core/bench/owned-octets/seek.rs](../bench/owned-octets/seek.rs) |
| [core/bench/owned-octets/non-octet-search.vive](../bench/owned-octets/non-octet-search.vive) |
| [core/bench/owned-octets/word-needle.vive](../bench/owned-octets/word-needle.vive) |
| [core/spec/examples/utf8-octet-search.vive](examples/utf8-octet-search.vive) |
| [core/Vive/Core/Disposal/Unwind.lean](../Vive/Core/Disposal/Unwind.lean) |
| [core/Vive/Core/WrittenSlots.lean](../Vive/Core/WrittenSlots.lean) |
| [core/Vive/Core/Reference/ReleaseProof.lean](../Vive/Core/Reference/ReleaseProof.lean) |
| [core/bench/utf8-mutate/lines.vive](../bench/utf8-mutate/lines.vive) |
| [core/bench/utf8-mutate/lines.rs](../bench/utf8-mutate/lines.rs) |
| [core/bench/utf8-mutate/check_lines.py](../bench/utf8-mutate/check_lines.py) |
| [core/bench/utf8-mutate/lines-wrong-owner.vive](../bench/utf8-mutate/lines-wrong-owner.vive) |
| [core/spec/examples/utf8-lines.vive](examples/utf8-lines.vive) |
| [core/bench/heap-storage/iterator.rs](../bench/heap-storage/iterator.rs) |
| [core/bench/heap-storage/check_iterator.py](../bench/heap-storage/check_iterator.py) |
| [core/bench/heap-storage/iterator-owner.vive](../bench/heap-storage/iterator-owner.vive) |
| [core/bench/heap-storage/profile_iterator.py](../bench/heap-storage/profile_iterator.py) |
| [core/bench/heap-storage/iterator_cost.c](../bench/heap-storage/iterator_cost.c) |
| [core/spec/examples/shared-heap-resident.vive](examples/shared-heap-resident.vive) |
| [core/Vive/Core/Native/RustBindings.lean](../Vive/Core/Native/RustBindings.lean) |
| [core/bench/host-results/host.rs](../bench/host-results/host.rs) |
| [core/Vive/Core/Disposal/ResourcePath.lean](../Vive/Core/Disposal/ResourcePath.lean) |
| [core/bench/resource/escaping-choice/Nested.lean](../bench/resource/escaping-choice/Nested.lean) |
| [core/bench/declarations/check.py](../bench/declarations/check.py) |
| [core/bench/utf8-mutate/unicode_space.vive](../bench/utf8-mutate/unicode_space.vive) |
| [core/bench/utf8-mutate/unicode_space.rs](../bench/utf8-mutate/unicode_space.rs) |
| [core/bench/utf8-mutate/check_unicode_space.py](../bench/utf8-mutate/check_unicode_space.py) |
| [core/bench/utf8-mutate/check_unicode_domain.py](../bench/utf8-mutate/check_unicode_domain.py) |
| [core/bench/utf8-mutate/unicode_domain.c](../bench/utf8-mutate/unicode_domain.c) |
| [core/bench/utf8-mutate/unicode-space-wrong-owner.vive](../bench/utf8-mutate/unicode-space-wrong-owner.vive) |
| [core/spec/examples/unicode-whitespace.vive](examples/unicode-whitespace.vive) |
| [core/bench/linked-list/clear.vive](../bench/linked-list/clear.vive) |
| [core/bench/linked-list/clear.rs](../bench/linked-list/clear.rs) |
| [core/bench/linked-list/clear-mandatory.vive](../bench/linked-list/clear-mandatory.vive) |
| [core/bench/linked-list/check_clear.py](../bench/linked-list/check_clear.py) |
| [core/bench/linked-list/clear_cost.vive](../bench/linked-list/clear_cost.vive) |
| [core/bench/linked-list/clear_cost.rs](../bench/linked-list/clear_cost.rs) |
| [core/bench/linked-list/profile_clear.py](../bench/linked-list/profile_clear.py) |
| [core/bench/linked-list/payload.vive](../bench/linked-list/payload.vive) |
| [core/bench/hash-storage/words.vive.in](../bench/hash-storage/words.vive.in) |
| [core/bench/hash-storage/client.py](../bench/hash-storage/client.py) |
| [core/bench/hash-storage/stock.rs](../bench/hash-storage/stock.rs) |
| [core/bench/hash-storage/check.py](../bench/hash-storage/check.py) |
| [core/bench/hash-storage/audit.c](../bench/hash-storage/audit.c) |
| [core/bench/owned-vector/owner_trace.h](../bench/owned-vector/owner_trace.h) |
| [core/bench/utf8-owned-bytes/meter.c](../bench/utf8-owned-bytes/meter.c) |
| [core/bench/btree-iteration/word_map.vive](../bench/btree-iteration/word_map.vive) |
| [core/bench/btree-iteration/projection.vive.in](../bench/btree-iteration/projection.vive.in) |
| [core/bench/btree-iteration/projected-key.vive](../bench/btree-iteration/projected-key.vive) |
| [core/bench/btree-iteration/projected-wrong-kind.vive](../bench/btree-iteration/projected-wrong-kind.vive) |
| [core/bench/btree-iteration/projected-wrong-owner.vive](../bench/btree-iteration/projected-wrong-owner.vive) |
| [core/bench/btree-iteration/wrong-owner-pack.vive](../bench/btree-iteration/wrong-owner-pack.vive) |
| [core/bench/btree-iteration/wrong-owner-unpack.vive](../bench/btree-iteration/wrong-owner-unpack.vive) |
| [core/spec/examples/same-owner-adapter.vive](examples/same-owner-adapter.vive) |
| [core/spec/examples/projected-owned-value.vive](examples/projected-owned-value.vive) |
| [core/Vive/Core/IndexedBuffer/Operations.lean](../Vive/Core/IndexedBuffer/Operations.lean) |
| [core/Vive/Core/Parallel/Site.lean](../Vive/Core/Parallel/Site.lean) |
| [core/Vive/Core/WordNarrow/Shift.lean](../Vive/Core/WordNarrow/Shift.lean) |
| [core/Vive/Core/Disposal/Specialization.lean](../Vive/Core/Disposal/Specialization.lean) |
| [core/Vive/Core/Disposal/CallHistory.lean](../Vive/Core/Disposal/CallHistory.lean) |
| [core/Vive/Core/Foreign/SlotEffects.lean](../Vive/Core/Foreign/SlotEffects.lean) |
| [core/Vive/Core/Foreign/Parameters.lean](../Vive/Core/Foreign/Parameters.lean) |
| [core/Vive/Core/Optimize/GuardedStrides.lean](../Vive/Core/Optimize/GuardedStrides.lean) |
| [core/Vive/Core/StridePairBounds.lean](../Vive/Core/StridePairBounds.lean) |
| [core/Vive/Core/StridePhaseBounds.lean](../Vive/Core/StridePhaseBounds.lean) |
| [core/Vive/Core/AdmissionInstances.lean](../Vive/Core/AdmissionInstances.lean) |
| [core/Vive/Core/Disposal/Admission.lean](../Vive/Core/Disposal/Admission.lean) |
| [core/Vive/Core/Disposal/SourceAdmission.lean](../Vive/Core/Disposal/SourceAdmission.lean) |
| [core/bench/static-methods/check.py](../bench/static-methods/check.py) |
| [core/bench/static-methods/nested-disposal.vive](../bench/static-methods/nested-disposal.vive) |
| [core/Vive/Core/Disposal/Issued.lean](../Vive/Core/Disposal/Issued.lean) |
| [core/bench/static-methods/Aliases.lean](../bench/static-methods/Aliases.lean) |
| [core/Vive/Core/Check/Elaboration.lean](../Vive/Core/Check/Elaboration.lean) |
| [core/spec/examples/discarded-owned-result.vive](examples/discarded-owned-result.vive) |
| [core/spec/examples/discarded-scalar-result.vive](examples/discarded-scalar-result.vive) |
| [core/Vive/Core/Disposal/InstanceReach.lean](../Vive/Core/Disposal/InstanceReach.lean) |
| [core/bench/static-methods/Reach.lean](../bench/static-methods/Reach.lean) |
| [core/Vive/Core/Span/Project.lean](../Vive/Core/Span/Project.lean) |
| [core/Vive/Core/Optimize/IndexedRows.lean](../Vive/Core/Optimize/IndexedRows.lean) |
| [core/Vive/Core/ScalarInputs/WordActual.lean](../Vive/Core/ScalarInputs/WordActual.lean) |
| [core/Vive/Core/StagedResults.lean](../Vive/Core/StagedResults.lean) |
| [core/spec/examples/staged-owner-refusal.vive](examples/staged-owner-refusal.vive) |
| [core/spec/examples/staged-scalar-results.vive](examples/staged-scalar-results.vive) |
| [core/Vive/Core/Instantiation/Callees.lean](../Vive/Core/Instantiation/Callees.lean) |
| [core/std/byte_difference.vive](../std/byte_difference.vive) |
| [core/Vive/Core/SlotUse/DiscardedDivResults.lean](../Vive/Core/SlotUse/DiscardedDivResults.lean) |
| [core/Vive/Core/Optimize/ContextCalls.lean](../Vive/Core/Optimize/ContextCalls.lean) |
| [core/std/bit_packer.vive](../std/bit_packer.vive) |
| [core/tests/unit/Difference.lean](../tests/unit/Difference.lean) |
| [core/tests/integration/fixed_byte_reads.py](../tests/integration/fixed_byte_reads.py) |
| [core/std/tests/collections/check.py](../std/tests/collections/check.py) |
| [core/Vive/Core/IR/Instruction.lean](../Vive/Core/IR/Instruction.lean) |
| [core/Vive/Core/IR/ControlFlow.lean](../Vive/Core/IR/ControlFlow.lean) |
| [core/Vive/Core/IR/FieldIdentity.lean](../Vive/Core/IR/FieldIdentity.lean) |
| [core/Vive/Core/IR/Word.lean](../Vive/Core/IR/Word.lean) |
| [core/Vive/C/Export.lean](../Vive/C/Export.lean) |
| [core/Vive/C/TranslationUnit.lean](../Vive/C/TranslationUnit.lean) |
| [core/Vive/C/Word.lean](../Vive/C/Word.lean) |
| [core/Vive/Compiler/Native.lean](../Vive/Compiler/Native.lean) |
| [core/Vive/Compiler/Load.lean](../Vive/Compiler/Load.lean) |
| [core/Vive/Compiler/Reference.lean](../Vive/Compiler/Reference.lean) |
| [core/Vive/Source/Signature.lean](../Vive/Source/Signature.lean) |
| [core/Vive/Source/Instruction.lean](../Vive/Source/Instruction.lean) |
| [core/Vive/Source/Call.lean](../Vive/Source/Call.lean) |
| [core/Vive/Frontend/Layouts.lean](../Vive/Frontend/Layouts.lean) |
| [core/Vive/Frontend/Capabilities.lean](../Vive/Frontend/Capabilities.lean) |
| [core/Vive/Compiler/Scheduler.lean](../Vive/Compiler/Scheduler.lean) |
| [core/Vive/Compiler/Service.lean](../Vive/Compiler/Service.lean) |
| [core/Vive/Compiler/ServiceC.lean](../Vive/Compiler/ServiceC.lean) |
| [core/Vive/Core/Check/Capabilities.lean](../Vive/Core/Check/Capabilities.lean) |
| [core/Vive/Core/Check/Dispatch.lean](../Vive/Core/Check/Dispatch.lean) |
| [core/runtime/runtime.h](../runtime/runtime.h) |
| [core/Vive/Core/Reference/Scheduler.lean](../Vive/Core/Reference/Scheduler.lean) |
| [core/runtime/vive_frame.h](../runtime/vive_frame.h) |
| [core/Vive/Compiler/RowAdapter.lean](../Vive/Compiler/RowAdapter.lean) |
| [core/Vive/Frame/WordGraph.lean](../Vive/Frame/WordGraph.lean) |
| [core/Vive/System/Cleanup.lean](../Vive/System/Cleanup.lean) |
| [core/Vive/Core/Native/Frames.lean](../Vive/Core/Native/Frames.lean) |
| [core/Vive/Core/Native/Lowering.lean](../Vive/Core/Native/Lowering.lean) |
| [core/Vive/Core/Optimize/Pipeline.lean](../Vive/Core/Optimize/Pipeline.lean) |
| [core/Vive/Core/Optimize/Effects.lean](../Vive/Core/Optimize/Effects.lean) |
| [core/Vive/Core/Optimize/Constants.lean](../Vive/Core/Optimize/Constants.lean) |
| [core/Vive/Core/Optimize/Access.lean](../Vive/Core/Optimize/Access.lean) |
| [core/Vive/Core/Optimize/Calls.lean](../Vive/Core/Optimize/Calls.lean) |
| [core/Vive/Core/Optimize/Versions.lean](../Vive/Core/Optimize/Versions.lean) |
| [core/Vive/Analysis/Bounds.lean](../Vive/Analysis/Bounds.lean) |
| [core/Vive/Analysis/CallEffects.lean](../Vive/Analysis/CallEffects.lean) |
| [core/Vive/Analysis/ForwardLoads.lean](../Vive/Analysis/ForwardLoads.lean) |
| [core/Vive/Model/Optimization.lean](../Vive/Model/Optimization.lean) |
| [core/tests/integration/checked_optimizer/accesses.vive](../tests/integration/checked_optimizer/accesses.vive) |
| [core/tests/integration/checked_optimizer/Decisions.lean](../tests/integration/checked_optimizer/Decisions.lean) |
| [core/bench/optimizer/call-effects/Analysis.lean](../bench/optimizer/call-effects/Analysis.lean) |
| [core/runtime/vive_service.h](../runtime/vive_service.h) |
| [core/Vive/Core/IR/Bank.lean](../Vive/Core/IR/Bank.lean) |
| [core/Vive/Core/IR/Grants.lean](../Vive/Core/IR/Grants.lean) |
| [core/Vive/Model/Encoding.lean](../Vive/Model/Encoding.lean) |
| [core/Vive/Std/Operations.lean](../Vive/Std/Operations.lean) |
| [core/Vive/HostView/IR.lean](../Vive/HostView/IR.lean) |
| [core/Vive/HostView/Schema.lean](../Vive/HostView/Schema.lean) |
| [core/Vive/HostView/C.lean](../Vive/HostView/C.lean) |
| [core/Vive/HostView/Resolve.lean](../Vive/HostView/Resolve.lean) |
| [core/Vive/Analysis/WordFacts.lean](../Vive/Analysis/WordFacts.lean) |
| [core/Vive/Analysis/SavedSlots.lean](../Vive/Analysis/SavedSlots.lean) |
| [core/Vive/Analysis/SilentReturns.lean](../Vive/Analysis/SilentReturns.lean) |
| [core/Vive/Core/Optimize/Patterns.lean](../Vive/Core/Optimize/Patterns.lean) |
| [core/tests/integration/source_forms/check.py](../tests/integration/source_forms/check.py) |
| [core/tests/integration/source_forms/hex.py](../tests/integration/source_forms/hex.py) |
| [core/tests/integration/source_forms/propagate.py](../tests/integration/source_forms/propagate.py) |
| [core/tests/integration/source_forms/propagate.vive](../tests/integration/source_forms/propagate.vive) |
| [core/tests/integration/source_forms/word_or.vive](../tests/integration/source_forms/word_or.vive) |
| [core/tests/integration/host_views.py](../tests/integration/host_views.py) |
| [core/tests/integration/checked_optimizer/hosts.vive](../tests/integration/checked_optimizer/hosts.vive) |
| [core/tests/integration/linked_calls.py](../tests/integration/linked_calls.py) |
| [core/spec/examples/storage-borrowed-division.vive](examples/storage-borrowed-division.vive) |
| [core/spec/examples/storage-table-arithmetic.vive](examples/storage-table-arithmetic.vive) |
| [core/spec/examples/storage-byte-map.vive](examples/storage-byte-map.vive) |
| [core/spec/examples/storage-layout-family.vive](examples/storage-layout-family.vive) |
| [core/spec/storage/Reference.lean](storage/Reference.lean) |
| [core/spec/storage/native.c](storage/native.c) |
| [core/spec/storage/replay.py](storage/replay.py) |
| [core/Vive/Core/Native/LoopMemory.lean](../Vive/Core/Native/LoopMemory.lean) |
| [core/Vive/Core/Native/LoopFma.lean](../Vive/Core/Native/LoopFma.lean) |
| [core/std/word_byte_lanes.vive](../std/word_byte_lanes.vive) |
| [core/Vive/Analysis/FactRules.lean](../Vive/Analysis/FactRules.lean) |
| [core/Vive/Core/Optimize/Borrows.lean](../Vive/Core/Optimize/Borrows.lean) |
| [core/Vive/Core/Check/LoanLiveness.lean](../Vive/Core/Check/LoanLiveness.lean) |
| [core/Vive/Core/Check/MatchCalls.lean](../Vive/Core/Check/MatchCalls.lean) |
| [core/Vive/Core/Check/PlaceOperands.lean](../Vive/Core/Check/PlaceOperands.lean) |
| [core/Vive/Core/Check/PlaceState.lean](../Vive/Core/Check/PlaceState.lean) |
| [core/Vive/Core/Optimize/Variants.lean](../Vive/Core/Optimize/Variants.lean) |
| [core/Vive/Core/Syntax/Variants.lean](../Vive/Core/Syntax/Variants.lean) |
| [core/bench/declarations/host-kinds/definitions.vive](../bench/declarations/host-kinds/definitions.vive) |
| [core/bench/declarations/host-kinds/client.vive](../bench/declarations/host-kinds/client.vive) |
| [core/bench/declarations/host-kinds/private-host.vive](../bench/declarations/host-kinds/private-host.vive) |
| [core/bench/scalar-inputs/host-reads/provider.vive](../bench/scalar-inputs/host-reads/provider.vive) |
| [core/bench/scalar-inputs/host-reads/positive.vive](../bench/scalar-inputs/host-reads/positive.vive) |
| [core/bench/scalar-inputs/host-reads/cases.json](../bench/scalar-inputs/host-reads/cases.json) |
| [core/bench/scalar-inputs/host-reads/Axioms.lean](../bench/scalar-inputs/host-reads/Axioms.lean) |
| [core/bench/scalar-inputs/host-reads/Reference.lean](../bench/scalar-inputs/host-reads/Reference.lean) |
| [core/bench/scalar-inputs/host_reads_check.py](../bench/scalar-inputs/host_reads_check.py) |
| [core/tests/integration/place_values/copy_elements.vive](../tests/integration/place_values/copy_elements.vive) |
| [core/PackageMain.lean](../PackageMain.lean) |
| [core/Vive/Core/Check/Admission.lean](../Vive/Core/Check/Admission.lean) |
| [core/Vive/Core/Optimize/ImportBody.lean](../Vive/Core/Optimize/ImportBody.lean) |
| [core/Vive/Compiler/Package/ABI.lean](../Vive/Compiler/Package/ABI.lean) |
| [core/Vive/Compiler/Package/Admission.lean](../Vive/Compiler/Package/Admission.lean) |
| [core/Vive/Compiler/Package/Command.lean](../Vive/Compiler/Package/Command.lean) |
| [core/Vive/Compiler/Package/Image.lean](../Vive/Compiler/Package/Image.lean) |
| [core/Vive/Compiler/Package/Native.lean](../Vive/Compiler/Package/Native.lean) |
| [core/tools/packages/admission.py](../tools/packages/admission.py) |
| [core/tools/packages/build.py](../tools/packages/build.py) |
| [core/tools/packages/images.py](../tools/packages/images.py) |
| [core/tools/packages/manifest.py](../tools/packages/manifest.py) |
| [core/tools/packages/distribution.py](../tools/packages/distribution.py) |
| [core/Vive/Core/Native/BorrowedABI.lean](../Vive/Core/Native/BorrowedABI.lean) |
| [core/Vive/HostView/Projection.lean](../Vive/HostView/Projection.lean) |
| [core/tools/rust_host.py](../tools/rust_host.py) |
| [core/Vive/HostView/Member.lean](../Vive/HostView/Member.lean) |
| [core/runtime/rust_views.h](../runtime/rust_views.h) |
| [core/tools/rust_views.rs](../tools/rust_views.rs) |
| [core/runtime/host_text.h](../runtime/host_text.h) |
| [core/Vive/Core/Check/WindowSeparation.lean](../Vive/Core/Check/WindowSeparation.lean) |
| [core/tests/integration/private_resource_headers/provider.vive](../tests/integration/private_resource_headers/provider.vive) |
| [core/tests/integration/private_resource_headers/client.vive](../tests/integration/private_resource_headers/client.vive) |
| [core/tests/integration/private_resource_headers/opaque-client.vive](../tests/integration/private_resource_headers/opaque-client.vive) |
| [core/tests/integration/private_resource_headers/EXPECTED.json](../tests/integration/private_resource_headers/EXPECTED.json) |
| [core/tests/integration/private_resource_headers/ADOPTION.json](../tests/integration/private_resource_headers/ADOPTION.json) |
| [core/tests/integration/private_resource_headers/check.py](../tests/integration/private_resource_headers/check.py) |
| [core/Vive/Compiler/Package/Refinements.lean](../Vive/Compiler/Package/Refinements.lean) |
| [core/Vive/Core/SSA/WordFacts.lean](../Vive/Core/SSA/WordFacts.lean) |
| [core/Vive/Core/KeyLower/SourceGraph.lean](../Vive/Core/KeyLower/SourceGraph.lean) |
| [core/SurfaceMain.lean](../SurfaceMain.lean) |
| [core/Vive/Source/Syntax.lean](../Vive/Source/Syntax.lean) |
| [core/runtime/source_io/ViveSourceIO.lean](../runtime/source_io/ViveSourceIO.lean) |
| [core/runtime/source_io/regular.c](../runtime/source_io/regular.c) |
| [core/Vive/Core/Declarations/Interface.lean](../Vive/Core/Declarations/Interface.lean) |
| [core/Vive/Surface/Syntax.lean](../Vive/Surface/Syntax.lean) |
| [core/Vive/Surface/Declarations.lean](../Vive/Surface/Declarations.lean) |
| [core/Vive/Surface/ModuleGraph.lean](../Vive/Surface/ModuleGraph.lean) |
| [core/Vive/Surface/Resolve.lean](../Vive/Surface/Resolve.lean) |
| [core/Vive/Surface/Types.lean](../Vive/Surface/Types.lean) |
| [core/Vive/Surface/Elaboration.lean](../Vive/Surface/Elaboration.lean) |
| [core/Vive/Surface/Elaboration/Templates.lean](../Vive/Surface/Elaboration/Templates.lean) |
| [core/Vive/Surface/Package/Resolve.lean](../Vive/Surface/Package/Resolve.lean) |
| [core/Vive/IEEE/Format.lean](../Vive/IEEE/Format.lean) |
| [core/std/native/float_to_int.vive](../std/native/float_to_int.vive) |
| [core/std/primitives.md](../std/primitives.md) |
| [core/tests/integration/ambient_groups/check.c](../tests/integration/ambient_groups/check.c) |
| [core/tests/integration/ambient_groups/check.py](../tests/integration/ambient_groups/check.py) |
| [core/tests/integration/ambient_groups/groups.vive](../tests/integration/ambient_groups/groups.vive) |
| [core/tests/integration/native_assembly/conversions.c](../tests/integration/native_assembly/conversions.c) |
| [core/tests/integration/native_assembly/conversions.vive](../tests/integration/native_assembly/conversions.vive) |
| [core/tests/integration/packages/check.py](../tests/integration/packages/check.py) |
| [core/tests/integration/packages/native-scalar-leaf.json](../tests/integration/packages/native-scalar-leaf.json) |
| [core/Vive/Surface/Profiles.lean](../Vive/Surface/Profiles.lean) |
| [core/Vive/Surface/Ownership.lean](../Vive/Surface/Ownership.lean) |
| [core/Vive/Surface/Ownership/Iteration.lean](../Vive/Surface/Ownership/Iteration.lean) |
| [core/Vive/Surface/Effects.lean](../Vive/Surface/Effects.lean) |
| [core/Vive/Surface/Concurrency/Admission.lean](../Vive/Surface/Concurrency/Admission.lean) |
| [core/Vive/Surface/Provider/Prepare.lean](../Vive/Surface/Provider/Prepare.lean) |
| [core/Vive/Surface/Provider/Load.lean](../Vive/Surface/Provider/Load.lean) |
| [core/Vive/Surface/Host.lean](../Vive/Surface/Host.lean) |
| [core/Vive/Surface/Pipeline.lean](../Vive/Surface/Pipeline.lean) |
| [core/Vive/Surface/Lowering/Layout.lean](../Vive/Surface/Lowering/Layout.lean) |
| [core/Vive/Surface/Body.lean](../Vive/Surface/Body.lean) |
| [core/Vive/Surface/Framed.lean](../Vive/Surface/Framed.lean) |
| [core/Vive/Surface/Driver/Frame.lean](../Vive/Surface/Driver/Frame.lean) |
| [core/Vive/Surface/Frame/Family.lean](../Vive/Surface/Frame/Family.lean) |
| [core/Vive/Surface/Frame/Logical.lean](../Vive/Surface/Frame/Logical.lean) |
| [core/Vive/Surface/Frame/Projection.lean](../Vive/Surface/Frame/Projection.lean) |
| [core/Vive/Surface/Frame/Declaration.lean](../Vive/Surface/Frame/Declaration.lean) |
| [core/Vive/Surface/Frame/Expressions.lean](../Vive/Surface/Frame/Expressions.lean) |
| [core/Vive/Surface/Frame/Module.lean](../Vive/Surface/Frame/Module.lean) |
| [core/Vive/Surface/Frame/Operands.lean](../Vive/Surface/Frame/Operands.lean) |
| [core/Vive/Surface/Frame/Parser.lean](../Vive/Surface/Frame/Parser.lean) |
| [core/Vive/Surface/Frame/Statements.lean](../Vive/Surface/Frame/Statements.lean) |
| [core/Vive/Surface/Operations.lean](../Vive/Surface/Operations.lean) |
| [core/Vive/Surface/CallPlan.lean](../Vive/Surface/CallPlan.lean) |
| [core/Vive/Surface/Export.lean](../Vive/Surface/Export.lean) |
| [core/Vive/Surface/Frontend.lean](../Vive/Surface/Frontend.lean) |
| [core/Vive/Surface/Program.lean](../Vive/Surface/Program.lean) |
| [core/Vive/Surface/Package/ABI.lean](../Vive/Surface/Package/ABI.lean) |
| [core/Vive/Surface/Package/Interface.lean](../Vive/Surface/Package/Interface.lean) |
| [core/Vive/Surface/Package/Sources.lean](../Vive/Surface/Package/Sources.lean) |
| [core/Vive/Surface/Authoring.lean](../Vive/Surface/Authoring.lean) |
| [core/Vive/Surface/Driver.lean](../Vive/Surface/Driver.lean) |
| [core/Vive/Surface/Driver/Protocol.lean](../Vive/Surface/Driver/Protocol.lean) |
| [core/Vive/Surface/Resolve/Contracts.lean](../Vive/Surface/Resolve/Contracts.lean) |
| [core/std/crc16.vive](../std/crc16.vive) |
| [core/std/crc_msb.vive](../std/crc_msb.vive) |
| [core/tests/integration/ambient_groups/scale_oracle.c](../tests/integration/ambient_groups/scale_oracle.c) |
| [core/Vive/Surface/Elaboration/Solver.lean](../Vive/Surface/Elaboration/Solver.lean) |
| [core/Vive/Surface/Elaboration/Expressions.lean](../Vive/Surface/Elaboration/Expressions.lean) |
| [core/Vive/Surface/Elaboration/PrivateInputs.lean](../Vive/Surface/Elaboration/PrivateInputs.lean) |
| [core/Vive/Surface/Authoring/Context.lean](../Vive/Surface/Authoring/Context.lean) |
| [core/Vive/Surface/Driver/Interface.lean](../Vive/Surface/Driver/Interface.lean) |
| [core/Vive/Surface/SyntaxJson.lean](../Vive/Surface/SyntaxJson.lean) |
| [core/Vive/Surface/Frame/Callable.lean](../Vive/Surface/Frame/Callable.lean) |
| [core/Vive/Surface/Frame/CallScope.lean](../Vive/Surface/Frame/CallScope.lean) |
| [core/Vive/Source/Procedure.lean](../Vive/Source/Procedure.lean) |
| [core/Vive/Source/Visibility.lean](../Vive/Source/Visibility.lean) |
| [core/Vive/Surface/Driver/FrameSignature.lean](../Vive/Surface/Driver/FrameSignature.lean) |
| [core/Vive/Surface/Driver/ScalarSignature.lean](../Vive/Surface/Driver/ScalarSignature.lean) |
| [core/Vive/Surface/Driver/SignatureJson.lean](../Vive/Surface/Driver/SignatureJson.lean) |
| [core/Vive/Surface/Frame/Host.lean](../Vive/Surface/Frame/Host.lean) |
| [core/Vive/Surface/Host/Path.lean](../Vive/Surface/Host/Path.lean) |
| [core/Vive/HostView/ABI.lean](../Vive/HostView/ABI.lean) |
| [core/Vive/HostView/CBinding.lean](../Vive/HostView/CBinding.lean) |
| [core/Vive/HostView/Invalidation.lean](../Vive/HostView/Invalidation.lean) |
| [core/Vive/Compiler/ExportGroup.lean](../Vive/Compiler/ExportGroup.lean) |
| [core/Vive/Core/Native/Provenance.lean](../Vive/Core/Native/Provenance.lean) |
| [core/Vive/Core/Optimize/ArithmeticRegion/Plan.lean](../Vive/Core/Optimize/ArithmeticRegion/Plan.lean) |
| [core/Vive/Core/Optimize/ArithmeticRegion/Leaves.lean](../Vive/Core/Optimize/ArithmeticRegion/Leaves.lean) |
| [core/Vive/Core/Optimize/ArithmeticRegion/Ordered.lean](../Vive/Core/Optimize/ArithmeticRegion/Ordered.lean) |
| [core/Vive/Core/Optimize/Loops/Effects.lean](../Vive/Core/Optimize/Loops/Effects.lean) |
| [core/tests/integration/source_forms/logical_calls.vive](../tests/integration/source_forms/logical_calls.vive) |
| [core/tests/integration/source_forms/logical_calls.py](../tests/integration/source_forms/logical_calls.py) |
| [core/tests/integration/checked_optimizer/members.vive](../tests/integration/checked_optimizer/members.vive) |
| [core/tests/integration/checked_optimizer/members.c-host](../tests/integration/checked_optimizer/members.c-host) |
| [core/tests/integration/checked_optimizer/members.h](../tests/integration/checked_optimizer/members.h) |
| [core/tests/integration/checked_optimizer/member_fields.vive](../tests/integration/checked_optimizer/member_fields.vive) |
| [core/std/byte_plane.vive](../std/byte_plane.vive) |
| [core/std/cursor.vive](../std/cursor.vive) |
| [core/bench/bit-reader/cursor.vive](../bench/bit-reader/cursor.vive) |
| [core/std/construction.vive](../std/construction.vive) |
| [core/tests/integration/ambient_region/energy.vive](../tests/integration/ambient_region/energy.vive) |
| [core/tests/integration/ambient_region/integers.vive](../tests/integration/ambient_region/integers.vive) |
| [core/tests/integration/ambient_region/check.py](../tests/integration/ambient_region/check.py) |
| [core/tests/integration/typed_lanes/check.py](../tests/integration/typed_lanes/check.py) |
| [core/tests/integration/typed_lanes/maps.vive](../tests/integration/typed_lanes/maps.vive) |
| [core/Vive/Core/RowWindows.lean](../Vive/Core/RowWindows.lean) |
| [core/tests/integration/checked_optimizer/host_callbacks.vive](../tests/integration/checked_optimizer/host_callbacks.vive) |
| [core/Vive/Core/Optimize/ArithmeticRegion/Window.lean](../Vive/Core/Optimize/ArithmeticRegion/Window.lean) |
| [core/Vive/Surface/Types/Basic.lean](../Vive/Surface/Types/Basic.lean) |
| [core/tools/packages/cache.py](../tools/packages/cache.py) |
| [core/tests/integration/packages/mixed_check.py](../tests/integration/packages/mixed_check.py) |
| [core/Vive/Compiler/Package/Codec.lean](../Vive/Compiler/Package/Codec.lean) |
| [core/Vive/ControlFlow/Reachable.lean](../Vive/ControlFlow/Reachable.lean) |
| [core/Vive/Core/Requirements/Structural.lean](../Vive/Core/Requirements/Structural.lean) |
| [core/Vive/Memory/Syntax.lean](../Vive/Memory/Syntax.lean) |
| [core/Vive/Protocol/Types.lean](../Vive/Protocol/Types.lean) |
| [core/Vive/Source/Word.lean](../Vive/Source/Word.lean) |
| [core/Vive/Surface/Syntax/Declarations.lean](../Vive/Surface/Syntax/Declarations.lean) |
| [core/Vive/Surface/Elaboration/Statements.lean](../Vive/Surface/Elaboration/Statements.lean) |
| [surface/tests/component/test_private_scalar_returns.py](../../surface/tests/component/test_private_scalar_returns.py) |
| [surface/tests/inference/private-scalar-returns/runtime.py](../../surface/tests/inference/private-scalar-returns/runtime.py) |
| [surface/tests/inference/private-scalar-returns/cache-candidate.vive](../../surface/tests/inference/private-scalar-returns/cache-candidate.vive) |
| [surface/tests/inference/private-scalar-returns/cache-control.vive](../../surface/tests/inference/private-scalar-returns/cache-control.vive) |
| [surface/tests/inference/private-scalar-returns/candidate.vive](../../surface/tests/inference/private-scalar-returns/candidate.vive) |
| [surface/tests/inference/private-scalar-returns/control.vive](../../surface/tests/inference/private-scalar-returns/control.vive) |
| [surface/tests/inference/private-scalar-returns/order-candidate.vive](../../surface/tests/inference/private-scalar-returns/order-candidate.vive) |
| [surface/tests/inference/private-scalar-returns/order-control.vive](../../surface/tests/inference/private-scalar-returns/order-control.vive) |
| [surface/tests/component/test_package_numeric_schemes.py](../../surface/tests/component/test_package_numeric_schemes.py) |
| [surface/tests/component/test_private_numeric_template_packages.py](../../surface/tests/component/test_private_numeric_template_packages.py) |
| [surface/tests/inference/package-numeric-schemes/Codec.lean](../../surface/tests/inference/package-numeric-schemes/Codec.lean) |
| [surface/tests/inference/package-numeric-schemes/runtime.py](../../surface/tests/inference/package-numeric-schemes/runtime.py) |
| [surface/tests/inference/package-numeric-schemes/client_byte/source.vive](../../surface/tests/inference/package-numeric-schemes/client_byte/source.vive) |
| [surface/tests/inference/package-numeric-schemes/client_count/source.vive](../../surface/tests/inference/package-numeric-schemes/client_count/source.vive) |
| [surface/tests/inference/package-numeric-schemes/controls/explicit-byte.vive](../../surface/tests/inference/package-numeric-schemes/controls/explicit-byte.vive) |
| [surface/tests/inference/package-numeric-schemes/controls/explicit-count.vive](../../surface/tests/inference/package-numeric-schemes/controls/explicit-count.vive) |
| [surface/tests/inference/package-numeric-schemes/controls/free-helper.vive](../../surface/tests/inference/package-numeric-schemes/controls/free-helper.vive) |
| [surface/tests/inference/package-numeric-schemes/controls/library-min.vive](../../surface/tests/inference/package-numeric-schemes/controls/library-min.vive) |
| [surface/tests/inference/package-numeric-schemes/controls/mixed-nominals.vive](../../surface/tests/inference/package-numeric-schemes/controls/mixed-nominals.vive) |
| [surface/tests/inference/package-numeric-schemes/controls/non-all-T.vive](../../surface/tests/inference/package-numeric-schemes/controls/non-all-T.vive) |
| [surface/tests/inference/package-numeric-schemes/controls/private-scheme.vive](../../surface/tests/inference/package-numeric-schemes/controls/private-scheme.vive) |
| [surface/tests/inference/package-numeric-schemes/controls/with-effect.vive](../../surface/tests/inference/package-numeric-schemes/controls/with-effect.vive) |
| [surface/tests/inference/package-numeric-schemes/joint/source.vive](../../surface/tests/inference/package-numeric-schemes/joint/source.vive) |
| [surface/tests/inference/package-numeric-schemes/library/source.vive](../../surface/tests/inference/package-numeric-schemes/library/source.vive) |
| [core/Vive/Surface/Document.lean](../Vive/Surface/Document.lean) |
| [core/Vive/Surface/Package/Signature.lean](../Vive/Surface/Package/Signature.lean) |
| [surface/tests/component/test_indexed_document.py](../../surface/tests/component/test_indexed_document.py) |
| [surface/tests/component/test_package_signatures.py](../../surface/tests/component/test_package_signatures.py) |
| [surface/tests/documents/IndexedDocument.lean](../../surface/tests/documents/IndexedDocument.lean) |
| [surface/tests/queries/package-signatures/source.vive](../../surface/tests/queries/package-signatures/source.vive) |
| [surface/tests/queries/package-signatures/effects-source.vive](../../surface/tests/queries/package-signatures/effects-source.vive) |
| [surface/tests/inference/package-bool-auxiliaries/client_byte/source.vive](../../surface/tests/inference/package-bool-auxiliaries/client_byte/source.vive) |
| [surface/tests/inference/package-bool-auxiliaries/client_count/source.vive](../../surface/tests/inference/package-bool-auxiliaries/client_count/source.vive) |
| [surface/tests/inference/package-bool-auxiliaries/controls/aux-mode.vive](../../surface/tests/inference/package-bool-auxiliaries/controls/aux-mode.vive) |
| [surface/tests/inference/package-bool-auxiliaries/controls/bool-for-numeric.vive](../../surface/tests/inference/package-bool-auxiliaries/controls/bool-for-numeric.vive) |
| [surface/tests/inference/package-bool-auxiliaries/controls/closed-domain-aux.vive](../../surface/tests/inference/package-bool-auxiliaries/controls/closed-domain-aux.vive) |
| [surface/tests/inference/package-bool-auxiliaries/controls/equal-range-nominals.vive](../../surface/tests/inference/package-bool-auxiliaries/controls/equal-range-nominals.vive) |
| [surface/tests/inference/package-bool-auxiliaries/controls/explicit.vive](../../surface/tests/inference/package-bool-auxiliaries/controls/explicit.vive) |
| [surface/tests/inference/package-bool-auxiliaries/controls/numeric-for-bool.vive](../../surface/tests/inference/package-bool-auxiliaries/controls/numeric-for-bool.vive) |
| [surface/tests/inference/package-bool-auxiliaries/controls/result-widening.vive](../../surface/tests/inference/package-bool-auxiliaries/controls/result-widening.vive) |
| [surface/tests/inference/package-bool-auxiliaries/controls/source-scheme.vive](../../surface/tests/inference/package-bool-auxiliaries/controls/source-scheme.vive) |
| [surface/tests/inference/package-bool-auxiliaries/library/source.vive](../../surface/tests/inference/package-bool-auxiliaries/library/source.vive) |
| [surface/tests/inference/numeric-predicates/client_byte/source.vive](../../surface/tests/inference/numeric-predicates/client_byte/source.vive) |
| [surface/tests/inference/numeric-predicates/client_count/source.vive](../../surface/tests/inference/numeric-predicates/client_count/source.vive) |
| [surface/tests/inference/numeric-predicates/controls/DeclaredBool.lean](../../surface/tests/inference/numeric-predicates/controls/DeclaredBool.lean) |
| [surface/tests/inference/numeric-predicates/controls/DeclaredBoolCorrected.lean](../../surface/tests/inference/numeric-predicates/controls/DeclaredBoolCorrected.lean) |
| [surface/tests/inference/numeric-predicates/controls/ambiguous-literals.vive](../../surface/tests/inference/numeric-predicates/controls/ambiguous-literals.vive) |
| [surface/tests/inference/numeric-predicates/controls/bool-body-type-error.vive](../../surface/tests/inference/numeric-predicates/controls/bool-body-type-error.vive) |
| [surface/tests/inference/numeric-predicates/controls/bool-for-numeric.vive](../../surface/tests/inference/numeric-predicates/controls/bool-for-numeric.vive) |
| [surface/tests/inference/numeric-predicates/controls/equal-range-nominals.vive](../../surface/tests/inference/numeric-predicates/controls/equal-range-nominals.vive) |
| [surface/tests/inference/numeric-predicates/controls/explicit.vive](../../surface/tests/inference/numeric-predicates/controls/explicit.vive) |
| [surface/tests/inference/numeric-predicates/controls/fixed-domain-result.vive](../../surface/tests/inference/numeric-predicates/controls/fixed-domain-result.vive) |
| [surface/tests/inference/numeric-predicates/controls/lexical-bool-existing.vive](../../surface/tests/inference/numeric-predicates/controls/lexical-bool-existing.vive) |
| [surface/tests/inference/numeric-predicates/controls/lexical-bool-zero-existing.vive](../../surface/tests/inference/numeric-predicates/controls/lexical-bool-zero-existing.vive) |
| [surface/tests/inference/numeric-predicates/controls/match-anchor-corrected.vive](../../surface/tests/inference/numeric-predicates/controls/match-anchor-corrected.vive) |
| [surface/tests/inference/numeric-predicates/controls/match-anchor.vive](../../surface/tests/inference/numeric-predicates/controls/match-anchor.vive) |
| [surface/tests/inference/numeric-predicates/controls/numeric-result-context.vive](../../surface/tests/inference/numeric-predicates/controls/numeric-result-context.vive) |
| [surface/tests/inference/numeric-predicates/controls/only-bool-auxiliary.vive](../../surface/tests/inference/numeric-predicates/controls/only-bool-auxiliary.vive) |
| [surface/tests/inference/numeric-predicates/controls/private-schemes.vive](../../surface/tests/inference/numeric-predicates/controls/private-schemes.vive) |
| [surface/tests/inference/numeric-predicates/controls/source-schemes.vive](../../surface/tests/inference/numeric-predicates/controls/source-schemes.vive) |
| [surface/tests/inference/numeric-predicates/controls/unused-private-predicate.vive](../../surface/tests/inference/numeric-predicates/controls/unused-private-predicate.vive) |
| [surface/tests/inference/numeric-predicates/controls/unused-public-predicate.vive](../../surface/tests/inference/numeric-predicates/controls/unused-public-predicate.vive) |
| [surface/tests/inference/numeric-predicates/controls/zero-numeric-inputs.vive](../../surface/tests/inference/numeric-predicates/controls/zero-numeric-inputs.vive) |
| [surface/tests/inference/numeric-predicates/library/source.vive](../../surface/tests/inference/numeric-predicates/library/source.vive) |
| [surface/std/order.vive](../../surface/std/order.vive) |
| [surface/tests/stdlib/order/client.vive](../../surface/tests/stdlib/order/client.vive) |
| [surface/tests/resources/outcome-match-sites/Unchecked.lean](../../surface/tests/resources/outcome-match-sites/Unchecked.lean) |
| [surface/tests/resources/outcome-match-sites/named-candidate.vive](../../surface/tests/resources/outcome-match-sites/named-candidate.vive) |
| [surface/tests/resources/outcome-match-sites/named-control.vive](../../surface/tests/resources/outcome-match-sites/named-control.vive) |
| [surface/tests/resources/outcome-match-sites/result-candidate.vive](../../surface/tests/resources/outcome-match-sites/result-candidate.vive) |
| [surface/tests/resources/outcome-match-sites/result-control.vive](../../surface/tests/resources/outcome-match-sites/result-control.vive) |
| [surface/tests/resources/ordered-compound-sites/named-candidate.vive](../../surface/tests/resources/ordered-compound-sites/named-candidate.vive) |
| [surface/tests/resources/ordered-compound-sites/named-control.vive](../../surface/tests/resources/ordered-compound-sites/named-control.vive) |
| [surface/tests/resources/ordered-compound-sites/record-candidate.vive](../../surface/tests/resources/ordered-compound-sites/record-candidate.vive) |
| [surface/tests/resources/ordered-compound-sites/record-control.vive](../../surface/tests/resources/ordered-compound-sites/record-control.vive) |
| [surface/tests/resources/ordered-compound-sites/result-candidate.vive](../../surface/tests/resources/ordered-compound-sites/result-candidate.vive) |
| [surface/tests/resources/ordered-compound-sites/result-control.vive](../../surface/tests/resources/ordered-compound-sites/result-control.vive) |
| [surface/tests/resources/compound-failure-scopes/RawRoute.lean](../../surface/tests/resources/compound-failure-scopes/RawRoute.lean) |
| [surface/tests/resources/compound-failure-scopes/named-candidate.vive](../../surface/tests/resources/compound-failure-scopes/named-candidate.vive) |
| [surface/tests/resources/compound-failure-scopes/named-control.vive](../../surface/tests/resources/compound-failure-scopes/named-control.vive) |
| [surface/tests/resources/compound-failure-scopes/record-candidate.vive](../../surface/tests/resources/compound-failure-scopes/record-candidate.vive) |
| [surface/tests/resources/compound-failure-scopes/record-control.vive](../../surface/tests/resources/compound-failure-scopes/record-control.vive) |
| [surface/tests/resources/modular-compound-scopes/CheckedRoute.lean](../../surface/tests/resources/modular-compound-scopes/CheckedRoute.lean) |
| [surface/tests/resources/modular-compound-scopes/RawRoute.lean](../../surface/tests/resources/modular-compound-scopes/RawRoute.lean) |
| [surface/tests/resources/modular-compound-scopes/candidate/entry.vive](../../surface/tests/resources/modular-compound-scopes/candidate/entry.vive) |
| [surface/tests/resources/modular-compound-scopes/candidate/worker.vive](../../surface/tests/resources/modular-compound-scopes/candidate/worker.vive) |
| [surface/tests/resources/modular-compound-scopes/control/entry.vive](../../surface/tests/resources/modular-compound-scopes/control/entry.vive) |
| [surface/tests/resources/modular-compound-scopes/control/worker.vive](../../surface/tests/resources/modular-compound-scopes/control/worker.vive) |
| [surface/tests/resources/count-compound-scopes/RawRoute.lean](../../surface/tests/resources/count-compound-scopes/RawRoute.lean) |
| [surface/tests/resources/count-compound-scopes/RawRouteAdopted.lean](../../surface/tests/resources/count-compound-scopes/RawRouteAdopted.lean) |
| [surface/tests/resources/count-compound-scopes/named-candidate.vive](../../surface/tests/resources/count-compound-scopes/named-candidate.vive) |
| [surface/tests/resources/count-compound-scopes/named-control.vive](../../surface/tests/resources/count-compound-scopes/named-control.vive) |
| [surface/tests/resources/count-compound-scopes/record-candidate.vive](../../surface/tests/resources/count-compound-scopes/record-candidate.vive) |
| [surface/tests/resources/count-compound-scopes/record-control.vive](../../surface/tests/resources/count-compound-scopes/record-control.vive) |
| [surface/tests/resources/pure-aggregate-helpers/RawDefault.lean](../../surface/tests/resources/pure-aggregate-helpers/RawDefault.lean) |
| [surface/tests/resources/pure-aggregate-helpers/named-candidate.vive](../../surface/tests/resources/pure-aggregate-helpers/named-candidate.vive) |
| [surface/tests/resources/pure-aggregate-helpers/named-control.vive](../../surface/tests/resources/pure-aggregate-helpers/named-control.vive) |
| [surface/tests/resources/pure-aggregate-helpers/record-candidate.vive](../../surface/tests/resources/pure-aggregate-helpers/record-candidate.vive) |
| [surface/tests/resources/pure-aggregate-helpers/record-control.vive](../../surface/tests/resources/pure-aggregate-helpers/record-control.vive) |
| [surface/tests/resources/copyable-helper-parameters/RawDefault.lean](../../surface/tests/resources/copyable-helper-parameters/RawDefault.lean) |
| [surface/tests/resources/copyable-helper-parameters/named-candidate.vive](../../surface/tests/resources/copyable-helper-parameters/named-candidate.vive) |
| [surface/tests/resources/copyable-helper-parameters/named-control.vive](../../surface/tests/resources/copyable-helper-parameters/named-control.vive) |
| [surface/tests/resources/copyable-helper-parameters/record-candidate.vive](../../surface/tests/resources/copyable-helper-parameters/record-candidate.vive) |
| [surface/tests/resources/copyable-helper-parameters/record-control.vive](../../surface/tests/resources/copyable-helper-parameters/record-control.vive) |
| [surface/tests/resources/private-match-callers/named-candidate.vive](../../surface/tests/resources/private-match-callers/named-candidate.vive) |
| [surface/tests/resources/private-match-callers/named-control.vive](../../surface/tests/resources/private-match-callers/named-control.vive) |
| [surface/tests/resources/private-match-callers/record-candidate.vive](../../surface/tests/resources/private-match-callers/record-candidate.vive) |
| [surface/tests/resources/private-match-callers/record-control.vive](../../surface/tests/resources/private-match-callers/record-control.vive) |
| [surface/tests/resources/record-payload-consumers/RawMapping.lean](../../surface/tests/resources/record-payload-consumers/RawMapping.lean) |
| [surface/tests/resources/record-payload-consumers/named-candidate.vive](../../surface/tests/resources/record-payload-consumers/named-candidate.vive) |
| [surface/tests/resources/record-payload-consumers/named-control.vive](../../surface/tests/resources/record-payload-consumers/named-control.vive) |
| [surface/tests/resources/record-payload-consumers/result-candidate.vive](../../surface/tests/resources/record-payload-consumers/result-candidate.vive) |
| [surface/tests/resources/record-payload-consumers/result-control.vive](../../surface/tests/resources/record-payload-consumers/result-control.vive) |
| [surface/tests/collections/retained-pair/candidate.vive](../../surface/tests/collections/retained-pair/candidate.vive) |
| [surface/tests/collections/retained-pair/control.vive](../../surface/tests/collections/retained-pair/control.vive) |
| [surface/tests/collections/retained-forwarders/alias/bag.vive](../../surface/tests/collections/retained-forwarders/alias/bag.vive) |
| [surface/tests/collections/retained-forwarders/alias/bridge.vive](../../surface/tests/collections/retained-forwarders/alias/bridge.vive) |
| [surface/tests/collections/retained-forwarders/alias/entry.vive](../../surface/tests/collections/retained-forwarders/alias/entry.vive) |
| [surface/tests/collections/retained-forwarders/control/bag.vive](../../surface/tests/collections/retained-forwarders/control/bag.vive) |
| [surface/tests/collections/retained-forwarders/control/entry.vive](../../surface/tests/collections/retained-forwarders/control/entry.vive) |
| [surface/tests/collections/retained-forwarders/wrapper/bag.vive](../../surface/tests/collections/retained-forwarders/wrapper/bag.vive) |
| [surface/tests/collections/retained-forwarders/wrapper/entry.vive](../../surface/tests/collections/retained-forwarders/wrapper/entry.vive) |
| [surface/std/vector.vive](../../surface/std/vector.vive) |
| [surface/tests/stdlib/vector/application.vive](../../surface/tests/stdlib/vector/application.vive) |
| [surface/tests/stdlib/vector/std/vector.vive](../../surface/tests/stdlib/vector/std/vector.vive) |
| [surface/tests/stdlib/vector-shrink/application.vive](../../surface/tests/stdlib/vector-shrink/application.vive) |
| [surface/tests/stdlib/vector-shrink/std/vector.vive](../../surface/tests/stdlib/vector-shrink/std/vector.vive) |
| [surface/tests/stdlib/vector-shrink/observer.c](../../surface/tests/stdlib/vector-shrink/observer.c) |
| [surface/tests/stdlib/vector-views/candidate/application.vive](../../surface/tests/stdlib/vector-views/candidate/application.vive) |
| [surface/tests/stdlib/vector-views/candidate/std/vector.vive](../../surface/tests/stdlib/vector-views/candidate/std/vector.vive) |
| [surface/tests/stdlib/vector-views/control/application.vive](../../surface/tests/stdlib/vector-views/control/application.vive) |
| [surface/tests/stdlib/vector-views/control/std/vector.vive](../../surface/tests/stdlib/vector-views/control/std/vector.vive) |
| [surface/tests/stdlib/vector-views/observer.c](../../surface/tests/stdlib/vector-views/observer.c) |
| [surface/tests/stdlib/vector-capacity/application.vive](../../surface/tests/stdlib/vector-capacity/application.vive) |
| [surface/tests/stdlib/vector-capacity/observer.c](../../surface/tests/stdlib/vector-capacity/observer.c) |
| [surface/tests/stdlib/vector-capacity/std/vector.vive](../../surface/tests/stdlib/vector-capacity/std/vector.vive) |
| [surface/tests/stdlib/vector-get/application.vive](../../surface/tests/stdlib/vector-get/application.vive) |
| [surface/tests/stdlib/vector-get/std/vector.vive](../../surface/tests/stdlib/vector-get/std/vector.vive) |
| [surface/tests/stdlib/vector-find/application.vive](../../surface/tests/stdlib/vector-find/application.vive) |
| [surface/tests/stdlib/vector-find/std/vector.vive](../../surface/tests/stdlib/vector-find/std/vector.vive) |
| [surface/tests/stdlib/vector-mutations/application.vive](../../surface/tests/stdlib/vector-mutations/application.vive) |
| [surface/tests/stdlib/vector-mutations/std/vector.vive](../../surface/tests/stdlib/vector-mutations/std/vector.vive) |
| [surface/tests/resources/nominal-views/candidate.vive](../../surface/tests/resources/nominal-views/candidate.vive) |
| [surface/tests/resources/nominal-views/control.vive](../../surface/tests/resources/nominal-views/control.vive) |
| [surface/tests/iteration/readonly-count-helpers/candidate/application.vive](../../surface/tests/iteration/readonly-count-helpers/candidate/application.vive) |
| [surface/tests/iteration/readonly-count-helpers/candidate/std/vector.vive](../../surface/tests/iteration/readonly-count-helpers/candidate/std/vector.vive) |
| [surface/tests/iteration/readonly-count-helpers/control/application.vive](../../surface/tests/iteration/readonly-count-helpers/control/application.vive) |
| [surface/tests/iteration/readonly-count-helpers/control/std/vector.vive](../../surface/tests/iteration/readonly-count-helpers/control/std/vector.vive) |
| [surface/tests/iteration/readonly-count-helpers/focus-prefix-count.vive](../../surface/tests/iteration/readonly-count-helpers/focus-prefix-count.vive) |
| [surface/tests/iteration/readonly-count-helpers/focus-prefix-while.vive](../../surface/tests/iteration/readonly-count-helpers/focus-prefix-while.vive) |
| [surface/tests/inference/private-resource-views/candidate-view-hole.vive](../../surface/tests/inference/private-resource-views/candidate-view-hole.vive) |
| [surface/tests/inference/private-resource-views/candidate/application.vive](../../surface/tests/inference/private-resource-views/candidate/application.vive) |
| [surface/tests/inference/private-resource-views/candidate/std/vector.vive](../../surface/tests/inference/private-resource-views/candidate/std/vector.vive) |
| [surface/tests/inference/private-resource-views/conflicting-nominal.vive](../../surface/tests/inference/private-resource-views/conflicting-nominal.vive) |
| [surface/tests/inference/private-resource-views/control-explicit.vive](../../surface/tests/inference/private-resource-views/control-explicit.vive) |
| [surface/tests/inference/private-resource-views/control/application.vive](../../surface/tests/inference/private-resource-views/control/application.vive) |
| [surface/tests/inference/private-resource-views/control/std/vector.vive](../../surface/tests/inference/private-resource-views/control/std/vector.vive) |
| [surface/tests/inference/private-resource-views/default-mode-stays-refused.vive](../../surface/tests/inference/private-resource-views/default-mode-stays-refused.vive) |
| [surface/tests/inference/private-resource-views/edit-hole-stays-refused.vive](../../surface/tests/inference/private-resource-views/edit-hole-stays-refused.vive) |
| [surface/tests/inference/private-resource-views/other.vive](../../surface/tests/inference/private-resource-views/other.vive) |
| [surface/tests/inference/private-resource-views/public-hole-stays-refused.vive](../../surface/tests/inference/private-resource-views/public-hole-stays-refused.vive) |
| [surface/tests/inference/private-resource-views/scalar-cannot-satisfy-view.vive](../../surface/tests/inference/private-resource-views/scalar-cannot-satisfy-view.vive) |
| [surface/tests/inference/private-resource-views/std/vector.vive](../../surface/tests/inference/private-resource-views/std/vector.vive) |
| [surface/tests/inference/private-resource-views/unused-unresolved.vive](../../surface/tests/inference/private-resource-views/unused-unresolved.vive) |
| [surface/std/deque.vive](../../surface/std/deque.vive) |
| [surface/tests/stdlib/deque/application.vive](../../surface/tests/stdlib/deque/application.vive) |
| [surface/tests/stdlib/deque/std/deque.vive](../../surface/tests/stdlib/deque/std/deque.vive) |
| [surface/tests/stdlib/vector-replace/application.vive](../../surface/tests/stdlib/vector-replace/application.vive) |
| [surface/tests/stdlib/vector-replace/std/vector.vive](../../surface/tests/stdlib/vector-replace/std/vector.vive) |
| [surface/tests/concurrency/disjoint-byte-workers/source.vive](../../surface/tests/concurrency/disjoint-byte-workers/source.vive) |
| [surface/tests/concurrency/disjoint-byte-workers/control.vive](../../surface/tests/concurrency/disjoint-byte-workers/control.vive) |
| [surface/tests/concurrency/disjoint-byte-workers/host.c](../../surface/tests/concurrency/disjoint-byte-workers/host.c) |
| [surface/tests/concurrency/disjoint-byte-modules/worker.vive](../../surface/tests/concurrency/disjoint-byte-modules/worker.vive) |
| [surface/tests/concurrency/disjoint-byte-modules/source.vive](../../surface/tests/concurrency/disjoint-byte-modules/source.vive) |
| [surface/tests/concurrency/disjoint-byte-modules/host.c](../../surface/tests/concurrency/disjoint-byte-modules/host.c) |
| [surface/tests/inference/private-resource-view-results/named-candidate.vive](../../surface/tests/inference/private-resource-view-results/named-candidate.vive) |
| [surface/tests/inference/private-resource-view-results/bool-candidate.vive](../../surface/tests/inference/private-resource-view-results/bool-candidate.vive) |
| [surface/tests/inference/private-resource-view-results/named-control.vive](../../surface/tests/inference/private-resource-view-results/named-control.vive) |
| [surface/tests/inference/private-resource-view-results/bool-control.vive](../../surface/tests/inference/private-resource-view-results/bool-control.vive) |
| [surface/tests/inference/private-resource-view-results/scalar-candidate.vive](../../surface/tests/inference/private-resource-view-results/scalar-candidate.vive) |
| [surface/tests/inference/private-resource-view-results/scalar-control.vive](../../surface/tests/inference/private-resource-view-results/scalar-control.vive) |
| [surface/tests/inference/private-resource-view-results/std/vector.vive](../../surface/tests/inference/private-resource-view-results/std/vector.vive) |
| [surface/tests/inference/private-resource-view-results/candidate/application.vive](../../surface/tests/inference/private-resource-view-results/candidate/application.vive) |
| [surface/tests/inference/private-resource-view-results/control/application.vive](../../surface/tests/inference/private-resource-view-results/control/application.vive) |
| [surface/tests/inference/private-resource-view-results/candidate/std/vector.vive](../../surface/tests/inference/private-resource-view-results/candidate/std/vector.vive) |
| [surface/tests/inference/private-resource-view-results/control/std/vector.vive](../../surface/tests/inference/private-resource-view-results/control/std/vector.vive) |
| [core/Vive/Surface/Resident/Syntax.lean](../Vive/Surface/Resident/Syntax.lean) |
| [surface/tests/resources/resident-word-loans/control.vive](../../surface/tests/resources/resident-word-loans/control.vive) |
| [surface/tests/resources/resident-word-loans/candidate.vive](../../surface/tests/resources/resident-word-loans/candidate.vive) |
| [surface/tests/resources/resident-word-loans/core/ordered.vive](../../surface/tests/resources/resident-word-loans/core/ordered.vive) |
| [surface/tests/resources/resident-word-loans/core/early-adapter-drop.vive](../../surface/tests/resources/resident-word-loans/core/early-adapter-drop.vive) |
| [surface/tests/resources/resident-word-loans/core/parent-write.vive](../../surface/tests/resources/resident-word-loans/core/parent-write.vive) |
| [surface/tests/resources/resident-word-modules/candidate/source.vive](../../surface/tests/resources/resident-word-modules/candidate/source.vive) |
| [surface/tests/resources/resident-word-modules/candidate/std/vector.vive](../../surface/tests/resources/resident-word-modules/candidate/std/vector.vive) |
| [surface/tests/resources/resident-word-modules/control/source.vive](../../surface/tests/resources/resident-word-modules/control/source.vive) |
| [surface/tests/resources/resident-word-modules/control/std/vector.vive](../../surface/tests/resources/resident-word-modules/control/std/vector.vive) |
| [surface/tests/resources/resident-word-loops/candidate/source.vive](../../surface/tests/resources/resident-word-loops/candidate/source.vive) |
| [surface/tests/resources/resident-word-loops/candidate/std/vector.vive](../../surface/tests/resources/resident-word-loops/candidate/std/vector.vive) |
| [surface/tests/resources/resident-word-loops/control/source.vive](../../surface/tests/resources/resident-word-loops/control/source.vive) |
| [surface/tests/resources/resident-word-loops/control/std/vector.vive](../../surface/tests/resources/resident-word-loops/control/std/vector.vive) |
| [surface/tests/resources/resident-word-count/candidate/source.vive](../../surface/tests/resources/resident-word-count/candidate/source.vive) |
| [surface/tests/resources/resident-word-count/candidate/std/vector.vive](../../surface/tests/resources/resident-word-count/candidate/std/vector.vive) |
| [surface/tests/resources/resident-word-count/control/source.vive](../../surface/tests/resources/resident-word-count/control/source.vive) |
| [surface/tests/resources/resident-word-count/control/std/vector.vive](../../surface/tests/resources/resident-word-count/control/std/vector.vive) |
| [surface/tests/stdlib/vector-find-resident/candidate/application.vive](../../surface/tests/stdlib/vector-find-resident/candidate/application.vive) |
| [surface/tests/stdlib/vector-find-resident/candidate/std/vector.vive](../../surface/tests/stdlib/vector-find-resident/candidate/std/vector.vive) |
| [surface/tests/stdlib/vector-find-resident/control/application.vive](../../surface/tests/stdlib/vector-find-resident/control/application.vive) |
| [surface/tests/stdlib/vector-find-resident/control/std/vector.vive](../../surface/tests/stdlib/vector-find-resident/control/std/vector.vive) |
| [surface/tests/stdlib/vector-bool-queries/candidate/application.vive](../../surface/tests/stdlib/vector-bool-queries/candidate/application.vive) |
| [surface/tests/stdlib/vector-bool-queries/candidate/std/vector.vive](../../surface/tests/stdlib/vector-bool-queries/candidate/std/vector.vive) |
| [surface/tests/stdlib/vector-bool-queries/control/application.vive](../../surface/tests/stdlib/vector-bool-queries/control/application.vive) |
| [surface/tests/stdlib/vector-bool-queries/control/std/vector.vive](../../surface/tests/stdlib/vector-bool-queries/control/std/vector.vive) |
| [surface/tests/stdlib/vector-bool-queries/refusal/application.vive](../../surface/tests/stdlib/vector-bool-queries/refusal/application.vive) |
| [surface/tests/stdlib/vector-bool-queries/refusal/provider.vive](../../surface/tests/stdlib/vector-bool-queries/refusal/provider.vive) |
| [surface/tests/iteration/function-count-owner-limit/RawCaps.lean](../../surface/tests/iteration/function-count-owner-limit/RawCaps.lean) |
| [surface/tests/iteration/function-count-owner-limit/candidate/bag.vive](../../surface/tests/iteration/function-count-owner-limit/candidate/bag.vive) |
| [surface/tests/iteration/function-count-owner-limit/candidate/entry.vive](../../surface/tests/iteration/function-count-owner-limit/candidate/entry.vive) |
| [surface/tests/iteration/function-count-owner-limit/control/bag.vive](../../surface/tests/iteration/function-count-owner-limit/control/bag.vive) |
| [surface/tests/iteration/function-count-owner-limit/control/entry.vive](../../surface/tests/iteration/function-count-owner-limit/control/entry.vive) |
| [surface/tests/iteration/function-count-owner-limit/fences/bag.vive](../../surface/tests/iteration/function-count-owner-limit/fences/bag.vive) |
| [surface/tests/iteration/function-count-owner-limit/fences/count-one-owner-control.vive](../../surface/tests/iteration/function-count-owner-limit/fences/count-one-owner-control.vive) |
| [surface/tests/iteration/function-count-owner-limit/fences/count-two-owner-candidate.vive](../../surface/tests/iteration/function-count-owner-limit/fences/count-two-owner-candidate.vive) |
| [surface/tests/resources/resident-copied-returns/RawCertificates.lean](../../surface/tests/resources/resident-copied-returns/RawCertificates.lean) |
| [surface/tests/resources/resident-copied-returns/candidate/application.vive](../../surface/tests/resources/resident-copied-returns/candidate/application.vive) |
| [surface/tests/resources/resident-copied-returns/candidate/std/vector.vive](../../surface/tests/resources/resident-copied-returns/candidate/std/vector.vive) |
| [surface/tests/resources/resident-copied-returns/control/application.vive](../../surface/tests/resources/resident-copied-returns/control/application.vive) |
| [surface/tests/resources/resident-copied-returns/control/std/vector.vive](../../surface/tests/resources/resident-copied-returns/control/std/vector.vive) |
| [surface/tests/resources/resident-copied-returns/guard/candidate/application.vive](../../surface/tests/resources/resident-copied-returns/guard/candidate/application.vive) |
| [surface/tests/resources/resident-copied-returns/guard/candidate/std/vector.vive](../../surface/tests/resources/resident-copied-returns/guard/candidate/std/vector.vive) |
| [surface/tests/resources/resident-copied-returns/guard/control/application.vive](../../surface/tests/resources/resident-copied-returns/guard/control/application.vive) |
| [surface/tests/resources/resident-copied-returns/guard/control/std/vector.vive](../../surface/tests/resources/resident-copied-returns/guard/control/std/vector.vive) |
| [surface/tests/resources/resident-record-returns/candidate/application.vive](../../surface/tests/resources/resident-record-returns/candidate/application.vive) |
| [surface/tests/resources/resident-record-returns/candidate/std/vector.vive](../../surface/tests/resources/resident-record-returns/candidate/std/vector.vive) |
| [surface/tests/resources/resident-record-returns/control/application.vive](../../surface/tests/resources/resident-record-returns/control/application.vive) |
| [surface/tests/resources/resident-record-returns/control/std/vector.vive](../../surface/tests/resources/resident-record-returns/control/std/vector.vive) |
| [surface/tests/resources/scalar-reference-residents/Core-control-fixed.vive](../../surface/tests/resources/scalar-reference-residents/Core-control-fixed.vive) |
| [surface/tests/resources/scalar-reference-residents/Core-early-key-home-fixed.vive](../../surface/tests/resources/scalar-reference-residents/Core-early-key-home-fixed.vive) |
| [surface/tests/resources/scalar-reference-residents/candidate/application.vive](../../surface/tests/resources/scalar-reference-residents/candidate/application.vive) |
| [surface/tests/resources/scalar-reference-residents/candidate/std/hashmap.vive](../../surface/tests/resources/scalar-reference-residents/candidate/std/hashmap.vive) |
| [surface/tests/resources/scalar-reference-residents/control/application.vive](../../surface/tests/resources/scalar-reference-residents/control/application.vive) |
| [surface/tests/resources/scalar-reference-residents/control/std/hashmap.vive](../../surface/tests/resources/scalar-reference-residents/control/std/hashmap.vive) |
| [surface/tests/stdlib/deque-get/candidate/application.vive](../../surface/tests/stdlib/deque-get/candidate/application.vive) |
| [surface/tests/stdlib/deque-get/candidate/std/deque.vive](../../surface/tests/stdlib/deque-get/candidate/std/deque.vive) |
| [surface/tests/stdlib/deque-get/control/application.vive](../../surface/tests/stdlib/deque-get/control/application.vive) |
| [surface/tests/stdlib/deque-get/control/std/deque.vive](../../surface/tests/stdlib/deque-get/control/std/deque.vive) |
| [surface/std/hashmap.vive](../../surface/std/hashmap.vive) |
| [surface/tests/stdlib/hashmap/application.vive](../../surface/tests/stdlib/hashmap/application.vive) |
| [surface/tests/stdlib/hashmap/std/hashmap.vive](../../surface/tests/stdlib/hashmap/std/hashmap.vive) |
| [surface/tests/stdlib/hashmap-remove/application.vive](../../surface/tests/stdlib/hashmap-remove/application.vive) |
| [surface/tests/stdlib/hashmap-upsert/application.vive](../../surface/tests/stdlib/hashmap-upsert/application.vive) |
| [surface/tests/stdlib/hashmap-membership/application.vive](../../surface/tests/stdlib/hashmap-membership/application.vive) |
| [surface/tests/stdlib/hashmap-capacity/application.vive](../../surface/tests/stdlib/hashmap-capacity/application.vive) |
| [surface/tests/stdlib/hashmap-clearing/application.vive](../../surface/tests/stdlib/hashmap-clearing/application.vive) |
| [surface/tests/stdlib/deque-reserve/application.vive](../../surface/tests/stdlib/deque-reserve/application.vive) |
| [surface/tests/stdlib/vector-edits/application.vive](../../surface/tests/stdlib/vector-edits/application.vive) |
| [surface/tests/stdlib/deque-edits/application.vive](../../surface/tests/stdlib/deque-edits/application.vive) |
| [surface/tests/stdlib/deque-remainder/application.vive](../../surface/tests/stdlib/deque-remainder/application.vive) |
| [surface/tests/stdlib/bytes-comparison/application.vive](../../surface/tests/stdlib/bytes-comparison/application.vive) |
| [surface/tests/stdlib/hashmap-remove-entry/application.vive](../../surface/tests/stdlib/hashmap-remove-entry/application.vive) |
| [surface/tests/stdlib/search-provider/application.vive](../../surface/tests/stdlib/search-provider/application.vive) |
| [surface/tests/stdlib/hashmap/WordPropertyTransport.lean](../../surface/tests/stdlib/hashmap/WordPropertyTransport.lean) |
<!-- sources:end -->

## Qualification notes

The [captured-root ordering composition](../../surface/tests/host-ordering/captured/README.md) additionally replays those
same36 stable histories using explicit leading captures:180 Reference/360 safe
native observations. Public API is unchanged; eager root selection differs from
uncaptured callbacks, and the Source adds nine tokens. This adds no rule, Core/ABI
change, whole-agent efficiency result or edition increment.

The additive [direct-field ordering composition](../../surface/tests/host-ordering/fields/README.md) replays all36
original stable histories with the existing public Reply API. It changes no
language rule or contract revision. Repeated callbacks, trap/ordinary-error and
full-word limits remain distinct; this is not full ordering/native parity or a
minimum whole-agent cost result.


This reference describes the implemented Core language and the separately identified API/model profiles at the recorded source revision. It is paired with the [Surface specification](../../surface/spec/SPEC.md). Surface's broader grammar remains a candidate; its scalar-0 development compiler now emits ordinary Core source for a bounded scalar subset. The two documents share contracts, not a claim that all Core profiles already form one source language.

The scalar-0 connector uses existing public `check-exe`, reference execution and `nativeC` entrypoints without changing Core implementation or semantics. It binds inputs in a generated standalone entry, emits checked domain guards and transports a Surface scalar trap through a private terminal failure path. Its native correctness tests use Core observation JSON; they do not establish a dynamic library ABI, resource admission, an end-to-end proof or compact production deployment. Read the [implemented profile](../../surface/spec/SPEC.md#implemented-scalar-development-profile) and [independent integration evidence](../../docs/spec/results/surface-scalar.json).

Surface's bounded [serial count statement](../../surface/spec/SPEC.md#vc-002)
uses ordinary Core slots, comparisons, checked domain guards, branches and word
addition. Its fresh endpoint snapshot and separate continue latch require no
new Core instruction, calling convention or ABI. A nominal zero-based count
does not authorize a host-storage access: the called accessor retains its own
checked bounds and ordinary refusal. Surface's original scalar profile excludes
failure scopes and builtin byte/word mixtures; S-ITER-002 separately adds bounded
synchronous owner composition. Existing Core resource,
storage and theorem boundaries remain unchanged; the source-level increment
argument does not establish native refinement. A separate
[finite Source-to-Core replay](../../surface/tests/count-iteration/README.md)
passes 60 histories, 240 Reference / 480 native observations and 37 refusals at
Source `9c49a7393` / actual Core build `0e10d74fa`, with an explicit 16 MiB Rust
compiler-thread stack setting. Default-stack compilation remains open. These
recorded pins do not qualify the later owner/count extension or Core changes
automatically or expand any theorem's scope.

Surface's unit-latch optimization removes only its own redundant post-increment
domain check after a strict header with an isolated immutable index and captured
guarded bound. Core still performs ordinary wrapping word addition; its checker
does not certify the Surface range argument. Entry, endpoint, expression and
selected provider/finalizer guards remain Surface obligations. The two
[arithmetic lemmas](../../surface/tests/count-iteration/latch/Bounds.lean) do not
prove those frontend premises or native correspondence. This changes no Core
instruction, callable signature, resource rule or host authority. The instruction
budget remains unchanged; fewer generated lines may avoid that implementation
limit, and fixed Reference-fuel outcomes need not be identical. The independent
guarded baseline and changed-output qualification remain separate evidence.

Surface [S-ITER-005](../../surface/spec/SPEC.md#s-iter-005) projects an admitted
restrictive count cap C only onto actual count-bearing function bodies, including
checked closed numeric instances. Their effective limit is min(global G,C);
non-count callers retain G even when they call a counted helper. Facts are
recomputed from each actual statement body, not names/cached flags or transitive
callee classification. Without restrictive C, the existing global limit applies.

Normal Frontend G=4 and profile-relative C preserve the existing standalone
implicit four-owner count route and opaque/imported count cap1. The special
single-count-owner failure route still has global G=1. Explicit raw limits cannot
be raised by C, even if C>G. Global count lexical/family/mode/scope/pending and
all backedge/provider/readonly rules remain unchanged; this is not whole-profile
reachability selection. The [cap cohort](../../surface/tests/iteration/function-count-owner-limit/QUALIFIED.md) records actual refusal
fences separately from ten reused runtime contexts. No Model/lowering/Core/ABI,
count semantics, native theorem or performance change is introduced.

Surface [S-ITER-004](../../surface/spec/SPEC.md#s-iter-004) extends the bounded
opaque-module count-helper gate from retained edit to one retained ordinary view
formal. Existing canonical family/finalizer/signature/partition/scope/budget and
one-owner checks remain. No active-loop acquisition, take, failure scope,
pending/owning transition or broader borrowing authority is added. Whole typed
Source ownership and complete Core admission remain necessary after lexical
profile admission; readonly forwarding and temporary-reference drop are unchanged.

Count endpoints still snapshot once and share their exact zero-based nominal
with the immutable index. No collection-length fact is inferred. The
[ten-history cohort](../../surface/tests/iteration/readonly-count-helpers/QUALIFIED.md) distinguishes reached ordinary read refusal
from early return before later invalid work. MAX early-return inputs are finite
observations, not MAX-extent execution or termination proof. Existing control
flow/calls/slots suffice; Core, grammar, lowerer and native ABI do not change.
Original edit-count and while-search pins remain separate.

Surface [S-ITER-002](../../surface/spec/SPEC.md#s-iter-002) composes its existing
count AST with ordinary synchronous Source owners and selected consuming
terminals. Its standalone implicit one-family extension admits up to four;
explicit-instance and imported opaque counted functions retain one; S-ITER-005
separately preserves the ordinary budget of non-count callers. The new
[counted packet](../../surface/tests/resources/count-four/CONTRACT.md) has frozen independent histories and passes 24 Reference/48 native observations
at `330b8ab8a`,159 expected statuses and runner/supervisor exit0. A separately
admitted route mutation keeps values/custody but fails exact events. Exact continuing custody, terminal function exits, zero-trip cleanup
and inherited acquisition context lower through existing Core calls, slots,
branches and finalizers. Core admission and both ordinary exit masks remain
required. Source-visible acquisition analysis grants no provider purity or
general native lifecycle proof. No Core instruction, ABI or implementation
changes; the existing source review remains applicable to this boundary.
The [preimplementation controls](../../surface/tests/resources/count-iteration/README.md)
pass their Source/provider/API prerequisites. The subsequent
[finite committed replay](../../docs/research/results/surface-count-resource/runtime-summary.json)
passes at Source `df1622d50` / actual Core `a60355743`: 75 histories, 300 client
Reference observations plus three adapter controls, 900 native observations,
108 retired builds and 45 Source refusals. Scripted Reference words and native
FILE/token observations remain separate. The separately informed alias/product,
wrong-program and normal-tool checks retain their own pins and do not enlarge
that frozen corpus. These results change no Core theorem or native trust boundary;
complete source/agent costs, broader resources and performance remain open.

Surface's R3 [counted-instance extension](../../surface/tests/collections/counted/CONTRACT.md)
combines its serial loop with the existing closed word-instance binding. Checked
Core calls still require the exact selected owner type, public target, argument
occupancy and terminal consumption on both ordinary exits. Buffer growth may
allocate inside a provider; Source-visible acquisition inside an active loop
remains excluded. This requires no Core instruction, ABI, implementation or
source-review change. The separate [finite qualification](../../docs/research/results/surface-count-instances/summary.json)
passes 142 Reference / 426 native observations per Python mode with both emitters,
plus admitted wrong-Core controls and a separately classified exact edited
client. The while control, original 32 histories, seven additions and edited
reuse remain distinct.
No new theorem, performance, size or token claim follows.

Surface [S-TOOL-002](../../surface/spec/SPEC.md#s-tool-002) projects checked
package callable contracts from source directories and root artifacts after
normal admission. Every logical module is decoded/preflighted before selecting
root-package public Surface members or numeric schemes; canonical origin keys,
required definitions and private-finalizer exclusions remain enforced. A selected
physical/Core-only export is outside this logical adapter and refuses; the
existing Source procedure-signature query remains its separate route.

The compact report preserves logical names, binders, modes, result contracts,
origin and import/expression hints without required body text or native symbols.
Nonempty admitted effects remain visible caller obligations. Source monomorphic
reports use checked effects, including private transitive requirements; empty
compact keys remain omitted and canonical API annotation semantics are unchanged.
Existing frames, call checking, package cache identity and native authority remain
unchanged. No Core instruction, ABI, generic native entry or theorem is added.
See [qualification](../../surface/tests/queries/package-signatures/QUALIFIED.md) for exact pins and pending checks.

Surface [S-INFER-007](../../surface/spec/SPEC.md#s-infer-007) permits numeric
templates to return unshadowed intrinsic Bool under existing private, public
Source and required package profiles. Numeric request inference and fixed Bool
expression type remain separate; Bool context cannot select T or create a
numeric default. Lexical binder Bool priority, exact nominal instance keys,
finite budgets and closure/effect/custody checks remain authoritative.

Checked predicate-result metadata may supply an existing S022 match-arm Bool
anchor without speculative instance requests. Ordinary checking still determines
numeric T and checks every demanded body, including unselected arms. Required
package definitions and query/API schema use existing paths; consumer physical
names, local routing and logical cache invalidation remain. No Core instruction,
ABI, new native Bool/generic entry, resource authority or theorem is added. The
[qualification](../../surface/tests/inference/numeric-predicates/QUALIFIED.md) keeps concrete word-wrapper observations
separate from the predicate's Source-level intrinsic Bool contract.

The maintained [Surface std.order](../../surface/std/order.vive) library uses
ordinary exact-nominal numeric schemes and existing checked concrete workers.
Its min/max and comparison/range functions introduce no Core primitive or ABI.
[Application qualification](../../surface/tests/stdlib/order/QUALIFIED.md) keeps
signed/unsigned/range/refusal observations finite and separate from the modeled
machine theorem.

Surface [S-INFER-006](../../surface/spec/SPEC.md#s-infer-006) adds intrinsic
Bool value auxiliaries to required package numeric definitions, using existing
Source closed-auxiliary checking. Numeric binder positions remain unchanged;
results stay exactly the binder except for S-INFER-007 intrinsic Bool predicates.
A binder named Bool retains lexical priority. Bool
values do not add instance-key dimensions, numeric defaults, payload fields or
native generic entries. Other type/helper/import/provider/effect/owner/view
closures remain excluded from this transport.

Required definition validation, exact nominal checks, consumer physical names,
local unit routing, existing logical dependency freshness and Core/native guards
remain authoritative. The [qualification](../../surface/tests/inference/package-bool-auxiliaries/QUALIFIED.md) distinguishes
Source controls and artifact/consumer checks. Its concrete two-input wrappers
compute Bool internally; they do not qualify a new raw native Bool parameter.
No Core instruction, ABI, authority or theorem changes.

Surface [S-INFER-005](../../surface/spec/SPEC.md#s-infer-005) transports a
self-contained pure all-T numeric definition as required logical package
interface content, with only the S-INFER-006 intrinsic Bool input and
S-INFER-007 fixed intrinsic Bool result extensions. The ordinary Source parser/preflight revalidates each row's
name, canonical declaring origin and definition before demand; optional summaries
or disabled concrete body publication do not remove it. Multiple rows and
independent ordinary types/members may coexist, but each row contains only its
one supported definition. Existing helper/import/provider/effect, non-Bool
auxiliary, other non-binder result and owning/view closures remain excluded from this
transport.

Consumers instantiate exact checked concrete Source bodies with consumer-specific
physical worker names in local source units. Canonical scheme identity is
preserved; original generic definitions gain no native entry. Existing Core
calls, guards, symbols and ABI admission remain authoritative. Required authored
bytes participate in the existing logical module dependency/cache mechanism, so
body-only edits refresh dependent instances despite unchanged headers. This adds
no Core instruction, runtime generic representation, grant or theorem. The
[qualification](../../surface/tests/inference/package-numeric-schemes/QUALIFIED.md) separates actual codec/Reference checks from
native, joint-link and same-cache qualification.

Surface [S-INFER-009](../../surface/spec/SPEC.md#s-infer-009) extends only S008's
private view-type inference eligibility to explicitly declared scalar leaves
(including Bool) and nonempty flat named Source sums with scalar payload leaves.
Nullary alternatives remain ordinary values. Owning carriers, record/nested/
borrowed/host/view results stay excluded. Exact prebody resource/finalizer facts,
readonly and original private/mode/annotation/profile authority remain unchanged.
The selected finalizer still requires its own scalar Result contract.

The [Count/Bool/Search study](../../surface/tests/inference/private-resource-view-results/QUALIFIED.md) reuses existing vector-find input
contexts under explicit/inferred helper treatments; it does not create new
independent histories or widen result/mode/public/count/generic inference. No
Core language/instruction/ABI, resource operation, runtime metadata or native
proof changes; original S008 pins retain separate scope.

Surface [S-INFER-008](../../surface/spec/SPEC.md#s-infer-008) may resolve one
private explicitly view-mode resource type hole before ordinary body inference
and numeric defaults. The exact Source resource/finalizer and prepared ordinary
carrier must already be determined by existing monomorphic discovery. Eligibility
requires an ordinary private nongeneric Source body, an explicit scalar Result
in the original cohort (or S009's separately admitted explicit result forms),
no authored effects and only scalar value inputs beside the view hole. Original
public visibility remains authoritative after linking.

This changes typed Source discovery, not Core transport. The original view mode,
formal token and omitted annotation stay intact; count-profile permission cannot
be manufactured by filling the AST. Exact Source identities, ordinary owner/
signature/scope/budget checks, readonly forwarding and reference-drop obligations
remain. Existing complete Core admission still verifies the concrete graph. The
[bounded qualification](../../surface/tests/inference/private-resource-views/QUALIFIED.md) records actual control/candidate scope;
no public/mode/result inference, Core instruction/ABI or native theorem is added.

Surface [S-INFER-004](../../surface/spec/SPEC.md#s-infer-004) may also resolve
one omitted private scalar result contract during watched signature discovery,
before normal body checking. Eligible ordinary monomorphic bodies have scalar
value parameters and no authored effects. Every caller/return retains one exact
nominal identity; unresolved, conflicting and recursive cases still refuse.
Public/provider/generic and non-scalar contracts remain explicit, and existing
explicit interface inheritance is unchanged. Numeric literals and a surrounding
conversion cannot invent an omitted private result domain.

A ground result discovered before checking may serve the existing bounded
S-OUTCOME-022 helper lookup; the match scan does not infer or revisit that body.
Edits must refresh private signatures/dependents despite an unchanged public
API. Fully resolved Source signatures lower through existing concrete Core
calls, word guards and admission. No Core instruction, ABI, grant, ownership
profile, theorem or performance guarantee changes. See the separate
[qualification](../../surface/tests/inference/private-scalar-returns/QUALIFIED.md) for actual pins and unrun work.

Surface's private scalar and exact copyable-outcome input inference resolve nominal source contracts before emission. Selective Surface API retrieval changes only the returned source-contract summary. Neither feature changes Core source types, admission, range-guard obligations, callable word ABI or theorem boundaries; no Core implementation change is required.

Surface [S-INFER-003](../../surface/spec/SPEC.md#s-infer-003) separately
instantiates explicit numeric-domain templates and canonically public Source
schemes into ordinary closed checked Source functions. Public scheme headers
remain separate Source API metadata, with unused dependent body typing explicitly
deferred after name/type/call/purity/cycle preflight; every demanded body is
checked. Private unused templates retain their refusal. Explicit value parameters may use the binder or a
closed Bool/numeric-domain contract. Each occurrence has a fresh numeric T cell
only for binder positions and binder-dependent results; S-INFER-007 predicate
results have a separate fixed intrinsic Bool cell. Closed auxiliary cells keep their own
exact contracts and ordinary name/type checks. Instance keys remain defining
declaration plus nominal T, and exact identity survives equal bounds. The original call graph remains acyclic with depth 12,
and every requested body is checked under its own closed domain. Explicit
ordinary callee headers and reachable pure ordinary Source authority remain
required. Numeric templates additionally admit scalar-payload Result expression
intermediates and ordinary helper returns; helper parameters remain scalar.
All match-arm calls, lexical scopes and cloned nodes are accounted, including
unselected arms. The complete pure-callee closure still rejects external
providers, annotated effects, named sums, records, non-scalar Result payloads
and outcome helper parameters. Public zero-instance scheme preflight checks
lexical/call/purity authority while dependent typing remains deferred. This
changes no Core instruction or ABI, and does not admit generic outcome entries.
Concrete native APIs, guards, inline/shared workers and native word
transport are unchanged; Source scheme/header metadata grants no native entry.
S-INFER-005 separately admits required self-contained all-T package definitions,
with only S-INFER-006 intrinsic Bool auxiliaries and S-INFER-007 fixed Bool results;
other compiled-package/archive scheme closures remain excluded. This adds no Core
instruction, representation, ABI, generic
native entry, grant or theorem. It is separate from Core physical generic word
instances and does not infer cross-nominal body sharing.

At implementation/tools `e0d146031`, the all-five build exits 0 in 48.872473 seconds and 56 focused methods exit 0 (4.158 unittest seconds). At runtime source `5b8a7974d` with the same tools and frozen packet `4fb0b92e7`, all 108 commands exit 0, with 28 Reference and 56 native observations across seven independent histories, both call modes and O0/O2. Sixteen owned executables are retired. Four histories select values; three invalid-input histories qualify existing export guards, not selected-body arithmetic traps. Public zero-instance admission and negative preflight cases are Source checks, not runtime generic proof. A separate fresh full at `5b8a7974d` with compiled `e0d146031` passes 2,946 methods with zero failures/errors/skips: actual test and supervisor exits 0, 368.463 unittest seconds / 371.337999 supervisor seconds. Its per-test ledger is retained. This does not establish the cause of the historical incomplete run under #459, whose original receipt remains unchanged.
See the [Result-template qualification](../../surface/tests/inference/numeric-template-matches/QUALIFIED.md).
Finite histories do not establish general native refinement, resource custody,
whole-agent token gains or performance.

The initial budgets are 16 instances/template, 64/checked graph, 16384 cloned syntax
nodes and 4096 requests, charged before the associated work. Inspection records
closed-instance origins; context keeps one authored template body, not a source
copy per clone. S-INFER-001/S-INFER-002 stay monomorphic. The original scalar Core
provider-control S_LIBRARY refusal and additive Result-protocol correction,
original generic forecasts and phaseA parsing/fail-closed qualification remain
separate. First 2cc build exit 0/285.035348s and failed focused 17 fixture assumptions
remain distinct from corrected b427 build exit 0/69.056237s and 60 methods exit 0 at fb406.
Two request methods exit 0/0.145s and four other-budget methods exit 0/0.118s qualify finite API boundaries.
At 9d626/tools b427, corrected runtime passes 297 commands, 15 selected API queries,
48 Reference/96 native observations over eight literal histories repeated across
three treatments/modes/O0/O2; 60 executables retire 983040 allocated bytes. Full 2906
passes with exit 0 at the same source (503.850 unittest/507.850423043 supervised seconds).
The first receiver's whole-module API assumption fails before Reference/native;
Core control's auxiliary private Code and full-module differences remain exposed.
Original-template callable/rich-context entry still refuses; the ordinary
Source editor separately qualifies authored body validation/publication/stale
revision/exact restore through two methods at 628909/tools a674, without edited-
min runtime credit. Private package implementation definitions reuse the same
closed-instance Pipeline and retain lexical binder/privacy; interface/public
templates remain excluded. Source instance identity is encoded only for private
physical Core worker names. The first dcab build exit 0/77.488262s and two physical-
identifier failures in focused 19 remain separate from corrected d07 build exit 0/
10.147651s and 19 pass exit 0/1.179s. At e278/tools d07, the package gate passes 22 commands/
10 Reference observations across same-cache cold/warm/body/caller-domain/shadow/
restore, then retires two caches with 1695744 allocated bytes. No native package,
archive, cache-corruption or new full-suite claim follows. The full 2906 pin is
standalone 9d626, not these package/editor/later-Core changes. No SDK/native proof,
size/performance or whole-agent result follows. See the [standalone evidence](../../docs/research/results/private-numeric-templates-linux-20261117.json)
and [package evidence](../../docs/research/results/private-template-packages-linux-20261117.json).

Surface also offers explicit shared scalar-procedure emission for callable entries. It uses existing typed Core calls, distinct copied argument slots and checked success/failure continuations. The public word ABI and Core admission are unchanged. Sharing source bodies does not guarantee native sharing; [measurements](../../surface/CALL_SHARING.md) retain both improvements and regressions. No Core implementation or theorem changes are implied.

Surface's local S-LIBRARY-004 connector selects existing read-only Core spans
through explicit `Words` parameters. The carrier's full unsigned-64 contents do
not widen Surface scalar domains or certify narrower element validity. Existing
span calls, `HostInput.span`, pointer/element-count C transport and publication
rules remain unchanged. In particular, direct host refusal hides internal error
fields; a checked caller must capture them before publishing a Source outcome.
Its [bounded full-flow qualification](../../surface/tests/libraries/word-spans/README.md)
now records Source/Core/Reference/native, host, editor and counterexample gates
separately from the earlier Core-only controls. The existing Core operation/ABI
and proof boundaries remain unchanged; finite integration is not a new native
refinement theorem or production syntax freeze.

Surface S-LIBRARY-015 projects readonly Words provider windows through existing
local span.open/call/drop operations; Core bracket actuals remain byte-only.
Surface checks ordered geometry before later arguments and creates the child
only after they finish. Its retained outcome adapter drops the child on both
ordinary provider exits before payload guards/parent reuse, and leaves no child
on open failure. Span origins, host ABI and readonly duties remain unchanged;
no Core source/instruction/ABI/review-lock change is selected. The
[window study](../../surface/tests/libraries/word-spans/windows/README.md) separates
Core-only open refusal, reused controls and Source/native observations. Fault
unwinding and general native refinement remain outside these finite gates.

Surface S-LIBRARY-016 applies the same existing span operations to ordinary
Source helpers. Its private checked frame retains flattened copyable inputs and
live output carriers on both helper exits, releases the child, and propagates
the selected edge without outcome decoding. Nested windows use immediate-parent
coordinates. A helper's encoded Result.Err is ordinary success; a domain trap
is the helper error edge. Affected inline requests use actual shared procedures.
The [helper gate](../../surface/tests/libraries/word-spans/helpers/README.md)
separates historical adoption and provider-free/reused controls. Core source,
grammar, ABI and reviewed lock remain unchanged; ordinary cleanup supplies no
new Fault-finalization or native-refinement theorem.

Surface S-LIBRARY-017 composes those Words windows through two explicit-wrapper
Source modules. Complete original/current Linked authority and canonical public
types are Surface admission obligations. Core still receives the same existing
span operations and checked helper/provider frames, with no source/instruction,
grammar, ABI or reviewed-lock change. The [module study](../../surface/tests/libraries/word-spans/modules/README.md)
reuses the earlier numerical histories and Core baseline explicitly; new module
integration observations establish no new native-refinement or Fault theorem.

Surface S-MODULE-008 derives whole-root readonly Words aliases from exact public
defined Source targets. It keeps the root unbound, inherits target order/access
and checks literal scalar contracts and current original/Linked authority. Its
generated calls use existing typed span/word transport, including scalar inputs
before the span; no Core source, operation, ABI or reviewed-lock changes. The
[alias gate](../../surface/tests/libraries/word-spans/forwarding/README.md) separates
reused alias/explicit tapes from new holdouts and retains its interrupted first
qualification. Surface S-MODULE-009 separately admits aliases for the bounded
window libraries after actual-target validation, including before generated
signatures. The [window alias gate](../../surface/tests/libraries/word-spans/window-forwarding/README.md)
retains exact earlier refusal Sources as separately adopted positives. Existing
provider/helper frames and span operations remain unchanged, including shared
frames for affected inline requests, relative coordinates and ordinary cleanup.
No Core source, grammar, operation, ABI or reviewed-lock change is needed; reused
numerical histories add no Core baseline or native/Fault theorem.

Surface S-LIBRARY-018 maps explicit
numeric-domain projections of incoming Words to existing `span.load`/`span.len`
and scalar guards. The element count remains in words; loading does not promise
that unselected elements fit the selected Source domain. Bounds/domain failures
take the ordinary Source trap edge without publication. Existing helper frames
retain child cleanup and parent restoration; no Core source, operation, grammar,
ABI or reviewed-lock change or new native theorem follows.

Surface S-LIBRARY-019 uses existing `bytes.load`/`bytes.len` on exact incoming
bytes/mutbytes carriers for explicit-domain scalar reads/counts. Source checks
normal-profile identity, independent index contracts and selected-result guards.
Edit-root reads are snapshots; existing readonly reborrow/window frames and
parent restoration remain unchanged. Provider ordinary errors, including zero,
keep preceding writes; later Source traps do not imply rollback. Named outcome
and builtin Result tag encodings retain their separate existing contracts. The
[byte projection gate](../../surface/tests/libraries/byte-values/CONTRACT.md)
adds no Core source/operation, grammar, host ABI, allocator or reviewed-lock
change. Its old Words emission/API comparison is compatibility evidence, not a
new Core numerical baseline or native/Fault theorem.

Surface S-LIBRARY-020 lowers direct normal edit-Bytes indexed assignment to
existing `bytes.store`. Source snapshots and guards the index before evaluating
the RHS, then directs the store failure edge to its modeled trap. This preserves
Core's bounds/byte-width refusal and prior-write visibility; no Core operation,
source, grammar, ABI, reviewed-lock or native theorem change is introduced.

Surface S-ITER-001 also permits zero-based count domains through the existing
unsigned-word maximum. Its immutable index, captured bound and strict header
justify the existing unit latch without wrapping; body/endpoint guards remain.
This changes Surface admission only. Core word arithmetic, source/ABI and
reviewed lock are unchanged. High-bound early exits and separate Core last-word
probes do not establish a full Source/native loop theorem or termination.

Surface S-MODULE-010 composes provider-free Source byte/value modules in an
entry-rooted acyclic graph. Source verifies complete original/Linked partitions,
visibility and exact single-root modes before using the existing Core procedures,
frames and readonly adapters. Shared diamonds and domain-only dependencies add
no Core operation, source grammar, word/view ABI or native theorem. Bound-Core,
resource/host and forwarding graphs retain their separately admitted profiles.

Surface S-MODULE-011 extends Source-only readonly Words helper-window composition
to complete rooted module graphs, and its S-LIBRARY-044 provider-leaf extension
admits one import-free provider-owning library with private readonly-words
prototypes in composed graphs. Source revalidates original/Linked inventory,
visibility, exact view modes and graph budgets. Existing span frames preserve
relative windows, parent restoration and trap cleanup; Core source, operations,
ABI and reviewed lock are unchanged. Bound-provider/forwarding profiles retain
their separate restrictions. Surface S-ITER-003 composes ordinary count loops with
readonly Words in complete owner-free all-Source graphs, standalone modules, or
graphs admitted through the provider-leaf extension. The same span loads, exact conversions, guarded branches and child-frame
restoration apply; counts do not imply a span-length bound. No Core source,
operation, ABI or review-lock change and no native correspondence proof follow.

Surface S-RECORD-004 composes standalone scalar/Bool-leaf record snapshots with
explicit byte roots and existing Source-only record outcomes. Record words remain
ordinary private value slots; byte roots/reborrow frames keep their existing
capabilities and trap cleanup. Header values retain no descriptor or parent loan.
Scalar wrappers and native Source-only record refusal are unchanged. This adds
no Core grammar, operation, physical ABI, record host transport or reviewed-lock
change, and no native correspondence theorem.

Surface S-RECORD-005 carries those same copyable record words through complete
all-Source byte module DAGs. Record/domain public closure and canonical nominal
identity are Source obligations; private record/value helpers reuse existing Core
word slots and checked byte frames. This adds no Core source/operation/ABI, native
record host layout, cross-module nested record layout or reviewed-lock change.
Provider/forwarding/resource/host profiles and native proof boundaries remain.

The separate [word-search comparison](../../surface/tests/algorithms/word-search/README.md)
uses the existing Core stdlib lower/upper-bound routines as its control. The
Source-owned policy adds no Core behavior; sortedness remains a workload premise.

Surface S-LIBRARY-006 additionally translates one-hop checked word/Bool fields
from explicit incoming roots into existing `field`, domain guards and typed Bool
conversion/clearing operations. Source requires an immediate numeric domain
conversion for raw words. Actual Rust Host callbacks retain their observable
read order; read-only types grant no purity or stable-value assumption. The
public host entry keeps its by-value status/result carrier, including inactive
zero on failure rather than a caller-output sentinel. The
[finite host-field gate](../../surface/tests/host-fields/README.md) separates
Reference values from safe/raw native and dynamic callback observations. No Core
source, ABI, admission or theorem changes; no native correctness or physical-load
claim follows.

Surface S-LIBRARY-007 composes those reads through exact typed host-record
locals, clearing intermediate handles in reverse order before domain guards.
Each Source occurrence retains its full root-to-leaf callback sequence; no child
cache or getter purity is implied. Existing host operations, reference inputs
and Rust call-scoped child borrows provide the boundary. The
[finite nested-path gate](../../surface/tests/host-fields/paths/README.md) is
separate from Source-only recursive-schema/depth admission. No Core source,
visibility, ABI, lifetime theorem or native refinement changes.

Surface S-LIBRARY-008 uses existing typed host-slice `len` and checked `get`
with at most one indexed host-record element per Source path. Receiver callbacks
precede index evaluation; index traps/get refusal clear the live prefix, and
successful handles reverse-clear before terminal guards. Get refusal becomes a
modeled Source trap, not a successful fallback. Contextual u64 literal positions
add no Source numeric default. The [finite slice gate](../../surface/tests/host-fields/slices/README.md)
separates actual original-object Reference/native evidence from Source-only
literal/loop controls. Core source, ABI, visibility, source-review lock and
proofs are unchanged; backing validity and native correspondence retain their
existing trusted boundaries.

Surface S-LIBRARY-009 compares two checked host text paths through existing
`str-eq`. Each operand retains bounded record/text gets; left evaluation completes
before right. Right failure clears the combined live prefix, and both comparison
edges reverse-clear handles before Source Bool publication. Unequal is ordinary
false, distinct from a failed entry. Valid UTF-8 compares exactly, without
normalization. The [finite text gate](../../surface/tests/host-fields/text/README.md)
adds no Core/parser/ABI/source-lock or theorem change. Its retained JSON surrogate
input counterexample is a pinned-tool interoperability issue, not native text
semantics or an upstream fix. Host backing and native correspondence retain
their existing trust boundaries.

Surface S-LIBRARY-010 captures exact host-record/slice field descriptors in a
leading function prefix. Existing typed fields/clear/local frames suffice; Source
uses a distinct internal capture kind and no public/escaping host value. Its
persistent roots survive expression and loop cleanup. Normal callee return clears
only its own captures; traps settle LIFO before the caller continuation. The
[finite capture gate](../../surface/tests/host-fields/captures/README.md) separates
Core-manual dynamic traces from accessor stable-value controls. No Core source,
ABI, source-review lock or theorem changes; backing validity/native rendering
retain their existing trusted boundaries.

Surface S-LIBRARY-011 extends leading capture initialization with one checked
host-record selection. Each successful initializer installs its own failure
settlement, so later index/get failure clears current temporary receivers before
earlier captures LIFO, without clearing the vacant destination. Existing typed
get/field/clear/frame admission suffices. The [indexed gate](../../surface/tests/host-fields/captures/indexed/README.md)
keeps exact Core-manual traces separate from accessor stable values; Source-only
trailing-slice/scalar-index controls add no native claim. No Core source, ABI,
review lock or theorem changes; native rendering/backing retain their trust boundary.

Surface S-NUMERIC-001 now checks ordinary named nonnegative domains through the
existing full unsigned word transport. Carry and high-product guards precede
publication/domain checks; existing mul/mulhi/unsigned comparisons suffice and
proven narrow lowering stays unchanged. The [finite numeric gate](../../surface/tests/numeric/full-word/README.md)
separates pure public C result-pointer observations from captured Rust by-value
carriers and confirms both integer-product runtime paths. S-TOOL-001 encodes large
Surface tool values as decimal strings before API hashing; raw Core observation
JSON, C/Rust ABI, source and review lock remain unchanged. No new Core/native theorem
or wider count/capacity/resource permission follows.

Surface S-NUMERIC-005 uses the same word carrier for a bounded pure-scalar signed
slice. Existing xor/and/add/sub/unsigned comparisons suffice for sign-biased
ordering, checked overflow and cross-sign conversion guards; negative values
travel modulo2^64. No Core instruction, C signed ABI, source lock or trust grant
changes. Surface CLI decoding is separate from raw Core observation JSON. S-NUMERIC-006/007 separately add multiplication and division/remainder; signed
S-NUMERIC-010/011 separately admit copyable records and outcomes; other compound
profiles remain excluded. S-NUMERIC-008/009 add signed bitwise and shifts. The
[twenty-case packet](../../surface/tests/numeric/signed/CONTRACT.md) precedes
implementation; separate refusal forecasts and legacy diagnostic adoption stay
explicit. The fixed `fdb4f5184` qualification passes20 CLI/40 Reference/80 pointer
/80 value-root observations, with refusal/reuse controls separate. Both runner
and supervisor exit0;161 compiled imports remain unchanged. Prebuilt Core build
provenance stays unknown and no native theorem is asserted.

Surface S-NUMERIC-006 combines existing mul/mulhi with sar-derived sign masks,
and/sub correction and an equality check of the signed high product against the
low word's sign extension. Only after that check may Source apply its nominal
result guard. All correction arithmetic is internal wrapping word work, with no
C signed-overflow computation or ABI change. The
[eleven-case packet](../../surface/tests/numeric/signed/product/CONTRACT.md)
precedes implementation; original/informed/reused evidence stays separate. Source,
Core and CLI checks pass. Fixed `22abcb041` qualification passes11 CLI/22 Reference
/44 pointer/44 value-root observations, with22 forced portable-product pointer
repeats and refusal/mutation controls separate. Runner/supervisor0,161 imports
unchanged. Prebuilt Core provenance remains unknown; Core source, review lock
and trust remain unchanged.

Surface S-BUILD-006 optionally selects existing inline/shared lowering for closed
pure scalar call graphs. Saturating call-occurrence counts avoid expanding a DAG
past the existing128-call budget; a narrow inline-emission budget fallback may
retry existing shared emission. Type/admission failures and runtime traps are
never retry triggers. No Core operation, calling convention, source lock or trust
changes. Public Source APIs and native headers remain unchanged; only opt-in tool
metadata records selection. The [six-case packet](../../surface/tests/build/call-planning/CONTRACT.md)
precedes production. Source/Core and one generated-header development consumer
pass. Fixed `3255c1246` qualification passes12 Reference/24 grouped native
observations plus reused single/refusal/mutation controls; runner/supervisor0 and
six actual internal CC commands0. Libraries match strong shared controls; auto
recorded bundles add789 metadata bytes. First harness path-collision failure stays
separate. No default, optimality, performance or whole-agent claim follows.

Surface S-NUMERIC-007 uses unsigned magnitudes, existing divmod and explicit
sign encoding to implement truncation toward zero and dividend-signed remainder.
Both internal outputs remain vacant on refusal; after success Surface copies the
selected value and clears both outputs before Source overflow/domain guards.
Minimum/-1 traps only for selected quotient; minimum%-1=0 does not inherit that
unused-quotient failure. Core std's signed_divmod wrapped quotient remains its own
library contract. No Core operation, source lock, C signed ABI or trust change.
The [fifteen-case packet](../../surface/tests/numeric/signed/divmod/CONTRACT.md)
precedes production; fixed `7c13df9ed` qualification passes15 CLI/30 Reference
/60 pointer/60 value observations with refusal/signfault controls separate. Both
runner/supervisor exit0,161 imports unchanged; prebuilt Core provenance unknown.
No native theorem or general resource/compound grant follows.

Surface S-NUMERIC-008 uses the existing and/or/xor word operations with signed
interpretation and nominal guards for the pure signed graph. No Core source,
ABI, review lock or trust changes. Operand work/refusals remain observable even
when the final bit mask is an identity. The
[ten-case packet](../../surface/tests/numeric/signed/bits/CONTRACT.md) precedes
admission; fixed `5c16646d0` gate passes10 CLI/20 Reference/40 pointer/40 value
observations with carrier/fault controls separate. Both runner/supervisor exit0;
161 imports unchanged,prebuilt Core provenance unknown. No wider operand, unary
complement, shift or compound-profile grant.

Surface S-NUMERIC-009 uses existing sar64 for arithmetic right shift and shl plus
sar-recovery equality for checked signed left shift. Source admits count0..63
BEFORE Core's modulo-count operations; negative signed counts and count64 still
fail for zero data. Existing unsigned data paths remain logical and byte-identical
on retained emitter controls. No Core operation/source/ABI/lock/trust change.
The [fourteen-case packet](../../surface/tests/numeric/signed/shifts/CONTRACT.md)
precedes production; fixed `540de79c5` passes 14 CLI/28 Reference/56 pointer/56
value observations, with refusal/rounding-fault controls separate. Runner/supervisor
exit 0 and 161 compiled imports unchanged; prebuilt provenance remains unknown.
Arithmetic-right floor differs from the selected signed division truncation.

Surface S-NUMERIC-010 composes signed numeric leaves with existing copyable
records. Existing per-leaf guards, recursive snapshots and declaration-order
word-leaf formals suffice; neither Core source nor its ABI changes. Signed and
unsigned siblings retain distinct Source contracts over the same uint64 carrier.
The [twelve-case packet](../../surface/tests/numeric/signed/records/CONTRACT.md)
precedes admission; four independent boundary forecasts were authored during
implementation before target refusal execution. Source and 16 Core admissions
pass; fixed `f8602f72f` passes 24 Reference/48 pointer/48 value observations, with
refusal/routing-fault controls separate. Runner/supervisor exit 0, 165 compiled
imports unchanged after declaration pre-refresh. Existing generated value-root failure
zeroing and pointer publication remain separate. No application C struct layout,
source-lock refresh, new trust grant or signed resource/outcome profile follows.

Surface S-NUMERIC-011 uses existing tag/payload words, active-payload guards and
inactive zero-padding checks for copyable signed outcomes. Ordinary Source Err0
remains distinct from native false. Source-only record-bearing outcomes keep their
existing native export refusal; scalar wrappers may project them. No Core source,
ABI, reviewed lock or trust grant changes. The [ten output/wrapper histories](../../surface/tests/numeric/signed/outcomes/CONTRACT.md)
and separately frozen four input histories precede production; 58 Source methods
normal/-O and 12 Core admissions pass. Fixed `815b66bf4` passes original20Ref/40
pointer/40value and separate inputs8/16/16;132expected statuses,runner/supervisor0
and161 compiled imports unchanged. Refusal/payload-fault controls remain separate.
Other signed resource/host/provider/view and outcome/count profiles remain excluded; no native
theorem or cost result follows from this composition.

Surface S-NUMERIC-012 permits signed scalar data in existing ordinary count
loops. Source retains captured zero-based nonnegative endpoints through the full
word ceiling, immutable nominal indices, continue latches and every signed
intermediate guard. It adds no Core loop operation, source/ABI/source-lock or
trust change. S-NUMERIC-013 separately admits existing copyable record/outcome graphs;
unsigned count profiles retain their existing admission. The [eight-case packet](../../surface/tests/numeric/signed/counts/CONTRACT.md)
precedes production;35focusednormal/-O and12 Core admissions pass. Fixed
`8c8fa6fc1` passes8CLI/16Reference/32pointer/32value, with refusal/accumulatorfault
controls separate;96expected statuses,runner/supervisor0,161imports unchanged. Historical full-word count evidence is not rerun
or counted as new; no huge iteration, termination, native theorem or cost follows.

Surface S-BUILD-007 extends opt-in planning eligibility to existing pure copyable
record/outcome/count graphs. It reuses the same selected Core emitter, maps,
unsigned-word ABI and generated native headers. Normal Source/profile/native
entry gates retain their authority; providers/resources/host/views/private
operations remain excluded. Static occurrence counts do not multiply loop trips
or count constructors as procedure calls. The [six-control packet](../../surface/tests/build/auto-copyable/CONTRACT.md)
precedes production, with all numerical answers explicitly reused.24 Source
methods normal/-O and12 actual Core admissions pass; runtime qualification
passes at `8f7cc2d0f`:12Reference/12nativevalue across8O2bundles,106expected
statusesrunner/supervisor0,8actualCC0,161imports unchanged. No Core source/lock/
trust change or size/performance claim follows;
prior414's auto manifest-size loss remains a separate measured control.

Surface S-NUMERIC-013 composes existing copyable record/outcome storage with
ordinary signed count loops. Existing word slots, per-leaf/tag/padding guards,
snapshots and checked control flow suffice. Source Err0 stays distinct from native
false. Record-bearing outcomes keep native S_ENTRY; scalar wrappers and existing
plain-record/scalar-outcome boundaries retain their layouts. No Core source,
ABI, review lock or trust change. The [eight-case packet](../../surface/tests/numeric/signed/copyable-counts/CONTRACT.md)
precedes production;28 focused methods normal/-O and8Core admissions pass. Native
qualification remains pending; no resource/custody/host grant or cost claim follows.

Surface S-NUMERIC-004 uses existing shl/shr after checking count<64, with
independently typed count operands. Left shifts additionally check actual data
against U>>count before emitting shl; selected Source result guards remain.
These explicit guards prevent Core's modulo64 count policy and wrapping loss
from becoming Source semantics. Internal threshold scratch is not a nominal
Source value. Core source, operations, ABI and reviewed lock are unchanged;
[finite shift evidence](../../surface/tests/numeric/shifts/README.md) retains
its compiler/native trust boundary.

Surface S-BUILD-001 selects an opt-in C/link profile for standalone scalar
observation executables. Existing Core observation JSON, staged outcomes and
ABI remain unchanged. Core's C size/speed selection and constant-data budget are
separate compiler concerns; finite scalar artifact measurements do not qualify
CRC table selection or full deployment. See the [size study](../../surface/tests/build/size/README.md).

Surface S-LIBRARY-012 separately admits one explicit whole mutable byte root.
Its distinct capability binds only an exact retained mutbytes formal and emits
existing checked procedures/adapters. Mutable descriptors, scalar outcome guards,
ordered effects and result staging use Core's existing semantics and host range
checks. A write followed by refusal or a later Source trap is not rolled back.
Builtin Result retains Ok0/Err1; Source syntax/profile admission and provider
binding are separate obligations. This Source connector changes no Core source,
ABI, reviewed lock or native theorem. Its [finite study](../../surface/tests/libraries/mutable-bytes/README.md)
separates byte effects from native-only interval cases and normal tools.

Surface S-LIBRARY-013 composes ephemeral mutable byte windows through existing
checked call frames. Each child is relative to its immediate parent; either
ordinary exit restores that parent descriptor without rolling back byte writes.
Source endpoint ordering/guards and exact error propagation remain frontend
obligations. Helper window callers use the existing shared frame path. Core
already handles zero-length pointer construction without null arithmetic; no
Core source, ABI, reviewed lock or native theorem changes. See the separate
[window evidence](../../surface/tests/libraries/mutable-bytes/windows/README.md).

Surface S-LIBRARY-014 projects readonly byte arguments from mutable roots through
existing checked call preparation. Source must emit a real bytes-typed adapter
for every provider downgrade, even whole-root/nullary-Err calls, and readonly
helper frames for Source downgrades. The parent mutbytes descriptor is restored
on either ordinary exit; byte writes already completed remain visible. Actual
Core admission refuses a bytes adapter calling a mutbytes provider, irrespective
of stale frontend metadata. This uses existing Core type/frame/host rules and
changes no Core source, ABI or reviewed lock. The [separate study](../../surface/tests/libraries/byte-reborrows/README.md)
qualifies finite behavior and provider-refusal controls, not general native
refinement, async or lifetimes.

Surface S-MODULE-004 can derive mutable byte wrapper contracts within the exact
S-MODULE-007 graph. Target-derived access, canonical types, unbound roots and
original/Linked module admission remain frontend obligations. Elaboration emits
ordinary checked calls with the existing bytes/mutbytes carriers and physical
readonly frames. No Core source, ABI, grammar or reviewed-lock change follows.
The [separate forwarding study](../../surface/tests/libraries/mutable-byte-forwarding/README.md)
distinguishes static execution from explicit scalar-bound controls and prior
manual/Core reuse. It establishes no whole-agent or native-refinement theorem.

Surface S-MODULE-007 extends the bounded Source byte-library graph to explicit
mutable roots and readonly loans. Canonical Source identity/visibility and full
original/Linked partitions, including graphs without count loops, are frontend
admission obligations. The private canonical provider map delegates to existing
exact bytes/mutbytes binding and ordinary checked frames. Core receives the same
carrier/frame/outcome contracts; no Core source, ABI, grammar or reviewed-lock
change is needed. The [module study](../../surface/tests/libraries/mutable-byte-modules/README.md)
keeps newly executed clients separate from explicitly reused Core/behavior
controls and Source-only variants. It establishes no general native theorem.

Surface S-MODULE-006 reuses existing checked byte helpers across a bounded
Source client/library graph. Canonical domains/outcomes, private provider
binding and complete parsed/Linked authority remain Surface obligations. Core
receives the ordinary admitted procedure/frame graph and retains its byte-window,
refusal and staged-result semantics. No Core source, ABI, review-lock or native
proof change follows. The [module study](../../surface/tests/libraries/borrowed-bytes/modules/README.md)
separates reused runtime histories from Source and tool authority checks.

The [Surface CRC-32 composition](../../surface/tests/algorithms/crc32/README.md)
uses existing read-only byte procedures and the optimized Core CRC stdlib as a
lawful control. Separate scripted provider refusals are not stdlib CRC parity.
Actual typed C pointer/length inputs and two staged result pointers are checked
in its finite native cohort. Core source, ABI, review lock and language semantics
are unchanged by this example; provider/C/compiler trust boundaries remain.
Its separate [provider-free client](../../surface/tests/algorithms/crc32/direct/README.md)
uses existing direct byte operations while preserving the public result contract.
Reused functional answers do not establish new Core baseline or performance evidence.


Surface S-NUMERIC-003 lowers eager numeric &, | and ^ to the existing and/or/xor
operations, preserving left-to-right operand work and checking the selected
nominal result. Absorbing masks do not authorize removal of earlier Source
failures. Core source, word semantics, ABI and review lock remain unchanged;
Core's modulo64 shift policy does not select a Surface shift policy. The
[bounded bitwise gate](../../surface/tests/numeric/bitwise/README.md) provides
finite translation evidence, not a native refinement theorem.

Surface S-NUMERIC-002 uses existing divmod with fresh distinct vacant words and
routes zero refusal through the current trap. Only the selected quotient or
remainder receives the Source domain check; unused scratch is settled without a
Source-value guard. The [finite division gate](../../surface/tests/numeric/division/README.md)
separates original28/six host histories from informed loop composition and public
C pointer from Rust by-value observations. Core semantics, source, ABI and review
lock are unchanged; model/C/native trust boundaries and other resource permissions
retain their existing limits.

The [contextual operation-constant correction](../../surface/tests/numeric/contextual-literals/README.md)
fixes Source overflow-check selection: bounds must cover actual literals, not only
their contextual nominal type. Core's wrapping arithmetic and both executors
faithfully reproduced the pre-fix erroneous graph. Core source/ABI/review lock and
existing arithmetic semantics are unchanged; independent Source expectations are
required. This is a correction within S-NUMERIC-001, not a new Core guarantee.

Surface S-LIBRARY-005 selects one or two explicit synchronous host-record
inputs from the checked public `hostView` schema catalogue. It emits existing
Core host-record types and retained `val` inputs, including in shared helpers;
no Core operation, visibility rule, target grant, ABI or theorem changes.
Source's bounded exclusions and public schema/fingerprint rules belong to its
[host-input rule](../../surface/spec/SPEC.md#host-data-and-foreign-calls).
Source checking and emission are implemented, and its bounded
[Source runtime replay](../../surface/tests/host-ordering/README.md#first-source-runtime-replay)
passes separately, as do bounded provider/editor freshness, target product
preservation and ABI/behavior mutation controls. Its
[Source-owned ordering policy](../../surface/tests/host-ordering/algorithm/CONTRACT.md)
passes 36 histories in two requested modes with identical generated Rust:
72 Reference and 144 native observations over six transparent projection
accessors. Six indexed Source wrappers also pass 16 literals and one Count
entry boundary through 34 Reference/68 native observations. Fourteen diagnostic
provider histories also pass domain/error/short-circuit outcomes. Six asymmetric
scalar-role cases and ten ABI-preserving, Core-admitted routing mutants are
separately qualified. Three binding variants now yield 24 exact Source refusals
with preserved products, eight Core admissions/eight snapshots and one separate
direct-Core full-word Reference ordinary error. This gate adds no Source runtime
or native observation. Broader wrong-policy controls, backend-extension leads
and complete costs remain open; four earlier admitted cases
have admission-only evidence. Earlier Core-only host receipts retain their
actual pins. None of these finite controls establishes a native theorem or
changes Core semantics, ABI, grants or the reviewed source boundary.

Surface [S-CATALOG-001](../../surface/spec/SPEC.md#s-catalog-001) adds a bounded
private declaration group over selected checked public host procedures. Each
selection requires exactly one retained `val` host-record input and one fresh
success-only word output, with no error payload, scalar input, generic parameter
or origin-dependent formal. Source keeps its explicit result domain/Bool and
ordinary-error contract, payload guards and private module visibility. Fresh
checked schemas and ordered source snapshots supply declaration identity, not
getter meaning, purity, snapshot stability or new host authority. The expansion
uses existing host calls, word results, guards and outcome tags. It changes no
Core instruction, checking rule, ABI, implementation or reviewed source pin;
ordinary Core/backend admission remains required. The [frozen Source packet](../../surface/tests/projection-catalog/CONTRACT.md)
at `9bdabd7ed6c9713dd8d4bb913df891afc35eacac` now has its own
[finite replay](../../surface/tests/projection-catalog/README.md): matching
source/Core tools `7856338a35da40cf8fd55fe1b848b29c2759f520` pass 52 Reference
and 104 native observations over group and explicit-prototype controls. All
56 Rust outputs were retired. The two frozen public-tool histories separately
pass 21 actors/125 guards at Source `a329020d1` and actual Core build `e69828444`.
The separate [fresh compact-control trial](../../surface/tests/projection-catalog/accounting/README.md)
passes 115 Reference/230 native observations at Source `eff5a75c2` / actual Core
`22e66a487`, with qualified complete-file counts below 2×. Broader editor/context
and whole-agent gates stay open. No Core semantic, ABI, proof or source-review
change follows from these results.

Surface S-LIBRARY-003 admits exact normal-Source literals at byte-window
endpoints without inventing an application numeric domain. It evaluates both
endpoints and validates their ordered extent before later argument effects,
then emits Core’s existing offset/count window. Source helpers may receive
those call-local views through existing checked Core procedure frames; nested
windows are relative to their immediate parent, whose descriptor is restored
after the call. This is a Surface admission extension and changes no Core
instruction, window or host rule. Its
[finite qualification](../../surface/tests/libraries/borrowed-bytes/helpers/README.md)
uses the existing Core interfaces and keeps native Fault diagnostics outside the
Boolean ABI. Core’s unsigned word limit,
VC-005 admission, preflight refusal, host ABI and theorem boundaries are
unchanged. Nonliteral Source arithmetic retains its domain guards; raw/internal
Source controls keep their earlier rules. [Surface endpoint contract](../../surface/spec/SPEC.md#s-library-003)

![Surface and Core share contracts, with admission before modeled execution](../../assets/spec/layers.svg)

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
boundary. [Qualification](../../surface/tests/records/native-outcome-inputs/QUALIFIED.json).
A dangling-symlink export publication regression was separately retained and
fixed; no native-refinement or general performance claim follows.


Surface S-RECORD-009 adds one-hop replacement of a copied record field in a
pure Source graph. It lowers complete RHS snapshots and leaf guards to existing
Core word sets; it does not create a Core place/loan or update a caller through
a parameter. This changes no Core operation, admission, public ABI or proof
premise. Resource/provider/host/view/operation graphs remain outside the connector.
[Surface rule](../../surface/spec/SPEC.md#s-record-009).

Surface S-RECORD-010 composes copied field results with ordinary checked
resource/provider helpers. It preserves explicit retain/take custody and ordinary
trap cleanup through existing Core calls; fields do not become owners or loans.
S-RECORD-011 separately admits existing scope cleanup for complete field RHS
propagation. Pending/operation/host/view protocols remain excluded.
No Core operation, ABI, source review or theorem premise changes. The six-history
connector gate remains separate from Core's model and provider obligations.
[Surface rule](../../surface/spec/SPEC.md#s-record-010).

Surface S-RECORD-011 places copied field publication in the successful Result
continuation under existing normal cleanup scopes. Ordinary Err0 and native trap
remain distinct. The final Surface check reconstructs record/field contracts and
custody; existing Core calls, guards, cleanup and word ABI are unchanged. No new
Core theorem or provider/native-refinement claim follows.
[Surface rule](../../surface/spec/SPEC.md#s-record-011).
