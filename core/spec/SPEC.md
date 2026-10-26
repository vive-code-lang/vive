# Vive Core specification

The checked foundation for values, control flow and resource responsibility.

<!-- edition:start -->
> **Paired edition 0.1-draft.2 / contract 1.** Surface S0 is a candidate; scalar-0 implements a bounded subset through Core. Core C0 describes the recorded profiles. Interface source reviewed at `53a13955a1a7b807971545ec61e10f88496dbc81`; broader Surface connectors remain pending.
<!-- edition:end -->

This reference describes the implemented Core language and the separately identified API/model profiles at the recorded source revision. It is paired with the [Surface specification](../../surface/spec/SPEC.md). Surface's broader grammar remains a candidate; its scalar-0 development compiler now emits ordinary Core source for a bounded scalar subset. The two documents share contracts, not a claim that all Core profiles already form one source language.

The scalar-0 connector uses existing public `check-exe`, reference execution and `nativeC` entrypoints without changing Core implementation or semantics. It binds inputs in a generated standalone entry, emits checked domain guards and transports a Surface scalar trap through a private terminal failure path. Its native correctness tests use Core observation JSON; they do not establish a dynamic library ABI, resource admission, an end-to-end proof or compact production deployment. Read the [implemented profile](../../surface/spec/SPEC.md#implemented-scalar-development-profile) and [independent integration evidence](../../docs/spec/results/surface-scalar.json).

Core represents programs as procedure graphs with explicit input and result contexts. Admission checks every possible modeled continuation. A successful dynamic bounds check and an ordinary failure are both typed behavior; a raw machine fault is a different event.

![Surface and Core share contracts, with admission before modeled execution](../../assets/spec/layers.svg)

## Scope, status and notation

**MUST**, **MUST NOT**, **SHOULD** and **MAY** express the requirements of a conforming implementation of the named profile. Stable `VC-` identifiers match the companion Surface rule. `C-` identifiers define Core-specific details. Examples are executable only when listed as such in the conformance manifest. A library/model theorem applies under its stated assumptions; it is not a theorem about arbitrary generated native code.

The reference separates source syntax, validation, execution, libraries and implementation boundaries. The [source lock](../../docs/spec/sources.lock.json) records inspected interface files. The [maintenance guide](../../docs/spec/README.md) specifies paired updates and executable checks.

| Profile | Entry | Values and current boundary |
| --- | --- | --- |
| System and linked resources | `vive check`, `LowLevel.compileDocument`, `LowLevel.compileSource` | Vacant/word/owner slots plus imported channel/publication/transaction capabilities; ordinary interpreter and C emitter |
| Typed storage | A root or dependency importing `storage`; `Vive.Values` | Nominal records, aliases, generic procedures, owned word arrays, initialized-prefix buffers and sparse slots; separate checker/interpreter/C emitter |
| Read-only Rust host | `nativeRust export FILE PROCEDURE`; `Vive.RustHost.compile` | Call-scoped record, slice and string views, words/booleans, scalar-only results; custom rules and safe Rust rendering |
| Scoped traversal | `Vive.ScopedTraversal` Plan API | Admitted chunk/index/loan traversal and a Rust adapter; not produced by the ordinary source parser |
| Additional formal studies | Named Lean APIs/models | Retained references, sockets, reactor/device states, queue pools and other models; availability is per API, not implied ordinary source syntax |

No checker silently combines these value universes. A frontend selects a supported profile or obtains an agreed extension. This is essential to Surface/Core compatibility.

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

<a id="c-lex-001"></a>
**C-LEX-001 - Lines and names.** Ordinary source is line-oriented UTF-8 text. A `#` starts a comment through the end of its line. Whitespace separates tokens; the tokenizer also separates `(` and `)`. It does not insert separators around other punctuation. Each declaration header, instruction and `end` occupies a line. A label may precede the instruction on the same line.

Names begin with a character satisfying Lean's `Char.isAlpha` or `_`; subsequent characters satisfy `Char.isAlphanum` or are `_` or `-`. Case is significant. The actual predicate, rather than a broader Unicode-identifier standard, defines the accepted class. Qualified library operation names and capability markers have the productions below. There is no general string-literal or expression language in this profile.

`NAT` denotes a nonnegative decimal token accepted by `String.toNat?`. A word operand literal must be below `2^64`; physical indices/length literals in view syntax are natural numbers. Import path tokens contain no whitespace or quoting. `NL` is a line boundary after comments and empty lines are removed. The grammar leaves primitive-specific arity to the operation table.

```ebnf
document = { import-line }, { frame | procedure } ;
import-line = "import", ( library | PATH ), NL ;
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

`add`, `sub` and `mul` compute modulo `2^64`. `lt` and `le` compare unsigned values. `and` and `xor` are bitwise. `shl` and `shr` use the shift count modulo 64. `ctz 0` is 64. Ordinary Core source supplies no division, general signed arithmetic, floating operation or automatic narrow storage. A Surface bounded integer therefore needs guards or proof that its checked arithmetic agrees with these operations.

Typed storage also uses wrapping words. Rust-host words render as `u64` with wrapping operations. This does not settle Surface's numeric defaults or expose host layout as a wire codec. The source and native ABI of each profile remain distinct contracts.

## Procedures, contexts and control

<a id="vc-002"></a>
### VC-002 - Evaluation and control

A program is a finite procedure table. Each procedure declares an entry context, success context and failure context. Its instructions form a finite graph with labeled successors. Calls and loops may recurse without a static language depth limit; actual execution is subject to storage and tool limits.

Slots occur in the physical order of the `in` list. An exit list declares the live slots at that return; every other slot is vacant. `-` denotes an empty list. `=` reuses the input slot types and capabilities. A slot in an exit must already exist in the frame. Frame and capability expansion precede graph inference.

`jump` transfers to a label. `branch yes no` is an external choice, unlike a word comparison. A primitive without a suffix continues to the next instruction. `else no` uses fallthrough for success and a label for failure. `-> yes no` explicitly names both. The final instruction requires an explicit successor or return.

The checker infers contexts at instructions from signatures and incoming edges. Ordinary incoming contexts must agree exactly. Missing possible outcome edges, unreachable instructions, wrong input contexts or mismatched returns are rejected. An operation whose inferred rule permits both outcomes needs an explicit `else` or `->`, even if the author expects only one at runtime.

## Operations and outcome edges

<a id="vc-003"></a>
### VC-003 - Every outcome has a contract

A primitive rule returns the possible success/failure contexts for its input context, or rejects the instruction. Execution can succeed, fail or wait according to that library/runtime. A dynamic refusal follows a checked edge and preserves the context promised there. A raw fault is not an ordinary error edge.

| System source form | Effect and outcome |
| --- | --- |
| `set dst value` | Write a word into a non-owner slot |
| `add/sub/mul/and/xor/shl/shr dst a b` | Read word operands and write the corresponding wrapping/bitwise result |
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
| `cleanup` | Vacate the physical frame and discharge its System allocation owners; does not invent settlement of other libraries |
| `save slot value` | Append a word to that bank's auxiliary stack |
| `restore dst slot` | Pop into a writable destination; an empty stack takes failure |
| `views owner program` | Execute the admitted finite view program against the actual allocation extent |

All operand positions above have exact arity. A value operand is a word slot or an in-range literal, not an expression. A destination must exist and satisfy the rule's writable/vacant requirement. Save/restore storage belongs to its bank; the separate activation library supplies private per-call scratch when that stronger contract is required.

## Ownership and finalization

<a id="vc-004"></a>
### VC-004 - Custody survives every path

Every allocation identity in the modeled history has one live holder or a release receipt. Calls, saved caller frames, running children and returned children all participate in that accounting. A move transfers identity; copying a descriptor does not mint ownership. The System executable boundary rejects either return with a live heap owner.

`release` and `cleanup` concern the System heap model. Transactions, channels, publication and external-resource models retain their own terminal policies. A generic call cannot drop an unrelated capability merely because it does not mention it.

## Calls, partitions and loans

<a id="vc-005"></a>
### VC-005 - Loans refer to actual backing

`call f with a b -> yes no` gives a physical frame prefix to `f` and saves the rest. Names in an explicit cut must match the caller's prefix after frame expansion. Compact `call f else failed` derives that cut and the passed capabilities from `f`'s signature. Other caller capabilities stay in the saved frame.

`tail f` transfers the entire frame. `fork f g with ...` partitions the context between two children. Both share the modeled store, while the checked partition determines their authority. Their actions must preserve each other's required facts. The caller resumes after both return; joined success requires success from both children. Every combination of child outcomes is checked.

`dispatch tag in f g with ... -> yes no [invalid]` selects a zero-based target. Targets must have identical entry and exit contexts. An invalid tag takes the separate invalid edge, retaining the arguments; if omitted it shares the declared failure destination, which must still type-check for both situations. `taildispatch` supplies an explicit invalid-tag label. Indirect dispatch lowers to checked comparisons/calls while retaining source locations.

In a view program, `read start length` grants shared read access and `write start length` grants exclusive access relative to the given region. Concurrent overlapping writers or read/write conflicts are rejected by the admitted partition. Distinct addresses or handles do not establish distinct backing. Structurally admissible literal regions can still fail against a shorter actual buffer.

## Validity and references

<a id="vc-006"></a>
### VC-006 - Liveness is not validity

The retained-reference model names the issuing realm, bank, generation, offset and access mode. Replacing an allocation invalidates old references; moving the same allocation preserves identity. Siblings without authority cannot gain it from copied descriptors. Arena and key models have explicit validity and exhaustion rules.

These are named model/API guarantees. Ordinary `word` is not automatically a checked reference or index witness, and the ordinary source grammar does not expose every retained-reference operation. A Surface connector must retain or establish the particular validity fact it uses.

## Typed records and storage

<a id="vc-007"></a>
### VC-007 - Values compose their duties

An exact `import storage` in a root file or linked dependency selects the typed-storage route. Its grammar/checker is separate. It supports public/private nominal records, transparent type aliases, multiple generic parameters, generic procedure calls, initialized-prefix `buffer<T>` and sparse `slots<T>`. Raw borrowed element references, custom destructors and mixing this route with the common concurrent-resource program remain unsupported.

```vive
import storage

record Reading sensor:word samples:owner
type Vector<T> = buffer<T>

proc forward<T> in item:T output?:T ok output err -
  move item output
  return ok
end
```

Typed headers use `name:Type` for a live input and `name?:Type` for a vacant slot. Exit lists name live arguments, without repeating their types; `=` retains the live inputs. `locals name:Type ...` precedes instructions/labels and declares vacant locals. Procedure and record names use explicit `<T,U>` parameters; a `K:key` procedure bound permits the admitted key operations. Calls spell explicit type arguments and physical arguments: `call vector_push<Reading> vec item -> yes no`.

```ebnf
storage-type = "word" | "owner" | NAME, [ "<", storage-type, { ",", storage-type }, ">" ]
             | "buffer<", storage-type, ">" | "slots<", storage-type, ">" ;
typed-slot = NAME, [ "?" ], ":", storage-type ;
storage-record = [ "private" ], "record", GENERIC-NAME, { typed-slot }, NL ;
storage-alias = "type", GENERIC-NAME, "=", storage-type, NL ;
storage-proc = [ "private" ], "proc", GENERIC-NAME, "in", TYPED-SLOTS,
               "ok", LIVE-NAMES, "err", LIVE-NAMES, NL,
               { "locals", TYPED-SLOTS, NL }, { STORAGE-LINE }, "end", NL ;
```

`GENERIC-NAME` is an identifier optionally followed by angle-bracket parameters/applications. Whitespace within balanced type arguments is retained as part of that token. `TYPED-SLOTS` and `LIVE-NAMES` admit `-`; an exit also admits `=`. Type/application arity, bound satisfaction, imports, nominal privacy and uniqueness are checked. Recursive declaration dependencies, including cycles through storage, and expanding generic instantiations are rejected.

| Typed-storage family | Source operations and responsibility |
| --- | --- |
| Scalars | `set`, `add`, `sub`, `mul`, `xor`, `shr`, `and`, `eq`, `lt`, `le`; wrapping words and explicit comparison edges |
| Structural moves | `move src dst`, `drop value`, `pack record fields...`, `unpack record fields...`; ownership moves rather than duplicates |
| Owned words | `owner.new`, `owner.from`, `owner.store`, `owner.load`, `owner.len`; checked allocation/index outcomes and non-consuming length |
| Initialized prefix | `buffer.init`, `buffer.reserve`, `buffer.len`, `buffer.capacity`, `buffer.put`, `buffer.take` |
| Sparse owned slots | `slots.init`, `slots.len`, `slots.capacity`, `slots.has`, `slots.put`, `slots.take`, `slots.move` |
| Keys | `value.hash dst key`, `value.eq a b`; key-bound content semantics, never descriptor/address identity |
| Calls/control | `call f<T> args...`, `jump`, `return ok/err`, explicit `fault`; no ordinary fork/resource capability syntax in this route |

Each fallible typed operation requires explicit success/failure successors. A failed insertion retains the original element and storage. A `buffer<T>` owns its initialized prefix; `slots<T>` owns each occupied cell. Moving between sparse slots checks source/destination before altering either. `drop` disposes fields in reverse declaration order and initialized elements from the end. Explicit `fault` destroys live owned values in active frames and stops; a scalar native export returns false without writing its output. This route's fault-unwind policy is not a universal promise for all native/foreign traps.

Words, owned word arrays by contents, and records recursively composed of admitted key types satisfy the built-in key contract. Buffers/sparse storage do not. Equality and hashing observe contents, with records in declaration order. The current deterministic hash is not a keyed hostile-input hashing guarantee and offers no user-defined equality hook.

`value.hash` and `value.eq` derive ordinary Vive procedures before interpretation/native emission. Record traversal is derived over the resolved concrete layout; word/owner algorithms, seed and finalizer come from `std/structural_keys.vive`. The derived bodies pass the ordinary typed checker and restore original owned fields on both equality outcomes. The interpreter charges their actual instructions, including array traversal. Lake tracks the embedded library text so a source-only algorithm edit invalidates the dependent compiler modules. This does not establish a derivation-pass or native correctness theorem.

The source libraries provide `Vector<T>`, `Deque<T>`, `HashMap<K,V>` and `HashSet<K>`. A map/deque open operation moves an item out while a private ticket owns the temporarily inaccessible container state. Close restores it without a raw borrowed reference. Failed growth preserves custody. The [vector](../std/owned-vector.md) and [collection](../std/owned-collections.md) APIs define their concrete signatures and outcome policies. The owned-storage/slots Lean models prove ownership properties separately; checker/native refinement is not proved by those models.

## Scoped work and observations

<a id="vc-008"></a>
### VC-008 - Scopes own child work

The common graph language implements structured binary forks with checked partitions and join. It does not expose Surface's proposed general observation collections or capture inference. The task/callback models distinguish job custody, observation and terminal results; their named APIs and policies remain separate unless connected to the common machine.

A frontend must not lower a linear result into an abandonable word merely because both have a compact representation. Unsupported escape, unobserved-result recovery or task mobility needs an agreed rule before emission.

## Cancellation, devices and external completion

<a id="vc-009"></a>
### VC-009 - Cancellation is a protocol

The I/O/reactor/device models distinguish cancellation acknowledgement, target completion, quiescence, correlation tags and backing grants as applicable. A pending worker or suspended transfer can retain a descriptor, buffer and byte cursor across short replies or interrupts. Target-dependent completion/abort behavior is an adapter assumption, not a consequence of word typing.

The System unwinding theorem concerns its modeled allocation receipts. Native panic/abort, forced process termination, crashes and arbitrary foreign behavior do not gain that theorem by analogy. Prefix safety allows an owner to remain live during divergence or indefinite waiting; it is not a proof that every resource is eventually released.

## Linked communication libraries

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

A primitive library supplies its local/shared state, operation rules and the preservation, interference and partition laws needed by the common semantics. Library composition checks calls, forks, returns and both outcomes using those supplied rules. An ordinary application library can instead be checked procedures over existing operations.

The socket model distinguishes descriptor ownership, duplex streams, write-half shutdown and final close. The host-resource plan model tracks acquisitions/releases and pins backing through pending work. These models are not shipped SSH/HTTP/GPU adapters or automatic source coverage for every resource profile. The [shared resource catalogue](../../surface/spec/SPEC.md#resource-coverage-appendix) defines the broader integration obligation and retains SSH.

**Known source gap:** ordinary named-frame state labels expand to their live physical fields. Two protocol phases with identical live fields are not thereby distinct checked states. The [published obligation study](../design/protocol-obligations/README.md) demonstrates a client accepted after discarding a pending phase or calling a ready-only finalizer without the required transition. Allocation receipts alone do not establish protocol completion. Built-in transaction phases are real checked context facts and are not subject to that particular erasure. Separate Lean custody/two-instance experiments model stronger obligations for statically identified instances, but their generic source/frontend/native integration remains pending.

## Visibility and named frames

<a id="vc-012"></a>
### VC-012 - Public contracts are closed

Named frames are elaboration-time storage descriptions. `frame Name fields...` declares physical fields; `expose` permits selected word fields as arguments; `state Name fields...` identifies a live subset. `%Name` expands all declared fields; `%Name.state` selects a declared live state; `%Name.empty` selects none. The physical frame still contains every slot.

A frame's defining file may use its representation. Other files cannot directly name hidden members, manufacture a differently branded result layout or call private procedures. Only word fields can be exposed as ordinary arguments. Calls/cuts still include the hidden physical storage, preserving its ownership checks.

`LowLevel.compileSource` accepts resolved named procedures with physical contexts but no source frame-visibility metadata. A Surface direct-IR connector must enforce its own nominal/private boundary before using it. A public API fingerprint from the separate numeric control does not constitute an implemented Core incremental module system.

## Rust-host leaves and callable exports

<a id="vc-013"></a>
### VC-013 - The selected host path must admit the values

`lake exe nativeRust export FILE PROCEDURE` invokes `Vive.RustHost.compile`. This public route supersedes the benchmark-only `HostLeaf` entry. Source can declare `host Record field:Type ...` schema lines; the remaining procedure text uses the shared parser/elaborator with custom host rules.

Host types are `word`, `bool`, `str`, a declared record name, `slice.Record` or `slice.str`. The latter renders a borrowed slice of Rust `String`; it is not an assumed layout-compatible slice of arbitrary foreign strings. Supported operations are `field dst src Record.member`, `len`, checked `get`, `str-eq`, `bool-eq`, `bool-xor`, `bool-word`, `bool-set`, admitted scalar operations and local control flow.

```vive
host Point value:word
proc read_point in point:Point result ok result:word err result:word
  field result point Point.value
  return ok
end
```

The emitter checks the exact host entry, declared types and equal success/failure output contexts. Exports are words/booleans only; borrowed values cannot escape. Each physical slot has a stable nonvacant host type. Calls, forks, external branches, allocation, mutation, ownership conversion and retention are excluded. Source-layout loop intervals must be noncrossing and cannot be entered through their interior.

Generated safe Rust exposes a `Host` trait and a call-lifetime evaluator. It requires a 64-bit target. Host accessors must implement their declared projections and lifetimes. Rust checking and integration evidence validate specific uses; a separate preservation proof for these host operations remains open. The ordinary System owned-buffer correspondence theorem does not apply to this different rule table.

`nativeC export FILE PROCEDURE C_SYMBOL` is another boundary. Ordinary System exports undergo `BufferExport.check` and may include owned buffer copying. Typed-storage exports have their own admission and scalar entry restrictions. They are not interchangeable zero-copy ABIs. A native export is not a closed executable `main`.

## Scoped traversal API

<a id="vc-014"></a>
### VC-014 - Structured traversal preserves access and indices

`Vive.ScopedTraversal` admits plans over chunks and indexed single-cell loans, connecting disjoint edits to the memory model. Under normal-completion conditions, traversal preserves original logical indices and exact visitation. The Rust adapter supplies scoped execution, a serial cutoff and spawn-refusal fallback under its contract.

The ordinary `.vive` parser does not produce this Plan. Surface's structured loop requires a connector preserving callback access, returned authority, captures, panic/failure policy and host boundaries. A serial threshold or refused spawn cannot justify skipped or duplicated completed work.

## Admission and modeled execution

<a id="vc-015"></a>
### VC-015 - Surface must justify its translation

The common abstract instruction forms are primitive-with-two-successors, jump, external branch, call, tail call, structured fork and success/failure return. A machine contains an active task or a returned result; continuation frames retain saved callers and sibling/returned-child states. Local and shared worlds evolve through the supplied primitive runtime. Waiting preserves the admitted live state.

The checker validates instruction contexts and all legal continuations. Elaboration inference returns an independently checked graph whose erased instructions and signatures match the resolved input. Parsing, source-name resolution and the selected library semantics are inputs to these statements.

For accepted common programs, represented entry states, a valid initial world and the library laws, every finite scheduler/environment choice sequence retains the modeled typing/custody properties. Any completed return has its declared type. This is prefix safety, including executions that wait forever. It is not arbitrary termination, general deadlock freedom or correctness of every foreign runtime.

`LowLevel.checkExecutable` additionally selects `main`, checks exact host-entry admission with no external slots, validates fresh declared grants and requires both exits to discharge them. Plain `check` admits reusable library procedures with inputs/owners; plain acceptance does not imply executable admission. Native C emission consumes the executable certificate or the applicable export admission.

![Elaboration, Core admission and execution are separate checked stages](../../assets/spec/admission.svg)

![Conceptual pipeline animation, with a static alternative in the HTML reader](../../assets/spec/lowering.gif)

## Optimization and native rendering

<a id="vc-016"></a>
### VC-016 - Profiles preserve semantics

The native C path can simplify constants, promote scalar frames and use admitted reachability, bounds, owner-access, descriptor, forwarding and saved-word analyses. Native lowering/export admission must agree on the final reachable graph. Any removed check or native assumption must concern the exact justified subject and be invalidated by interfering changes.

Allocation refusal is observable even if a value is immediately dropped. The current shared allocation boundary preserves the actual allocator result under optimization, including LTO, without requiring unused payload stores to survive. A result-only optimization cannot silently remove a declared failure path. Placement and preservation of this boundary are native-adapter obligations.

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

The common reference JSON reports status and physical rows, with optional imported resource observations. Typed-storage scalar entries return `{"status":"ok","result":N}` or `{"status":"err","result":null}`. These are tool observation formats, not a new shared wire ABI for Surface values.

## Compiler work and capabilities

<a id="vc-019"></a>
### VC-019 - Checking is bounded and reproducible

Common context inference and typed generic checking must terminate or report an implementation limit. Arbitrary program safety and eventual resource release are not decidable by one complete effective checker. Required evidence can be supplied by admitted library laws and supported dynamic checks; unsupported programs may be rejected conservatively.

Parallel deterministic compiler checking is a Surface/compiler design objective, not an implemented scale claim for these entrypoints. Runtime parallelism has separate behavior. A future connector must record source, Core/toolchain versions, target, flags, selected profile and public interface/contract hashes.

## Editions and cross-layer compatibility

<a id="vc-020"></a>
### VC-020 - Both layers evolve under one contract

The paired specs and shared manifest describe one reviewed contract revision. Any change to observable semantics, input/output contexts, capabilities, private visibility, host transport or supported admission paths requires a paired review and conformance update. Pure placement/performance changes may preserve the contract but must not inherit unrelated new proof claims.

A version match checks editorial alignment, not compiler refinement. Source-lock checks detect unreviewed interface drift. Executable fixtures detect named regressions; they do not prove an unimplemented Surface connector. The maintenance guide requires source/spec updates in the same logical change and identifies which checks to run.

<!-- compatibility:start -->
| Contract | Surface | Core target / current boundary | Connector |
| --- | --- | --- | --- |
| [VC-001](../../surface/spec/SPEC.md#vc-001) - Meaning and representation | scalar-0-subset | wrapping System/storage/host words; Surface range guards needed | scalar-0-only |
| [VC-002](../../surface/spec/SPEC.md#vc-002) - Evaluation and control | scalar-0-subset | checked graphs, calls, loops and dispatch | scalar-0-only |
| [VC-003](../../surface/spec/SPEC.md#vc-003) - Every outcome has a contract | specified-candidate | both result contexts and refusal edges checked per profile | pending |
| [VC-004](../../surface/spec/SPEC.md#vc-004) - Custody survives every path | specified-candidate | System receipts and separate typed-storage ownership checks | pending |
| [VC-005](../../surface/spec/SPEC.md#vc-005) - Loans refer to actual backing | specified-candidate | common partitions and scoped views; wider loans are named APIs | pending |
| [VC-006](../../surface/spec/SPEC.md#vc-006) - Liveness is not validity | specified-candidate | retained-reference, arena and generation models; integration scoped | pending |
| [VC-007](../../surface/spec/SPEC.md#vc-007) - Values compose their duties | specified-candidate | generic typed storage is separate from concurrent System programs | pending |
| [VC-008](../../surface/spec/SPEC.md#vc-008) - Scopes own child work | specified-candidate | binary fork/join implemented; general observation collections pending | pending |
| [VC-009](../../surface/spec/SPEC.md#vc-009) - Cancellation is a protocol | specified-candidate | transaction and named I/O/reactor models; adapters remain scoped | pending |
| [VC-010](../../surface/spec/SPEC.md#vc-010) - Protocol safety and progress are distinct | specified-candidate | linked resources plus separate bounded network-progress API | pending |
| [VC-011](../../surface/spec/SPEC.md#vc-011) - Libraries declare the protocol once | specified-candidate | primitive-library laws and separate phase/instance models; generic same-shape source phases remain a known gap | pending |
| [VC-012](../../surface/spec/SPEC.md#vc-012) - Public contracts are closed | scalar-0-subset | source private frames/names; raw IR has no source visibility | scalar-0-only |
| [VC-013](../../surface/spec/SPEC.md#vc-013) - The selected host path must admit the values | specified-candidate | public read-only Rust-host export; separate C export admission | pending |
| [VC-014](../../surface/spec/SPEC.md#vc-014) - Structured traversal preserves access and indices | specified-candidate | admitted traversal Plan and Rust adapter; source connector pending | pending |
| [VC-015](../../surface/spec/SPEC.md#vc-015) - Surface must justify its translation | scalar-0-subset | common graph admission and model theorems; profile trust limits | scalar-0-only |
| [VC-016](../../surface/spec/SPEC.md#vc-016) - Profiles preserve semantics | scalar-0-subset | ordinary native analyses implemented; backend boundaries retained | scalar-0-only |
| [VC-017](../../surface/spec/SPEC.md#vc-017) - Runtime roots are explicit | specified-candidate | profile-specific native/runtime/target and interpreter limits | pending |
| [VC-018](../../surface/spec/SPEC.md#vc-018) - Errors retain the source cause | scalar-0-subset | source-aware Core diagnostics; richer cross-layer mappings pending | scalar-0-only |
| [VC-019](../../surface/spec/SPEC.md#vc-019) - Checking is bounded and reproducible | scalar-0-subset | current inference/generic checks; production parallel checking pending | scalar-0-only |
| [VC-020](../../surface/spec/SPEC.md#vc-020) - Both layers evolve under one contract | scalar-0-subset | paired specs, source lock and versioned conformance records | scalar-0-only |
<!-- compatibility:end -->

## Running the reference tools

From `core/`, with the toolchain in `lean-toolchain`:

```sh
lake build vive nativeC nativeRust
lake exe vive check examples/split-view.vive
lake exe vive check-exe examples/split-view.vive
lake exe vive run examples/split-view.vive
lake exe nativeC examples/split-view.vive > /tmp/vive-view.c
clang -std=c11 -O2 -pthread -Iruntime /tmp/vive-view.c runtime/runtime.c -o /tmp/vive-view
lake exe nativeRust export spec/examples/host.vive read_point > /tmp/vive-host.rs
```

Use the repository's [spec checks](../../docs/spec/README.md) for the paired documents, generated HTML, source lock and selected conformance fixtures. The [source guide](../examples/README.md) and [Core design](../DESIGN.md) retain additional examples and rationale. These commands do not route Core through root `./vive`.

## Formal-model and proof boundaries

The common program theorem covers its modeled runtime under library laws. The typed-storage ownership/slot models, retained-reference/device/reactor studies, scoped traversal, native adapters and read-only host rules each retain their separate evidence. A frontend/native renderer requires its own correspondence evidence before claiming to inherit a model theorem end to end.

Core's two-counter simulations establish universality under unbounded abstract storage, with bounded-storage failures separately modeled. They do not turn finite machine words into unbounded integers. The independent `proofs/lean/` two-stack project has its own toolchain and theorem scope; it does not prove this source frontend or Surface's grammar/lowering.

Full database parity, a full Surface compiler, every platform/driver adapter and universal performance superiority are not consequences of Core admission. The [research evidence map](../../surface/FEATURES.md) records current proofs, experiments, proposed features and their limits without merging these claims.

## Interface source appendix

The following source inventory is generated from the reviewed lock. Hashes detect drift; links identify the implementation associated with this edition. They are not a substitute for behavioral conformance.

<!-- sources:start -->
| Reviewed interface source | SHA-256 |
| --- | --- |
| [core/lean-toolchain](../lean-toolchain) | `55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea` |
| [core/lakefile.toml](../lakefile.toml) | `a354c28b0095ef0377da704c1f6cf2f3cc94d2fd5cbf8e7384ce3ada5581870e` |
| [core/FrontendMain.lean](../FrontendMain.lean) | `dfdd7a8cb6a35d7024f4f3a1896298276298008aa3ec97d20a9eb9c1fe383ec7` |
| [core/NativeMain.lean](../NativeMain.lean) | `1d756833ce73e4e52869c87a5114f98b6fc3d74107e9aa49d2377ed346ef23f1` |
| [core/RustHostMain.lean](../RustHostMain.lean) | `918664c2d595a5afe06ba37c53583dca99e7b360872744fa6a0dcaf31a4989dd` |
| [core/Vive/Frontend.lean](../Vive/Frontend.lean) | `784dd530a6cf3c886cf5ab9d0ff4d8a333db08c68a48675456e10dd7723d6cc4` |
| [core/Vive/SourceSlots.lean](../Vive/SourceSlots.lean) | `ffe054c840b1ad10a37e1629649dc1af559037b7a0f7053840ce90e7e35eb51c` |
| [core/Vive/SourceFiles.lean](../Vive/SourceFiles.lean) | `1ae81c54fec4f267db11c7654e6b68653f1be23c3df65548bdd38d8074ee5f02` |
| [core/Vive/FrameSyntax.lean](../Vive/FrameSyntax.lean) | `11ccdaca99c3be6a1feec8896ccf3fa1998491b7920d694f5d29e8ac79213361` |
| [core/Vive/FrameCalls.lean](../Vive/FrameCalls.lean) | `ee564c24a1526a9d1940ba4b539b2ae5ae7b7ecac3b0478e3551be3d97c72391` |
| [core/Vive/SystemOps.lean](../Vive/SystemOps.lean) | `d8c611b1bb316239853225b6b38dc2de8b0b731bc10f694fe693f67f312a7f86` |
| [core/Vive/Language.lean](../Vive/Language.lean) | `39dc9785936a8240a4094751d8f33aa93fe6c41d936510c49f76b6859287e631` |
| [core/Vive/LowLevel.lean](../Vive/LowLevel.lean) | `5a19665d56a2fbe88a109b635123af129fe602051bc587eabaa8ec0ac5270490` |
| [core/Vive/LowLevelRun.lean](../Vive/LowLevelRun.lean) | `3567836b6d6b9d41d780d4b099c5bdf8e32f943e4ffb2ba87f5cbe57f0a92d94` |
| [core/Vive/BufferExport.lean](../Vive/BufferExport.lean) | `b34fe8e650ba174183b1217ba190cdf9a20cf60975bd1f9db4a4097425f9b7aa` |
| [core/Vive/Std/Manifest.lean](../Vive/Std/Manifest.lean) | `823f0ae25ab023f1ec7dc9748f6a0e481d0eb90c5693035766768aeaaf94734d` |
| [core/Vive/Std/Primitives.lean](../Vive/Std/Primitives.lean) | `0d726967405d0e772cdf0c0e7bafa07e03cf866ea9342b524389c606d1e28000` |
| [core/Vive/RustHost.lean](../Vive/RustHost.lean) | `85f5d327d492d343c4fa9916968a50c34dec0abda21e6406017e415d249bc21c` |
| [core/Vive/ScopedTraversal.lean](../Vive/ScopedTraversal.lean) | `814ed9f4cf19b6047e3ccd4c2487eb19e529297734ffc78bd334c41a335bed6c` |
| [core/Vive/ScopedTraversalRust.lean](../Vive/ScopedTraversalRust.lean) | `f24ed6c9da3860e91519880e34f4b33fdeb39563fff2d62d4295c1aa4de8605a` |
| [core/Vive/Values/IR.lean](../Vive/Values/IR.lean) | `e3aa1e47564647a0b75b560aaef51b1dbde06fee73d2222a2905a20c5625159a` |
| [core/Vive/Values/Syntax.lean](../Vive/Values/Syntax.lean) | `ed1030796dedd317df969045aa8d7f4347fe39bb22f8683a5002284cfe7c0207` |
| [core/Vive/Values/Aliases.lean](../Vive/Values/Aliases.lean) | `5efb1b67933939fce8c953b3b16651bb60e480680aff05b5e0e6b247b7331430` |
| [core/Vive/Values/Check.lean](../Vive/Values/Check.lean) | `49edbf3019812245c4a27c8be712213ff0023765b772ebc2a7eda7bdffd3f4ef` |
| [core/Vive/Values/Instantiation.lean](../Vive/Values/Instantiation.lean) | `7bdb3201abbfe15317b6d2ce3d21c96b29a177981dbcce6c89f6e07e2c759945` |
| [core/Vive/Values/CLI.lean](../Vive/Values/CLI.lean) | `b3dec08560176aca889754c27ff6aea86aa588dc782d593e2833b62d24aca6e0` |
| [core/Vive/Values/Run.lean](../Vive/Values/Run.lean) | `13ad57905b68e357e945479a2a15fe219933b254df38fbebe6daf7de568bc2ae` |
| [core/Vive/Values/Native.lean](../Vive/Values/Native.lean) | `6ce9c2fa15d2023ed5307a527595be07f1a48ef1a4ebd2e6ec62eaa5784667d7` |
| [core/std/owned-vector.md](../std/owned-vector.md) | `f05236343d7058577f519b0ffd452f881a9c99d7966fd1caab84960f4dc4dd15` |
| [core/std/owned-collections.md](../std/owned-collections.md) | `4b32e82c87379bdbd1c785c78b838f38e16c8eea188067636de059796f584833` |
| [core/Vive/Values/KeyLower.lean](../Vive/Values/KeyLower.lean) | `de94da1875018da61cf7c7d441d73d483bace3abb12959078598665187e1f8fb` |
| [core/Vive/Values/KeyProcedures.lean](../Vive/Values/KeyProcedures.lean) | `8991551e88e6e95e5e7e0699455ccdad49a946986bdb3293f733dc88081a6227` |
| [core/std/structural_keys.vive](../std/structural_keys.vive) | `0b48cd172791fef8cce21b486c9b76e72120200b829387e47ed5558f40bc1be6` |
| [core/runtime/allocation.h](../runtime/allocation.h) | `66c51b2457d976b24dbadc9f43c2390d06c3feb0fdd657b470468a534f07c0c8` |
| [core/runtime/runtime.c](../runtime/runtime.c) | `b73c04ac0c7a08c4acfca15d2d165a0cbb425e1a8040347db74cbcd26ee0a488` |
| [core/runtime/values.h](../runtime/values.h) | `64b6b0b9e73f3c81dca287ff3d45bc810520b731a8ebca2b0618728a886d9bc0` |
| [core/design/protocol-obligations/README.md](../design/protocol-obligations/README.md) | `00512438fb19b5ed9b4c58493ed8e21f2e7bf6afe77029bc7b1a6634e6eff515` |
| [core/design/protocol-obligations/Custody.lean](../design/protocol-obligations/Custody.lean) | `3bf05220f3cc7f9a2857e743ccefd0e79f294da87e54538c57bf0277052904a1` |
| [core/design/protocol-obligations/Instances.lean](../design/protocol-obligations/Instances.lean) | `a7c04b8be71e6d11cfe490dcfce7ed39540e1657f07b1575ec752079cf4f7429` |
<!-- sources:end -->
