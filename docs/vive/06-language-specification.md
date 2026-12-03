# Vive provisional language specification

Revision 0.1 proposed a source language to guide the first frontend experiment. Its grammar, ownership rules and task notation describe that proposal. For the syntax accepted by the compiler, read the [Surface specification](../../surface/spec/SPEC.md). For procedure admission and execution, read the [Core specification](../../core/spec/SPEC.md).

The study implemented the arithmetic subset in the [root numeric compiler](../numeric-control.md) and tested resource handling in a separate [intermediate representation](07-resources-and-ssh.md#prototype-validation-boundary). Its [0.2 milestone](18-domain-frontend.md) added named numeric domains, range checks and inference for private helpers.

**Revision 0.2 design review:** the owner has reopened the source grammar, numeric model and architecture from first principles. Read [the agent-first design review](17-first-principles.md) for the current direction and experiment gates. The grammar and width-oriented defaults below describe the revision 0.1 control, including the existing prototype; they are not the frozen source model of the future language. Domain-directed local inference, stable boundary contracts, total agent task cost and bounded compiler work now lead the next candidate.

## Source and lexical rules

Candidate extension: `.vive`. UTF-8 source; ASCII identifiers `[A-Za-z_][A-Za-z0-9_]*`. Keywords cannot be identifiers. Whitespace separates tokens; it does not define blocks. `//` ends at newline; `/* */` comments do not nest. String literals use double quotes and escapes `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, and `\u{hex}` for a Unicode scalar. Invalid escapes/scalars are errors. Strings represent valid UTF-8; bytes are a distinct sequence. Integers are decimal or hexadecimal without implicit octal; underscores may separate digits. Floats require a decimal point or exponent and a contextual float type. Longest-token lexical matching applies.

Semicolons terminate declarations and simple statements. Braces delimit blocks. No automatic semicolon insertion or silent spelling repair. Canonical formatting uses four spaces and deterministic import order. Comments remain attached to syntax nodes during structured edits.

## Complete candidate grammar

EBNF uses quoted terminals, `|` alternatives, `{ }` repetition and `[ ]` optional groups. `IDENT`, `INT`, `FLOAT` and `STRING` are lexical tokens defined above. Keyword strings are reserved. Operators in `binary-op` are parsed by the precedence table below. This grammar describes the proposal, not the narrower prototype.

```ebnf
program       = module-decl, { import-decl }, { declaration } ;
module-decl   = "module", path, ";" ;
import-decl   = "import", path, [ "as", IDENT ], ";" ;
path          = IDENT, { ".", IDENT } ;
declaration   = [ "pub" ], { attribute },
                ( function | record | union | resource | interface | implementation | constant ) ;
attribute     = "@", IDENT, [ "(", [ IDENT, { ",", IDENT } ], ")" ] ;
type-params   = "[", IDENT, [ ":", path ], { ",", IDENT, [ ":", path ] }, "]" ;
type          = [ "&", [ "mut" ] ], type-atom ;
type-atom     = path, [ "[", type, { ",", type }, "]" ]
              | "(", [ type, { ",", type } ], ")"
              | "fn", "(", [ type, { ",", type } ], ")", "->", type, [ effects ] ;
function      = [ "unsafe" ], [ "async" ], "fn", IDENT, [ type-params ],
                "(", [ parameter, { ",", parameter } ], ")", "->", type,
                [ effects ], ( block | ";" ) ;
parameter     = [ "own" ], IDENT, ":", type ;
effects       = "!", "{", [ path, { ",", path } ], "}" ;
record        = "struct", IDENT, [ type-params ], "{", { field }, "}" ;
field         = [ "pub" ], IDENT, ":", type, ";" ;
union         = "enum", IDENT, [ type-params ], "{", variant, { ",", variant }, [ "," ], "}" ;
variant       = IDENT, [ "(", type, { ",", type }, ")" ] ;
resource      = "resource", IDENT, [ type-params ], ";" ;
interface     = "interface", IDENT, [ type-params ], "{", { function }, "}" ;
implementation = "impl", path, "for", type, "{", { function }, "}" ;
constant      = "const", IDENT, ":", type, "=", expression, ";" ;
block         = "{", { statement }, "}" ;
statement     = binding | assignment | return | if | while | for | match
              | scope | unsafe-block | "break", ";" | "continue", ";"
              | expression, ";" ;
binding       = ( "let" | "var" | "using" ), IDENT, [ ":", type ], "=", expression, ";" ;
assignment    = lvalue, "=", expression, ";" ;
lvalue        = IDENT, { ".", IDENT | "[", expression, "]" } ;
return        = "return", [ expression ], ";" ;
if            = "if", expression, block, [ "else", ( block | if ) ] ;
while         = "while", expression, block ;
for           = "for", IDENT, "in", expression, block ;
match         = "match", expression, "{", arm, { arm }, "}" ;
arm           = pattern, "=>", block ;
pattern       = "_" | INT | "true" | "false" | path, [ "(", IDENT, { ",", IDENT }, ")" ] ;
scope         = "scope", IDENT, block ;
unsafe-block  = "unsafe", block ;
expression    = prefix, { binary-op, prefix } ;
prefix        = { "!" | "-" | "&" | "&mut" | "own" | "await" }, postfix ;
postfix       = primary, { "(", [ expression, { ",", expression } ], ")"
                         | ".", IDENT | "[", expression, "]" | "?" } ;
primary       = INT | FLOAT | STRING | "true" | "false" | path
              | "(", expression, { ",", expression }, ")"
              | "(", ")" | "[", [ expression, { ",", expression } ], "]"
              | "new", type, "{", [ initializer, { ",", initializer } ], "}"
              | "spawn", IDENT, "move", "[", [ IDENT, { ",", IDENT } ], "]", block ;
initializer   = IDENT, ":", expression ;
binary-op     = "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">="
              | "+" | "-" | "*" | "/" | "%" ;
```

`&mut` is grammar shorthand for tokens `&` followed by keyword `mut`; intervening whitespace is allowed. Attributes are not an extensible execution mechanism. Initially only compiler-defined `repr_c`, `test`, and `specialize` are recognized; unknown attributes fail. Function declarations ending in `;` are legal only in interfaces/foreign interface units. A module implementation must supply each declared body exactly once.

Precedence, tightest to loosest: postfix; prefix; `* / %`; `+ -`; `< <= > >=`; `== !=`; `&&`; `||`. Binary arithmetic is left-associative. Comparisons cannot chain. Arguments and operands evaluate left to right; `&&`/`||` short-circuit. Assignment is a statement. Qualified names are resolved before member calls; ambiguity is an error.

## Values, types and layout

Built-ins: `bool`, `i8/i16/i32/i64`, `u8/u16/u32/u64`, `f32/f64`, `String`, `Bytes`, and unit `()`. `usize` is permitted only in explicitly target-dependent library interfaces and is not a wire format. Local integer literals infer from context, otherwise `i64`; a literal must fit its type. No implicit numeric, string, boolean, nullable, or pointer conversion. Checked conversion functions return `Result`.

Nominal records have private fields by default; `pub` exports them. Enums are closed tagged alternatives. `Option[T]` and `Result[T,E]` are standard-library enums. There is no universal null or implicit truthiness. Immutable bindings use `let`; `var` permits same-type reassignment with valid ownership. No uninitialized safe local exists. Match must cover every alternative; duplicate/unreachable patterns are diagnostics.

Record layout is opaque unless `@repr_c` is declared. Its target-specific size, alignment and padding are part of the generated ABI manifest. No stable Rust ABI is assumed. Serialization is a separate codec with specified ordering, scalar representation, numeric behavior and versioning. Maps do not acquire canonical iteration order merely because a serializer needs it.

Integer overflow, underflow, divide by zero, and signed minimum divided by -1 trap in every profile unless an explicit `checked_*`, `wrapping_*`, or `saturating_*` API is used. Bounds checks trap consistently. Safe code never obtains undefined behavior by selecting `speed`. Floating operations follow strict target-supported IEEE behavior; no fast-math transformations by default. NaN payloads, signed zero, parser rounding, and serialized float bits need explicit codec rules and Defra fixtures. Traps terminate a computation/process under the host policy; they are not recoverable `Result` errors and do not guarantee cleanup.

## Functions, generics and effects

Function parameters and return types are explicit. Public functions declare all effects; an omitted effect set means pure. Private effects may be inferred and must fit the enclosing declaration. Effects are finite nominal capabilities such as `alloc`, `io`, `net`, `clock`, `random`, `spawn` and `unsafe`; they do not prove termination, latency or absence of logical errors. Implementations cannot silently add effects to an exported interface.

Rank-1 generics are checked against explicit interface constraints. No implicit global instance search, higher-kinded inference, polymorphic recursion or user-defined operator overloading initially. One coherent implementation per interface/type pair. The size-oriented backend policy shares bodies only when representation and operation/effect contracts are compatible. Dictionaries, drop operations and runtime roots count in retained bytes. Hot concrete specializations may coexist with a shared fallback, under an explicit byte/throughput budget. Checks may be removed only when validated layout/range facts make failure unreachable; missing, timed-out or invalidated proofs retain the check. These choices preserve observable source semantics. The [controlled backend experiment](14-size-optimization.md) tests this policy; source generic checking, a sharing ABI and automatic proof/specialization selection are not implemented. Recursion is allowed, with ordinary stack/exhaustion limits.

Closures/function values have declared captures in the typed IR; borrowed captures cannot escape their owners. The initial source grammar uses named functions and task blocks. General closure literal syntax is deliberately deferred rather than left ambiguous. Metaprogramming is limited to compiler-owned derivations; no dynamic eval or implicit code loading.

`?` propagates the error alternative of a `Result` using a declared exact error type or explicit conversion. It executes all required scope cleanup before propagation. There are no unchecked exceptions in safe source. Panics/traps/abort are outside normal recoverable cleanup; native unwinding across FFI is forbidden. A future unwind mechanism would need a separate specification and tests.

## Ownership and borrowing

Non-copy values have one owner. Copyability is structural only for explicitly copy-safe scalar/aggregate types without resources or unique mutable state. `own value` transfers ownership and invalidates that binding. Resources can never be copied. Assignment disposes the previous ordinary owned value only through a valid synchronous drop rule; resource replacement requires an explicit terminal or transferring operation.

Moves from named non-copy bindings require `own`, including constructor arguments and return values. Fresh temporaries carry their owner directly. `?` consumes its result operand and transfers a successful payload; `await` consumes a task/future handle as a declared consuming operator. Neither operation permits subsequent use of a consumed named handle. Operators and temporary-owner rules require explicit tests in the production checker.

`&value` is a shared borrow; `&mut value` is exclusive. Many shared borrows or one exclusive borrow may be live, never both. Owners cannot move, close, reset an arena, or be destroyed while borrowed. The conservative first checker uses lexical lifetime bounds; it may reject valid code that a more advanced analysis accepts. References cannot be stored in a longer-lived value. Borrowed task captures cannot escape a scope.

An immediately awaited async call may hold a borrow if its future is tied to that owner and cannot escape. Scoped exclusive lending may also transfer an exclusive or provably disjoint mutable footprint to a child when the owner stays live, conflicting parent authority is suspended, and completion/join returns the permissions. Suspension and thread movement require the value/driver's declared policy; they are not inferred from handle size. Immutable sharing and transfer have separate contracts checked at library/FFI boundaries. This replaces the older blanket ban on borrowed task transfer with a precise scoped-lending direction. General Surface lowering remains unimplemented; Core's admitted traversal is a bounded existing instance. See the [recovered design](20-vive-2-design.md) and [Surface resource contracts](../../surface/RESOURCES.md).

## Must-finalize resource obligations

`resource Handle[S];` is proposed notation for an opaque, non-copy resource family. Its reusable interface specifies identity/backing, state transitions, access/dependencies, validity, representation, mobility, outcomes/effects and terminal/recovery policies. Libraries may model files, sockets, SSH channels, database leases/transactions/cursors, guards, permits, tasks, callbacks, devices and application-defined protocols through this common contract. The [general resource chapter](07-resources-and-ssh.md) retains SSH as one worked example; [Surface's profile catalogue](../../surface/RESOURCES.md) defines the broader acceptance coverage. Checked implementations must account for every resource parameter/local on each supported return/error edge. A successful resource return transfers the obligation to the caller; an error must finalize, transfer or explicitly return the remaining owner/pending obligation.

`using r = acquire()?;` registers cleanup immediately after successful acquisition, including expression temporaries. Owning resource parameters acquire an implicit cleanup obligation on entry. A consuming transition such as authentication owns the input while running: if it returns an error without the resource, it must finalize the input. On success, the returned resource carries the obligation to its new `using` owner. This prevents a failed transition from abandoning an owner between scopes.

Terminal actions are resource-specific: close, flush/sync, rollback, join, return-to-pool, unregister/drain, device completion and authoritative settlement are not interchangeable. An attempt may consume local custody and report its outcome, return a retry owner or retain an owned pending recovery state according to the contract. It cannot silently lose an obligation. Cleanup follows dependencies, using reverse acquisition order for ordinary nested scopes. The library owns its declared primary/cleanup-error policy; `CleanupError[E]` is one example rather than a universal wrapper. Automatic cleanup requires the function's result/error/effects and capabilities to admit those outcomes; otherwise checking rejects it.

Async cleanup follows its declared cancellation/shield/deadline policy. On deadline, use an admitted local abort, return a pending owner or transfer recovery responsibility according to that resource's contract. A cancellation acknowledgement is not automatically target quiescence, and a timeout gives no permission to free still-accessible backing. A library without a valid abort/completion policy cannot invent one. The checked policy remains conditional on the runtime/driver assumptions; it does not prove a remote peer closed, data was flushed, or a transaction committed after a partition. Crash, power loss, forced kill, abort, unsafe leaks and hostile foreign code remain outside the guarantee. Intentionally long-lived resources need an explicit service owner and shutdown/recovery contract.

## Structured runtime concurrency

`scope group { }` owns its child tasks. `spawn group move [a] { }` transfers declared captures; no implicit shared mutable capture is legal. The task result is joined with `await`. Normal scope exit joins remaining children. Error, early return or cancellation requests sibling cancellation, then waits for their bounded cleanup before cleaning resources borrowed by those children. Cancellation is cooperative at defined safepoints; blocking foreign calls need a documented interrupt/abort adapter.

Scope ownership of a job is distinct from observing its result. The recovered observation-collection design should allow ordinary scoped collections without storing jobs on a helper's stack. Dropping an observation does not discard the scope's child/result duty. Linear results require an admitted join/recovery/terminal policy on cancellation and unobserved completion. These are Surface integration requirements, not implemented source features. Preserve Core's bounded protocol/network progress evidence separately from the general absence of a deadlock theorem.

Schedulers and workers are optional imported runtime components. Pure kernels have none. Worker count, queue bounds, child count and per-operation budgets are explicit configuration with inspectable defaults. Channels are typed and bounded; send/receive report closure/cancellation. Locks are owned guards; no arbitrary lock guard across await. Atomic operations expose ordering explicitly. Safe memory access does not prove deadlock freedom, fair scheduling or distributed exactly-once execution.

## Modules, packages and foreign interfaces

Imports are explicit, qualified and acyclic for value initialization. Declaration-only interface cycles may be grouped into a strongly connected component if all public types and effects are explicit and layouts are finite. Otherwise reject the cycle with a shortest-cycle diagnostic. No effectful global constructors. Explicit application initialization owns services and tasks.

A package lock records compiler edition/version, content digests, dependency versions/features, target profile and generated-source inputs. Offline builds use only locked local artifacts. Foreign functions live in dedicated interface units with ABI, ownership, resource, nullability, error, threading, callback and unwind contracts. Safe wrappers validate representations. Unsafe calls require an explicit `unsafe` block; unsafe does not silently discharge a must-finalize obligation.

WIT resource handles and C opaque handles use separate adapters. Async/fallible release cannot be assumed from a host destructor signature; expose an explicit `close` result and use destructor release only as a fallback. Host imports are capabilities, not ambient permission to open files or sockets.

## Toolchain, evolution and implemented subset

Proposed commands: `vive check`, `build`, `run`, `test`, `fmt`, `api`, `trace` and `explain`. Diagnostics carry stable code, source span, symbol, expected/actual type, related span, and a bounded suggested edit with a revision precondition. Human diagnostics are views of the same data. Release debugging keeps optional split symbols/source maps; profiler metadata and instrumentation are removable without changing safe semantics.

The feasibility frontend's native `size` profile checks once and selects the smallest linked artifact across O3/Os/Oz; equal sizes prefer O3, then Os. Build JSON records all three backend costs and commands. Native `dev` and `speed`, and Wasm profiles, use a fixed optimization level. `--export` selects explicit ABI roots; default exports remain unchanged for compatibility. Native unwind tables default to keep; omission requires an explicit build option with its own stack-walking/profiling contract. Arithmetic traps remain enabled in every case.

The current feasibility compiler implements only typed `i64`/`bool` functions, locals, reassignment, arithmetic/comparisons, if/while, calls and return, lowered to C and compiled by Clang. It does not implement the module, resource, borrow, generic, effect, package or async rules above. Resource obligations are evaluated by a separate acyclic JSON CFG checker with a controlled SSH simulation. Those experiments are not a sound full implementation of this specification.

The prototype additionally implements the reserved intrinsic `wrapping_add(a: i64, b: i64) -> i64`, explicitly modulo 2^64. This is required for Defra's integer counter operand rule. Ordinary `+` retains its overflow trap in every profile. Native/Wasm boundary cases are compared with Go and Rust controls; the [Defra follow-up](15-defra-baselines.md) states the scalar primitive's limits. Other `wrapping_*` APIs remain outside the executable subset.

Changes to parsing or semantics require an edition/version change, migration diagnostics and old/new fixture suites. Binary ABI and serialized wire formats are independently versioned. Self-hosting, general macros, runtime reflection, a custom IDE, a package registry, GPU support and full DefraDB are outside the first MVP.
