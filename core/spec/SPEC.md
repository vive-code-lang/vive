# Vive Core specification

How Core checks a procedure, tracks its resources and runs the resulting graph.

<!-- edition:start -->
> **Paired edition 0.1-draft.523 / contract 535.** The [CPU profiles](../../docs/spec/CPU.md) identify the implemented interfaces. The review covers interface source at `11e9a6f7184572c9aff81c52fe92c1e5eed51532`.
<!-- edition:end -->

A Core procedure declares what its caller supplies and what the caller gets back on success or refusal. Before execution, the checker follows each possible continuation and verifies that it receives the values and permissions it needs. [Surface](../../surface/spec/SPEC.md) lowers its procedures to this same graph.

Start with the [split-view example](#a-complete-ordinary-program) to follow one allocation from acquisition to release. If you already have a program, use the [rule map](#typed-cpu-programs) to find its contract or the [reference tools](#running-the-reference-tools) to inspect it. The [Core guide](../README.md) covers setup.

## Scope, status and notation

In a rule, **MUST**, **MUST NOT**, **SHOULD** and **MAY** specify requirements for the named profile. A `VC-` identifier links the corresponding Surface and Core rules. A `C-` identifier is specific to Core. The [compatibility table](#vc-020) lists the implementation status of each shared rule and links to the companion text. The [CPU conformance table](#cpu-conformance) links the rules to executable clients.

![Surface lowers to a checked Core graph, with separate boundaries for modeled and native execution](../../assets/spec/layers.svg)

**What does a context describe?** A *place* holds a value of a declared type, such as a record or one of its fields. A procedure names its inputs and outputs in *slots*. A slot is *live* when it holds a value and *vacant* when it can receive one. A *loan* gives access to an existing place for a checked lifetime. A *grant* permits a particular protocol operation. A *context* describes the slots and grants available at a particular point in the graph.

**What does the checker establish?** A successful check means the graph satisfies the admission rules for its profile. A running procedure can still take its declared refusal exit, for instance when an index is out of bounds. A fault has a separate path. The [proof boundaries](#formal-model-and-proof-boundaries) identify the model and premises of each guarantee. Native execution additionally depends on the C renderer, toolchain and host.

| Profile | Entry point | What it covers |
| --- | --- | --- |
| Core procedures and protocol libraries | `vive check`, `Vive.Compiler.check`, `Vive.Compiler.load` | Named slots, declared exits and grants. The scheduler certificate covers the projection onto its modeled word banks. |
| Typed storage | [Typed slots](#vc-007) in a Core procedure | Nominal resources, generic buffers, scoped loans and joined workers in the checked graph. |
| Borrowed Rust bindings | `nativeC bind-rust FILE OUT_DIR PROCEDURE SYMBOL` | Borrowed inputs and checked exit payloads through the native C worker. |
| Experimental owning Rust bindings | `nativeOwn SOURCE API HOST_METADATA OUTPUT`, `Native.HostOwning.bundle` | Nominal host grants, native owners, loans from the receiver and synchronous byte inputs. See [provider admission](#vc-013). |
| Scoped traversal | [`Vive.ScopedTraversal` plan API](#vc-014) | Chunk, index and loan traversal, with a Rust adapter. Construct a plan through the API. |
| Additional formal studies | [Named Lean models](#formal-model-and-proof-boundaries) | Retained references, sockets, reactors, devices and queue pools. Each model defines its operations and premises. |

## Typed CPU programs

A CPU program can combine Surface functions with handwritten Core procedures. Each call must satisfy the selected declaration's entry contract and account for the live places on both exits. An export must also satisfy its host ABI. Consult the [CPU target matrix](../../docs/spec/CPU.md) for the supported systems and release checks.

| Question | Rule |
| --- | --- |
| What can a slot hold, and how does arithmetic behave? | [Values](#vc-001), [records and storage](#vc-007) |
| What is live after a branch, call or refusal? | [Procedure contexts](#vc-002), [outcome edges](#vc-003), [ownership](#vc-004) |
| Can I lend a field or a byte range? | [Loans](#vc-005), [reference validity](#vc-006), [traversal API](#vc-014) |
| Who settles work after a join or cancellation? | [Child work](#vc-008), [cancellation](#vc-009), [communication](#vc-010), [resource protocols](#vc-011) |
| What does another module or host need to call me? | [Public contracts](#vc-012), [host calls and exports](#vc-013), [runtime requirements](#vc-017) |
| What can I learn from a check, build or diagnostic? | [Admission](#vc-015), [optimization](#vc-016), [diagnostics](#vc-018), [compiler capabilities](#vc-019) |
| Will the same program work with another edition? | [Compatibility and conformance](#vc-020) |

[Surface S-MODULE-023](../../surface/spec/SPEC.md#s-module-023) defines composition by procedure. A recursive component must satisfy its call contracts, and a host entry's signature determines its ABI. The [earlier profile](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/core/spec/SPEC.md) applied restrictions to entire graphs, caller counts, owner positions and emission size. Read its recorded refusals in the context of that revision.

## A complete ordinary program

The [split-view program](../examples/split-view.vive) allocates two words. Each child can edit one word. After the children finish, the parent reads the second word and releases the allocation.

```vive
proc main in buffer value ok value:word err -
  owner.new buffer 2 else failed
  views buffer fork (write 0 1 store 0 7) (write 1 1 store 0 11) else drop
  owner.load value buffer 1 else drop
  release buffer
  return ok
drop:
  release buffer
failed:
  return err
end
```

Read the header first. `in buffer value` gives `main` two vacant slots. `ok value:word` promises a live word in `value` on success. `err -` promises that both slots are vacant on refusal. Follow `buffer` to see which continuation has to release it.

| Operation | On success | On refusal |
| --- | --- | --- |
| `owner.new buffer 2` | `buffer` owns the two words. | Jump to `failed` with both slots vacant. |
| `views buffer fork …` | The children store `7` and `11` at local index zero of their respective ranges. The parent regains the complete buffer. | Jump to `drop` with `buffer` still live. |
| `owner.load value buffer 1` | `value` receives `11`. Release `buffer` and return `ok`. | Jump to `drop` with `buffer` still live and `value` vacant. |

At `drop` the checker can merge the two incoming paths because both carry the same live owner. `release buffer` consumes it and falls through to `failed`. At `failed` the path from `owner.new` and the path from `drop` now agree on the empty refusal context.

From `core/`, run `lake exe vive run examples/split-view.vive`. The JSON observation has `status` set to `ok`, a release receipt in bank 0 and `word` set to `11` in bank 1. To see exactly which edges meet at `drop`, run `lake exe vive ssa examples/split-view.vive main` and find the `phi` that selects the owner arriving from either refusal edge.

## Ordinary source and grammar

The grammar below describes the shape of a line-oriented Core procedure, including the System operations used by the split-view example. The [typed storage](#vc-007) and [host](#vc-013) rules define additional types and operations. For a Surface body inside a Core procedure, see [file-authored procedures](#file-authored-procedures).

`import-line` describes a lowered dependency. The [file reader](#importing-files-modules-and-procedures)
binds source selections and re-exports, gives each provider its own row
and renders module names as file paths. A protocol such as `std.channel`
becomes the library word `channel`. The [import grammar proof](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/Imports.lean)
relates these words to the Core directive and library readers.

<a id="c-lex-001"></a>
**C-LEX-001 - Lines and names.** A Core file is UTF-8. Start each declaration header, instruction and `end` on its own line. Within parentheses a newline acts as whitespace, even when the next token starts in column 1. The first newline outside parentheses ends the logical row. The [row reader proof](../../proofs/lean/ViveProofs/CoreSyntax/File/Continuation.lean) relates a continued row and its end to the original lexical spans. The [paired grammar](../../proofs/lean/ViveProofs/CoreSyntax/Composition/Grouping.lean) groups the same spans before reading Core words. Indent any `frame-clause` rows under the header. A frame ends at the next declaration or the end of the file. A label can occupy a line by itself or precede the instruction it names. `#` and `//` start line comments. `/*` starts a block comment that ends at the first `*/`. Comments separate words, so `set/* copy */result n` reads as `set result n`. Line breaks and character columns keep their original positions. Inside a [quoted argument](#quoted-byte-arguments) or a literal assembly instruction, comment markers are data. A literal assembly instruction ends at its physical newline. Outside quotes, nested type arguments and bracketed slot dimensions, the tokenizer splits on whitespace and treats each parenthesis as a token. Other punctuation stays with its token.

Names are case-sensitive. The first character must satisfy Lean's `Char.isAlpha` or be `_`. Subsequent characters can satisfy `Char.isAlphanum` or be `_` or `-`. A `PERMIT-SEGMENT` names one part of an effect or a field projection. It begins with an ASCII letter or `_` and continues with ASCII letters, digits or `_`. The root after `@` accepts a full operand name or a decimal index. See the [identifier predicate](../Vive/Identifier.lean) and [line tokenizer](../Vive/Source/LineLexer.lean).

`NL` is a line boundary after removing comments and empty lines. `NAT` is a nonnegative decimal literal accepted by `String.toNat?`. A `WORD-LITERAL` fits in 64 unsigned bits and uses decimal digits or a hexadecimal spelling beginning with `0x` or `0X`. A `DECIMAL-WORD` has the same bound and uses decimal digits. A [`TABLE-WORD`](#literal-tables-and-row-offsets) also accepts Surface integer spellings. View indices and lengths are natural numbers. `TYPE-ARG` is a storage type. `TYPE` can also carry procedure loan origins. `ROLE-HEADER` is a [function or procedure header with typed roles](../../surface/spec/SPEC.md#declare-inputs-and-the-two-exits). The [operation table](#system-instructions) gives the arity of each System primitive.

```ebnf
document = { import-line }, { frame | procedure } ;
import-line = "import", ( library | PATH, [ "as", NAME ] | "proc", NAME ), NL ;
library = "channel" | "publication" | "transaction" ;
frame = [ "pub" ], "frame", NAME, field, { field }, NL, { frame-clause } ;
frame-clause = ( "expose", { NAME } | "state", NAME, { NAME } ), NL ;
field = NAME, ":", TYPE-ARG ;
frame-ref = "%", NAME, { ".", NAME } ;
capability = "@tx" | "@rx" | "@pub:", PUBSTATE | "@txn:", TXNSTATE ;
formal = [ "val" ], NAME, [ [ "?" ], ":", TYPE ] ;
entry-item = formal | frame-ref | capability ;
signature-list = "-" | entry-item, { entry-item } ;
exit-item = NAME, [ ":", TYPE ] | frame-ref | capability ;
exit-list = "-" | "=", { exit-item } | exit-item, { exit-item } ;
typed-slot-group = [ "val" | "read" | "edit" ], { NAME, [ "?" ] }, NAME, [ "?" ], ":", TYPE, [ "," ]
                 | ( frame-ref | capability ), [ "," ] ;
procedure = ( raw-header | ROLE-HEADER, "=", "core", [ "(", NAME, ")" ] ), NL, { line }, "end", NL ;
raw-header = [ "pub", [ "policy" ] ], "proc", NAME, [ "cold" ], [ "deadlock_free" ],
             ( "in", signature-list | "(", { typed-slot-group }, ")" ),
             "ok", exit-list, "err", exit-list, [ "!{spawn}" | "!{}" ] ;
line = [ NAME, ":" ], [ instruction ], NL | unwind-row ;
unwind-row = "unwind", unwind-item, { unwind-item }, NL ;
unwind-item = place | "{", [ OPERAND-NAME, "=" ], place, { place }, "}" ;
instruction = primitive, [ edges ]
            | "jump", NAME | "branch", NAME, NAME | "return", ( "ok" | "err" ) | "fault"
            | ( "call" | "call.isolated" | "call.permit[", [ permit, { ",", permit } ], "]" ), NAME, [ cut ], [ edges ]
            | "tail", NAME, [ cut ]
            | "fork", NAME, NAME, cut, "->", NAME, NAME
            | "dispatch", NAME, "in", NAME, { NAME }, "with", cut,
              "->", NAME, NAME, [ NAME ]
            | "taildispatch", NAME, "in", NAME, { NAME }, "->", NAME ;
edges = "?" | "else", NAME | "->", NAME, [ NAME ] ;
permit = PERMIT-SEGMENT, { ".", PERMIT-SEGMENT }, "@", ( NAME | NAT ), { ".", PERMIT-SEGMENT } ;
empty-cut = { CUT-CAPABILITY }, "-", { CUT-CAPABILITY } ;
cut = empty-cut | ( NAME | frame-ref | CUT-CAPABILITY ), { NAME | frame-ref | CUT-CAPABILITY } ;
operand = NAME | WORD-LITERAL ;
bank-operand = NAME | DECIMAL-WORD ;
primitive = system-op | library-op | "views", NAME, view-program ;
system-op = ( "set" | "ctz" | "owner.new" | "owner.grow" ), NAME, operand
          | ( "add" | "sub" | "mul" | "and" | "or" | "xor" | "shl" | "shr" ), NAME, operand, operand
          | ( "eq" | "lt" | "le" ), operand, operand
          | "owner.load", NAME, NAME, operand
          | "owner.store", NAME, operand, operand
          | "copy", NAME, bank-operand, NAME, bank-operand, bank-operand
          | ( "move" | "restore" ), NAME, NAME
          | ( "release" | "clear" ), NAME
          | "save", NAME, bank-operand
          | "cleanup" ;
library-op = ( "channel.send" | "channel.recv" | "channel.try-send" | "channel.try-recv" ), NAME
           | "publication.publish", NAT
           | "channel.close-tx" | "channel.close-rx" | "channel.peer-closed"
           | "publication.acquire" | "publication.read"
           | "transaction.poll-cancel" | "transaction.submit" | "transaction.reconcile" | "transaction.abandon"
           | "transaction.finish-applied" | "transaction.finish-unapplied" ;
view-program = "skip" | "load", NAT | "store", NAT, NAT
             | "seq", "(", view-program, ")", "(", view-program, ")"
             | "fork", "(", access, NAT, NAT, view-program, ")",
                       "(", access, NAT, NAT, view-program, ")" ;
access = "read" | "write" ;
```

Write `x:word`, `%Vector.live` and `@txn:fresh` without spaces inside a token. `PUBSTATE`, `TXNSTATE` and `CUT-CAPABILITY` come from the [selected protocol library](#vc-010). Compilation requires at least one procedure, with a nonempty body and an instruction for each label. Slot, procedure and label names must be unique in their respective scopes. See the [signature parser](../Vive/Source/Signature.lean) for the entry and exit forms.

Protocol states occupy a separate position in the header. `@txn:fresh` and `@pub:root` denote their respective states even in a module importing types named `fresh` and `root`. Value slots can use the imported types. [Nominal substitution](../../proofs/lean/ViveProofs/CoreSyntax/Protocol/Nominal.lean)

### Importing files, modules and procedures

Write `import util.steps` to bind a module or `import "dir/steps.vive"`
to bind a file. Both make public members available under `steps`.
A quoted path is relative to the importing file and uses text literal
escapes. For example, `import "caf\u{e9}.vive" as cafe` selects
`café.vive`. The [path decoding proof](../../proofs/lean/ViveProofs/Grammar/Literals/Strings.lean)
equates the decoded path to the sequence of scalars of that text literal.
The module name resolves in the package or under the standalone module
root. An explicit `module util.steps` declaration must agree with a
named import. `std` selects the installed library. A direct command
such as `vive signature std.search` selects that same module. Use
an explicit file path to select a local copy.

For example, `import low as l (Cell, read as get), high as h` selects
the types `l.Cell`, `Cell` and `h.Cell` and the procedures `l.read`,
`get` and `h.read` from their respective providers. A short name
cannot replace a built-in numeric conversion such as `u8`. A type
selection cannot take a built-in type name such as `owner`. A `bytefields`
layout, code family or table can share a built-in type's spelling. Type
positions still refer to the built-in type. Imported declarations must
have legal names in their defining files. Physical procedures, including
methods, ambient operations and assembly leaves,
reserve numeric conversion names even in a standalone file. `Cell` and
`l.Cell` denote the same type. Two qualifiers for one file preserve
one identity. `pub import low (Cell as Row)` gives callers of this
file access to `Row` with the original layout, permissions and public
inherent methods. Only the module declaring the type can supply those
methods. Explicit receiver selections still apply in the caller.
For the import scope, [`stable_type` and `exact_type`](../../proofs/lean/ViveProofs/CoreSyntax/Import/Nominals.lean)
show that a unique short selection binds the provider's nominal identity
and that changes to unrelated exports leave its lookup unchanged.
The entry file follows the same rules. A dependency must import an
entry type to use it. For an ordinary name, [`entryBinding` and
`shadowedNominal`](../../proofs/lean/ViveProofs/CoreSyntax/Headers/Frame.lean)
show how lexical bindings take precedence and how a type parameter
can shadow the entry type.
For a generic procedure, [`Tokens.headers`](../../proofs/lean/ViveProofs/Parser/Headers/Source.lean)
ties the body's parameter scope to the parsed declaration. Written
types and inherited slots use the same parameters.
For template literals, [`builtinType` and `literalConversion`](../../proofs/lean/ViveProofs/CoreSyntax/Headers/Frame.lean)
show that built-in type and numeric conversion names retain their spelling.

A literal qualifier in a template belongs to the file that wrote it.
A caller’s static loop cannot replace a literal in the helper’s type
annotation or omitted default. Pass the column to the helper for a
row-dependent extent. An index forwarded by `..` uses the scope of
each name in the written path. A forwarded role tries its exact
column name before the quoted spelling.
In a shared signature, `q.Item[]` borrows elements of the type
imported as `q.Item` by the defining file.
If that file imports `steps as row`, `row.advance()` needs the corresponding
export. A missing export [cannot select a receiver method](../../proofs/lean/ViveProofs/CoreSyntax/Import/Methods.lean)
even when an input has the same name.

Physical procedures use the same names. After `import schema as s (Row as Item)`,
`rows:slice<Item>` and `row:s.Row` use the same host record. A selector such as
`field amount row Item.amount` resolves the record and keeps the field name.
A procedure and a type MUST have distinct names wherever both are
visible, including through a sibling's re-export. The
[constructor check](../../proofs/lean/ViveProofs/CoreSyntax/Import/Workers.lean)
allows a `bytefields` layout to share a procedure name.

Use the same selection or re-export for a code family or table.
For example, `import sensor (Field as Channel)` gives `Channel`
the original member order and column values. Names used to define
the columns resolve in `sensor` even when a caller has its own
code family with the same name. A variant supplies its own family
of zero-based case ordinals. Declaring an explicit family with that
identity is a duplicate, including in a private scope.

A selected code family can share a local name with a type, layout or
frame. Either declaration can be the import. One side must supply only
the family and its columns, the other only the type, layout or frame.
Each declaration keeps its own visibility.
For example, after `import palette (Color)` and `type Color = u8`,
`c:Color` uses one byte and `Color::Blue` reads the imported integer.
A column declared `u8<Color>` resolves its labels in that family.
[Source and packed examples](../tests/integration/packages/import_types.py)

Selection and re-export also apply to published templates. If a
declaration family and a signature share a name, both retain it through
each binding. In a family with parameter `name`, `fn name:Echo` or
`proc name:Split` uses the supplied name. The signature retains the
declaring file’s types and roles. In a header, `row(..):Cell` opens one
record and `..row:Cell` splices the input signature named `Cell`. These
forms keep their meaning when an import supplies both names.
A declared type in a field, alias target or procedure role keeps its
identity in a consumer with a same-named type parameter. Constructors,
generic calls, indexed edits and windows use the same declared type. The
[scope rule](../../proofs/lean/ViveProofs/CoreSyntax/Headers/Frame.lean)
excludes parameters of the declaration that supplied the type.
The [type reader](../../proofs/lean/ViveProofs/CoreSyntax/Types/Resolve.lean)
selects the declared constructor even before the scope has its layout.
Nested host selections use the original record and accessor in the host ABI.
[Lexical selection and re-export](../../surface/spec/SPEC.md#resolve-names-and-bind-foreign-procedures)

A protocol import such as `import std.channel` enables that library's
instructions in the declaring file. It grants no initial protocol state
to a caller. Protocol imports precede declarations.
[Import reader](../Vive/Source/Imports.lean) · [Export table](../Vive/Source/Exports.lean)

The [source import proof](../../proofs/lean/ViveProofs/CoreSyntax/Import/Group.lean)
describes each qualifier, selection and re-export across continuation lines.
The [discovery proof](../../proofs/lean/ViveProofs/CoreSyntax/Import/Discover.lean)
locates every file dependency in a visible declaration and proves that
their line numbers are nondecreasing.

The loader’s [file traversal](../Vive/Source/Reachable.lean) includes the root and every reachable dependency, even in a cycle. On the recorded adjacency lists it removes the root from the worklist once plus one item per edge from each reachable file. Repeated entries count as repeated edges. [Reachability](../../proofs/lean/ViveProofs/Imports/Closure.lean) · [Work bound](../../proofs/lean/ViveProofs/Imports/Cost.lean)

To supply a procedure at composition
time, put `import proc NAME` in the file that uses it. The selected provider's
actual signature determines argument modes and both continuations. The call
requires one public worker. Re-exports of that same worker count once.
For example, the
[shared AAC coupling pass](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/aac/coupling/apply.vive) declares
`import proc aac_cce_span`. Its fixed and floating roots each supply a
definition. Package implementations use their package binding environment.

A procedure parameter cannot replace a different procedure or a value
type in the same file. If `import prices (price as get)` conflicts
with `import proc get`, rename the selection or remove the parameter
to call the selected worker. The [worker binding proofs](../../proofs/lean/ViveProofs/CoreSyntax/Import/Workers.lean)
show that a successful selection check preserves the provider’s worker
identity under the local name, including each selected interface method.
Supplying procedure parameters leaves all existing procedure bindings intact.

When a procedure parameter or a sibling procedure has the same name as
a visible numeric table, `rate[i]` indexes the table and takes the error
exit for an out-of-range index. A call such as `rate(edit amount)`
selects the procedure. For a scalar read outside a template with no
same-named local place, [`indexed_worker`](../../proofs/lean/ViveProofs/CoreSyntax/Import/Methods.lean)
shows that a known table uses its lexical worker key, independently of
the file’s procedure bindings.

## Physical values and arithmetic

<a id="vc-001"></a>
### VC-001 - Meaning and representation

#### Words and full products

A [code family](../../surface/spec/SPEC.md#s-frame-003) assigns word values to names, starting at zero and incrementing unless a member supplies an explicit value. Put the members after `=` on the header row or indent them below the header. Write each assignment, such as `Blue=7`, on one row. In an indented logical body, `Color::Blue` supplies its assigned value as a word literal. In a family-qualified set or a match arm with `as Color`, the enclosing qualifier supplies the family. Publish the family and any requested lookup with `pub codes` or `pub static codes`. Importers can generate workers from public rows. Unmarked families and tables stay in their defining file. An optional C macro, with a conventional or explicit name, exposes the same members and values in the generated package header. The C table list and C++ enum use the declared family name across imports. Choose the integer carrier for a field independently. [Code families in packages](../design/packages.md#share-integer-codes-with-a-c-or-c-caller)

An indexed Surface selection supplies its position as a decimal literal in each generated declaration or statement. For `static for i, name in Color`, the first member gives `i` the value 0. A reference to `Color::{name}` supplies that member’s assigned code. With `static for i, n in 3..=4`, the pairs are `(0, 3)` and `(1, 4)`. A named source or range shares a logical line with the loop header. Inside parentheses, line breaks can separate a bound from the range marker. The Core checker sees both substituted values. A named static table supplies the same checked cells in source and in a compiled package. Use an inline list for cells that read enclosing static bindings.

Write `static for`, the column names and `in` directly in the
[Surface template](../../surface/spec/SPEC.md#expand-declarations-at-compile-time).
The selector reads the enclosing scope before the new row binds its columns.
Given `static n := 3`, the body of `static for n in ..n` reads 0, 1 and 2
in turn. After the loop, `n` is 3 again. A supplied cell keeps its own
scope even when an inner row binds one of its names.

A Surface [column](../../surface/spec/SPEC.md#update-places-and-branch-on-a-condition)
can select an expression per row. `each` supplies the corresponding
tuple operand. `all` and `any` lower to ordered short-circuit tests.
The expanded procedure uses ordinary Core calls, branches and places.

In a Surface template, `row.field` and `Code::field` keep the name
`field` even after a line break inside parentheses. Use `row.{field}`
or `Code::{field}` to select the bound name. Call labels follow the same
rule when `:` starts the next line. Use `read({field}: value)` to select
the label. For an input group `..r:Row`, `r.{field}: value` names
one of the group's flattened inputs.

A bare name selects a table or code family. Add `(..)` to select
product fields. A row cell can carry either selector into a nested
loop. Backticks preserve the table’s name, including hyphens,
in declarations, imports and selections. A table and code family of
the same name are ambiguous.
The [pixel example](examples/static-named-rows.vive) uses the table
`Pixel` to declare the product `Pixel`. Its two channels carry weights
7 and 11. The program returns `2 * 7 + 3 * 11`, or 47.

Surface substitutes a signed cell as a grouped value. A typed
primitive cell supplies its checked integer type. For a row
`i8(-128) -1` and binders `x y`, `x +% y` selects signed byte
addition and yields 127.

In an indented logical procedure, `n +%= step` reads `n`, adds `step` with wrapping arithmetic and writes the result to the same place. Write the infix operator literally. A static row can supply a complete operand or select a function to perform the calculation.

Under the [Surface trap policy](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision), a failed integer check runs pending scope cleanup and reaches `fault` at the operator or conversion. Core checks the disposal obligations there and in calling frames. There is no ordinary return or refusal from this edge. A scalar C export returns false and leaves fresh output pointers untouched. [Reference and native cases](../tests/integration/source_forms/logical_calls/scalars.py)

A logical `nameof(Color, tag)` uses an immutable byte literal and a checked window. For equally spaced tags, [the index](../../proofs/lean/ViveProofs/Codes/Spelling/Rows.lean#L28) is the distance from the first tag divided by the spacing. A nonzero remainder or an out-of-range index takes the refusal path. The offsets use the smallest of 1, 2, 4 or 8 bytes that holds the end of the literal. For irregular tags, binary search compares sorted keys. Keys and offsets share the smallest of those widths that holds both the largest tag and the end of the literal. Only used spellings require storage. The existing byte-view lifetime and refusal rules apply.

A fixed array dimension uses [constant arithmetic over member values, unsigned columns and family sizes](../../surface/spec/SPEC.md#s-frame-003). Surface resolves the count to a positive decimal integer before Core type checking. A local function’s parameter types use the same lexical scopes as declarations in the enclosing body. In an explicit type argument, names in the type and its dimension can be quoted. For example, `u8[0x10]` has the type and ABI of `array<u8,16>`.

With a column schema, each tag identifies a dense row. A quoted suffix selects a declared column. For example, `` Event::Stop.`mask` `` reads the `mask` column and `Event::Stop.mask` computes the one-bit mask. A family annotation such as `event:u8<Event>` resolves each bare member to its word value before emission. A `u16<Event.mask>` column uses that value as a bit position and accepts `0` for the empty mask. In a generated column, an annotation, unsigned selector or byte splice uses the file that supplied its catalog name. This includes protected paths such as `` `my-data`.Event `` and rows contributed by a fragment. A sibling declaration in the same instance wins. Write header keywords such as `columns` and `lookup` literally. An unsigned attribute generates a table of its declared width. The backing numeric worker for `Family::column[row]` or `Family::Member.column` is `Family.column`. The period separates the family from the field, including when either name contains an underscore. The worker shares the visibility of its declaring family. A code family and a numeric table of the same name in one file have independent visibility and must use distinct column labels. Surface resolves `Family::*.len` to the number of members before Core admission. A floating attribute generates a word table of directly rounded bits in `u32` for binary32 or `u64` for binary64. Both use source row order. Logical indexing returns the float at its declared precision. The header retains named codes, column metadata and literal byte attributes for C callers. [Attribute schema and example](../../surface/spec/SPEC.md#attach-columns-to-a-code-family) · [Emitted tables](../../proofs/lean/ViveProofs/CodeColumns/Projection.lean)

A `word` is an unsigned 64-bit scalar. The System profile also tracks vacant slots and ownership of modeled allocations. `add`, `sub` and `mul` wrap modulo `2^64`. `lt` and `le` compare unsigned values. `and`, `or` and `xor` operate bitwise. `shl` and `shr` reduce the count modulo 64. `ctz 0` gives 64. Rust hosts represent words with `u64`. A Surface domain that can refuse overflow needs a guard or a proof that the result fits. For division, signed operations and floating point, see [typed storage](#vc-007).

A [fixed-width integer](../../surface/spec/SPEC.md#built-in-value-types)
keeps its signedness and width in a procedure or record field. A
domain declared by its bounds uses signed or unsigned 64-bit storage.
A domain declared with a built-in integer type keeps its representation.
[Object layout](#vc-007)

The [word product module](../std/word_product.vive) also supplies `wide_divmod hi lo divisor`. It divides `hi * 2^64 + lo` by an unsigned word. It returns a word quotient and remainder when `hi < divisor` and refuses when the divisor is zero or the quotient exceeds a word.

In typed storage, `mulhi dst a b` reads both unsigned 64-bit word operands and writes the upper word of their mathematical product to `dst`. The result is `floor((a * b) / 2^64)` and is defined for every pair of words. The ordinary `mul` instruction supplies the lower word. The standard library's `product` procedure returns both. For example, squaring `0xffffffffffffffff` gives `0xfffffffffffffffe` in the high word and `1` in the low word. [Word product library](../std/word_product.vive) · [Executable example](examples/storage-word-product.vive)

The scalar C validator checks both assignments when the compiler emits an adjacent high and low multiplication as a single block. The public result and refusal match the selected source. Each C budget of `n` blocks corresponds to a budget between `n` and `2n` in the typed worker graph. A paired product in a worker with external calls consumes two deterministic Core instructions, and both executions supply the same arguments to the next provider. [Paired block proof](../../proofs/lean/ViveProofs/Renderer/Product/Group.lean) · [External execution](../../proofs/lean/ViveProofs/Renderer/Hosted/Execution.lean) · [Public C result](../../proofs/lean/ViveProofs/Exports/Call.lean)

#### Fixed-width integers and ranges

**Fixed integers.** The types `i8`, `i16`, `i32` and `i64` are signed. Their unsigned counterparts use `u`, including the octet `u8`. `word` remains distinct. `range<low,high>` selects the narrowest containing integer, signed when low is negative. `range<low,high,i32>` selects a particular containing representation. Endpoints are inclusive decimal integers. Empty and unrepresentable intervals refuse admission. Type identity includes the interval and representation. A full interval denotes its fixed integer.

A [nominal integer domain](../../surface/spec/SPEC.md#fixed-integers-and-ranges)
carries its defining name through slot typing, transparent aliases and
specialization. `domain T = u8` uses an unsigned eight-bit scalar. For
`domain T = lo..hi` the last legal value is `hi - 1`. For `lo..=hi`
it is `hi`. These intervals use signed or unsigned 64-bit storage according
to the sign of `lo`. Bit operations, shifts and wrapping arithmetic need a
destination with a declared width. The native ABI uses the scalar's storage
representation and checks interval bounds.

A typed literal must fit, including under wrapping arithmetic. In Surface, `-word(1)` subtracts 1 from zero under the procedure’s policy, while `word(-1)` fails admission. Checked arithmetic, shifts and casts preserve the destination on refusal. A zero divisor, unrepresentable result or invalid shift count refuses. The count of `int.shift_left`, `int.shift_right`, `int.shl` or `int.shr` can have any integer type. A count literal must fit `word` or, if negative, `i64`. A checked shift requires 0 ≤ count < data width. A masked shift uses the count modulo that width. Signed quotient truncates toward zero. Right shift of a signed value extends its sign. Comparisons and ordering respect signedness. Wrapping arithmetic, masked shifts and bitwise operations require a full integer domain. A native scalar export uses the declared width and signedness and checks restricted arguments. [Integer operations and examples](../tests/integration/integers/README.md)

A signed decimal operand consists of an optional minus sign followed by one or more decimal digits. A bare `-` is invalid as a range endpoint, signed immediate, framed numeric annotation or signed run argument. Spell zero as `0` or `-0`. [Reader](../Vive/Core/Decimal.lean) · [Exact signed grammar](../../proofs/lean/ViveProofs/Text/Signed.lean)

Use `int.set` for assignments, `int.cast` for checked conversion and `int.bits` for conversion modulo the destination width.
`int.cast dst x ?` also accepts a floating slot. It truncates a finite
value toward zero, checks the resulting integer against the destination
interval, and refuses NaNs and infinities. It uses the IEEE encoding
without consulting the host rounding mode or changing exception flags.
For `I:integer` and `x:F` with `F:float`, Surface uses this instruction
for `I(x)` or, where the destination supplies `I`, `.(x)`. [Examples](../tests/integration/ieee_bits/float_int_issuer.vive)

A generic procedure can use the same operations on a type parameter.
The checked declaration reports an integer requirement on that parameter.
In `int.set result T.min` and `int.set result T.max`, `result` has type
`T`. A slot with the operand's name takes precedence. Otherwise the
operand becomes the selected domain's lower or upper bound.
An `int.set` literal must belong to the selected domain. An arithmetic
operand need only fit the representation. For example, `int.add next x 2 ?`
at `range<20,40,u8>` produces 22 when `x` is 20 and refuses at 39.
The compiler substitutes the actual slot types and rechecks the operation
before Reference or native execution. To inspect both endpoints in the
[signed example](../tests/integration/integers/generic.vive), run
`./vive coverage core/tests/integration/integers/generic.vive signed_edge`
from the repository root. The `sourceProgram` reader resolves each
endpoint in the selected instance.

[Scalar bit selectors](../../surface/spec/SPEC.md#select-bits-of-a-scalar)
use a word directly or obtain one with `int.bits` or `fp.bits`.
A nonzero or computed start keeps its declared integer type. The shift
uses unsigned word data under the procedure's arithmetic mode. A width
below 64 masks the shifted word with `2^width - 1`. Both operands
retain their evaluation order even when the mask is zero. In a complete
frame, the resulting word supplies the input slot.

For a scalar of known width `w`, Surface lowers `.msb` to bit `w - 1`,
`.high` to the upper `w / 2` bits and `.low` to the lower `w / 2`
bits. For a numeric parameter `T`, `type.bit_width` supplies `w`.
The shift and mask use that width even on sign-extended inputs.
A window ending at bit 64 has no higher bits to mask.

Procedure-local static arithmetic and set members use the procedure’s
integer policy. Under `[wrapping ambient]`, `static step := u8.max + 2`
yields 1, and `x in [-u8(1)]` tests for 255. The floating-point grant
leaves integer widths and modular arithmetic unchanged.

In a logical procedure, `~x` uses Core `xor` for a word or `int.xor`
for a fixed-width integer. The second operand has all bits set in
the first operand's type. For literal data, Surface determines the
type from the enclosing operation or destination before choosing
that mask. In a generic integer frame, `int.wrap_sub mask 0 1` forms
the all-ones value at the selected width. Any widening follows the XOR.
An `int.bits` source of parameter type requires a width. Its result
requires an unrestricted representation. Surface also requires a width
for concrete numeric operands of `.bits` and `T.from_bits`. The result
of `.bits` has type `word`, even when its receiver is a literal.

Integer extrema and conditional expressions preserve the selected
operand type. Surface compares fixed-width extrema with `int.lt`
and copies the selected value before any widening. A static choice
uses both arms to infer the type. It checks literal bounds only in
the selected arm, whose value must fit the domain of the selected
place, including any interval restriction.
A Boolean paired with a structural integer that admits 0 and 1
enters the operation at that integer width. Surface reads a shared
Boolean before conversion. The unrestricted case uses `bool-word`
and, for smaller or signed widths, `int.bits`.
An interval with a Boolean subject and a signed integer bound
compares the subject's 0 or 1 at the signed width. If the receiving
range excludes either value, even a Boolean literal needs an explicit
conversion. In `word((-1 + 2) + on)` both sums select signed operands
before conversion of the result.

Membership yields a Boolean. For `word(x in 0..9).bits[0]`,
Surface converts that result to a word before selecting the bit.
Byte membership uses the subject’s canonical word encoding.
Sign extension keeps every negative subject distinct from every byte.
The [encoding proof](../../proofs/lean/ViveProofs/Arithmetic/Widening.lean)
relates `int.bits` to equality in the source representation.

Surface evaluates static row expressions before Core admission. An
integer conversion fixes the type for later uses of the binding. In a
procedure, this includes visible aliases and nominal domains. Each
selected operation is checked at its resolved width. A static loop
bound must be nonnegative, even when the binding has a signed type.

An implicit Surface widening preserves signedness and storage width
or increases the width. A conversion to a containing interval
[preserves every legal input](../../proofs/lean/ViveProofs/Arithmetic/Widening.lean).
This permits `int.bits` for an unrestricted destination even when
changing signedness requires an explicit Surface conversion.
Explicit Core operands still match the checked instruction’s types.
For a call inside an integer conversion, Surface stages the fresh
result. If the call refuses, its failure output cannot complete the
enclosing assignment. Edits to the call’s inputs remain visible.

#### Packed fields

`lane.OP dst a [b] k` supplies the static field width `k` last. Each unsigned field occupies 8, 16 or 32 bits, from the low end upward. Arithmetic wraps per field unless the operation saturates. Means use exact addition and round down for `avg` and up for `avg_up`. Logical shifts reduce a scalar count modulo the field width. Widening and packing name the narrower width. Reductions include all product bits and wrap at 64 bits. These total word operations have no memory effects. [Operation table](../std/packed-words.md)

#### Floating point and BF16 conversion

A parameter `F:float` ranges over `f32` and `f64`. A procedure can
declare more than one precision and can combine floating parameters
with other type parameters. `pub` exposes the generic procedure to
importers. Core checks its body with the declared bounds and records
any additional requirements on callers. A call supplies or infers a
type for each parameter. Core specializes formals, locals and calls,
including nested storage types, and checks the concrete body before
execution. Native exports include the workers reachable from the
concrete entry. [Example with two callers](../bench/declarations/finite-float.vive)

Import [std.bfloat16](../std/bfloat16.vive) as `bf` to convert word encodings.
`bf.widen_bits` places the low 16 bits in the high half of a binary32
encoding and clears the low half, preserving NaN payloads.
`bf.widen_canonical` maps every NaN to `0x7fc00000`.
`bf.widen_flush` also maps each subnormal to zero with the input sign.
`bf.narrow` rounds the low 32 bits to nearest, ties to even,
and maps every NaN to `0x7fc0`. `bf.narrow_flush` first maps
subnormal inputs to zero with the input sign. The row functions require
complete little-endian elements and equal element counts. A length mismatch
refuses before writing. The [paired and padded layouts](../std/primitives.md#convert-numeric-encodings)
use the flush conversions and check the whole layout before the first write.

The [binary16 module](../std/binary16.vive) converts IEEE half-precision encodings carried in words. Widening reads the low 16 bits and represents finite values and infinities exactly. `f16_bits_to_quiet_f32_bits` keeps a NaN’s sign and payload and sets the quiet bit. `f16_bits_to_canonical_f32_bits` maps every NaN to `0x7fc00000`. Narrowing with `f32_bits_to_f16_bits` reads the low 32 bits, rounds to nearest with ties to even and preserves subnormals. Overflow yields signed infinity and a NaN yields `0x7e00`. Each conversion preserves signed zero. [Native cases](../tests/integration/ieee_bits/check.py)

The raw narrowings `f32_bits_to_raw_f16_bits` and `f64_bits_to_raw_f16_bits` keep a NaN’s sign and its ten high fraction bits. If these bits are all zero, the result has fraction 1. Finite inputs round once to nearest with ties to even. [Binary16 conversions](../std/primitives.md#convert-numeric-encodings)

[Ordinary floating comparisons](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision)
use `fp.bits` and unsigned word comparisons. The two zeros have equal
keys. A NaN on the left of `eq`, `lt` or `le` ranks above all numbers,
and one on the right below all numbers. This makes all three tests false
for any unordered pair. Ordinary `min` and `max` keep the first operand's
bits on ties and unordered pairs. In the [ambient binary32](../std/ambient_f32.vive)
and [binary64](../std/ambient_f64.vive) modules, `min_first` and `max_first`
use the same selection rule under the host’s floating-point environment.

On little-endian views, `f32_to_f16_words_inplace` narrows each binary32 word, placing the supplied halfword in its upper 16 bits. It checks the destination length and upper halfword before the first write. `f16_pairs_to_canonical_f32_rows` reads pairs of halfwords into two consecutive binary32 rows. The low halves fill the first row and the high halves the second. For n pairs the views have lengths 4n and 8n bytes. [Conversion contracts](../std/primitives.md#convert-numeric-encodings)

`f16_to_signed_nan_bf16_row` converts disjoint little-endian binary16 cells to BF16, rounding to nearest with ties to even. Signed zeros and infinities keep their sign. NaNs keep their sign and receive the canonical quiet payload. `f16_to_finite_bf16_row` writes the same complete row and then refuses if any input was infinite or NaN. Both require equal even byte lengths before writing. Empty rows succeed.

## Procedures, contexts and control

<a id="vc-002"></a>
### VC-002 - Evaluation and control

A program is a finite procedure table. Each procedure declares an entry context, success context and failure context. Its instructions form a finite graph with labeled successors. Calls and loops may recurse without a static language depth limit; actual execution is subject to storage and tool limits.

A Surface function with [one expression](../../surface/spec/SPEC.md#vc-002)
lowers to an ordinary return with the same Core exit obligations.
If a [private expression](../../surface/spec/SPEC.md#s-infer-004)
determines its own result type, Surface fills the anonymous slot before
lowering calls. Core checks the resulting typed frame.
For a returned conditional, each branch returns directly. Core checks
both exits. Only the selected branch runs.

#### Reading an entry and its exits

A physical procedure is private to its defining file. Use `pub proc` to
export it. `pub policy proc` also permits an implementation selected by
the receiver type.

Slots appear in the physical order of the `in` list. A typed input such as `n:word` is live at entry. `answer?:word` declares a vacant destination with a known type. A bare slot name starts vacant, with its type determined by its exits and checked uses. An exit lists the formal slots that must be live at that return. Omitted formals must be vacant. `-` denotes an empty list. `=` inherits the live slots and grants from entry, and can be followed by additional results. A result position belongs to the declared frame. The checker expands frame and capability declarations before inferring the contexts within the body.

For example, the [staged results fixture](examples/staged-scalar-results.vive) begins with this helper.

```vive
proc score in n:word answer?:word ok = answer err =
  lt n 9 ?
  set answer n
  return ok
end
```

At `n = 8` the comparison succeeds, `set` writes `8` to `answer`, and both slots are live on return. At `n = 9` the comparison refuses. The standalone `?` returns `err` immediately, with only `n` live. The `?` inside `answer?:word` describes occupancy at entry. The `?` after `lt n 9` selects a continuation.

In procedure and method headers and in `locals`, write `&T` for a shared
reference, `T[]` for a slice and `T[n]` for an inline array. These spellings
expand to the storage types `ref<T>`, `slice<T>` and `array<T,n>` before
checking the frame. The same count expressions work in `array<T,n>`.
For example, `array<u8,1 + 1>`, `array<u8,u8(2)>` and `u8[0x2]` each
hold two octets. In `&T[n]` the reference borrows the entire array.
Pass a slice as `T[]`. The checker rejects `&T[]` because a borrowed
slice cannot itself be a reference target. A lender suffix applies to
the outer type. The first colon separates the slot name and type. In
`order:&word[Axis::Last + 1]`, `::` selects a code member and the
brackets keep the width expression together.

The [selection method](../bench/static-methods/picker.vive) takes an order and
a slice. Its result `item?:&T@rows` must borrow from the slice. The
[caller](../bench/static-methods/pick.vive) reads 42 at index 0 and 7 at
index 1. Index 2 refuses with all inputs preserved and the result vacant.

#### Branches and calls

Direct `branch`, `jump`, `return` and `fault` instructions carry their complete operands. The final `?` on an operation with continuations propagates refusal. A direct control transfer is parsed with its ordinary syntax, including when a label is named `else`. [Expansion and resolution](../../proofs/lean/ViveProofs/CoreSyntax/Refusal/Resolve.lean)

`jump` transfers to a label. `branch yes no` represents an external choice. A comparison selects an edge from its operands. `else no` falls through on success and jumps to `no` on refusal. `-> yes no` names both successors. A single `-> target` names a common successor where the operation permits it. An instruction without a suffix ordinarily continues to the next instruction. The final instruction needs a successor or a return.

A [literal Boolean test](../../surface/spec/SPEC.md#control-transfers-and-live-values)
in a Surface control statement needs no comparison. Its true arm follows the
test, so `true` falls through and `false` jumps to the other arm.

The checker permits fallthrough when the operands rule out refusal. For
example, `value.eq k k` compares a live key with itself, and `divmod q r n 5`
uses a nonzero literal divisor. Each proceeds to the next instruction.
`value.eq k j` with distinct slots and `divmod q r n d` with a register
divisor need a refusal successor even if the preceding instruction assigned
a suitable value. The same distinction applies to [word literals imported
as octets or binary32 encodings](#floating-point-in-typed-storage).
[Feasible edges](../Vive/Core/IR/Operation.lean) · [Reference outcome proof](../Vive/Core/Reference/Refusal.lean)

When a conditional expression assigns literals to a fixed-width integer,
each branch uses an assignment in the destination's domain. A word
destination can use a selection such as `select.eq` when each arm
is a named word slot, a literal or a word constant such as `word.max`.
When initializing a fresh word, either arm can also name a word field of
an owned record opened with `edit p(..)`.
The selection reads the chosen word after the test.

In an indented logical procedure, `if test then rows[i] = value` lowers
to an ordinary conditional block. The test runs once. Only the selected
block computes the index and value and attempts the store. A following
`else` line and all refusal edges use the ordinary branch and slot rules.
[Logical statements](../../surface/spec/SPEC.md#s-frame-003)

The typed Core checker resolves every instruction, including its operand names and labels. It then propagates slot states from the declared entry along reachable edges. Each possible ordinary outcome needs a continuation. Each reachable return must satisfy its declared exit, including the live formals, result origins and grants. An instruction that the flow analysis never visits has an empty occupancy mask. [Instruction resolution](../Vive/Core/Check.lean) · [Slot analysis](../Vive/Core/Check/Flow.lean) · [Outcome edges](#vc-003)

At a join, the incoming paths must agree on the occupancy of slots with ownership duties and on the exact backing of scoped positions. A shared reference or slice can arrive from different parents. The joined loan protects every possible parent. A local that can be discarded may be live on one path and vacant on another. The checker treats it as possibly occupied (`maybeScalar`), so a read requires definite initialization. [Loan joins](../Vive/Core/Loans/Parents.lean)

For example, the [loop regression](../tests/unit/CoreTyping.lean) initializes `scratch` before the loop and clears it on the back edge. The loop may return after either path because it can discard `scratch`. Reading `scratch` at that return fails admission because the back edge leaves it vacant. [Step through the two paths](../design/explicit-typing.md#what-the-checker-decides)

An ordinary call binds its operands to the callee’s named formals in declaration order. The caller can supply explicit operands, including reordered locations or projected byte windows. In handwritten Core, omitting the operand list selects the first caller formals. A `val` word initializes a private binding, so mutations are local and the caller retains its original word on both exits. A call also passes the declared grants and returns their resulting states. Nested calls and joined workers follow the same rules. [Linked calls and FIFO service](../../core/tests/integration/linked_calls/)

In a Surface procedure, `invoke f(...)` supplies the physical frame.
`invoke f()` supplies no places. `invoke f(..)` forwards same-named places
and storage groups in the declared order. A Surface `%G` operand
requires a frame bound to that declaration. Import aliases and
reexports keep its identity. Two layouts with identical members
are different declarations. Each member occupies one argument position
when the worker takes individual arguments. A group in the
worker’s signature can also receive individual places in order
where its defining declaration permits this. A worker requiring
an imported frame retains the supplier’s storage identity.
A range `..` covering a whole group MUST forward a frame of that
same declaration. If explicit operands cover part of a group,
the range uses the remaining slots’ lexical names. Each field counts
as one place when locating the ends of the range. The selected
element occupies the first place in `edit.call`. Two child views
occupy the first two places in `split.call` and `ranges.call`.
Where compatible, pass a different bound group by writing its marker.
A range supplying an individual place follows the ordinary argument
rules. Write `&place` explicitly if a shared loan requires it.

When a frame supplies individual parameters, each parameter
determines how to use its place. A scalar value input MUST be
read at its argument position. Prepare the arms of `invoke parallel`
in source order before launch. If preparing an argument fails,
neither worker starts and earlier edits remain visible. After
launch, a worker can refuse while its sibling still writes.
See [preparation and worker exits](../../surface/spec/SPEC.md#join-two-procedures).
If a later argument edits the place,
the worker still receives the earlier value. The caller MUST have
permission to supply the original place before a value can be copied.
Edits and loans use the same place or snapshot as an explicit
operand. A loan on a temporary cannot escape its lifetime.
Passing a whole group to a grouped parameter preserves its slot
identities and permissions.
A member copied into a stored method resides in the receiver.
When passing the captured frame, each nested method keeps the
member’s identity and uses the corresponding stored place. See the [Surface call rules](../../surface/spec/SPEC.md#pass-arguments-and-receive-results).
A logical call `f(...)` supplies live inputs. In `if try f(...)`,
fresh results occupy temporary slots. Core checks retained inputs,
returned owners and temporary slots on both exits. To name the slots
directly, use `if try invoke f(...)`. Handwritten Core uses `call`.
In a Surface result call to a physical procedure, a scalar value
can initialize a private slot even when the callee edits that slot.
To lend the original place, pass `edit x` in the result call or `x`
in the complete frame of an `invoke`. Given a writable physical
parameter `rate:word`, passing `rows[i]` in the complete frame
selects that cell for editing. Each ordinary exit MUST retain the
cell. The [indexed editor](#editing-and-forwarding-a-mutable-child)
keeps completed writes even on refusal. A place alias or range
that supplies the cell follows the same rule. For a cut,
use the original storage type to resolve the field. Keep each
cut and its bounds when selecting the cell. When the worker
needs a separate word, the caller can bind `prior := rows[i]`
first and pass `prior`.
When a shared input borrows a fresh owner, the caller retains that owner.
Core checks its disposal on both exits. A loan still backed by that owner
prevents disposal. If a result can borrow the owner, a Surface result
call keeps its slot live until the enclosing scope exits.
For a scoped result, Surface materializes a shared reference, slice
or byte descriptor if the input supplied the backing place itself.
[Surface call selection](../../surface/spec/SPEC.md#physical-frame-procedures)

A direct whole-frame call may propagate refusal with `?` even when
the callee always succeeds on ordinary return. Admission follows chains
of such calls through fixed local implementations. A chain may end
at an imported procedure whose checked interface excludes refusal. The
[checker](../Vive/Core/Check/Bodies.lean) validates every inferred edge
against the resolved callees before using it. Window checks, replaceable
providers and recursive calls cannot establish this property. Faults
still unwind the frame.

A live input of type `ref<T>` can receive a place holding `T`. Elaboration
creates a shared reference for the call. Passing an existing reference reuses
that reference. The checker tracks the resulting loan and its lifetime on
both exits. This lets a collection and an existing read borrow both use the
same length procedure.

Recursive components undergo ordinary admission after linking. An inference hole needs consistent ground constraints. In a private positional component a cycle propagates equalities without choosing a default type. A recursive call preserves the same obligations as any other call, including both exit masks, required read-only access, loans and inherited effects. A successful check does not imply termination.

#### File-authored procedures

The `pub` marker on a declaration family or fragment applies to its
source name. A dotted invocation selects the full name from that
scope. For example, when `q.Read` supplies `data:bytes`, `..q.Read`
introduces `data` and `..src:q.Read` introduces `src.data`. Each generated procedure retains its own visibility.
The Surface reader substitutes a declaration family's trailing defaults
when the caller omits them. The resulting operands undergo the same name,
type and ownership checks as explicitly supplied text. A statement fragment
requires `expand`. A parameter in that position supplies one complete
fragment declaration. Explicit inputs resolve in the caller’s scope and
defaults in the defining scope. Ordinary calls never select fragments.
For a jump or branch to a caller label, the caller MUST supply the
complete name. For example, a fragment can write `jump target`
and receive `ready_next` as `syntax target`. Supplying `ready` alone
does not give it access to `ready_next`. Only the expanded procedures
enter Core.

The shared reader can substitute a comma-separated input list such as
`(base:word, delta:u8)` for one parenthesized text argument of a family
or fragment. An indexed path with a compound subscript, such as
`rows[i +% 1]`, occupies one operand. The receiving declaration or call checks each input at its
declared type. [Template rules](../../surface/spec/SPEC.md#expand-declarations-at-compile-time)

An imported [declaration family](../../surface/spec/SPEC.md#expand-declarations-at-compile-time) carries the logical word arithmetic mode at its definition. A declaration loop records each generated member at its defining location. The caller can supply local names through an inline list, a locally authored collection or a record opening. Record fields have the scope of the `(..)` that opens them. Labels from a table, code family or variant authored in another file do not grant access to caller names. This rule also applies to protected names and re-exports. A directive within the family changes the mode for subsequent declarations in that instance. The importing module then resumes its own mode. A statement fragment inherits the mode of its expanding procedure. These choices determine the checked or wrapping operations in the generated Core body. In a generated catalog, the enclosing selector binds names in a fragment’s supplied rows before they enter its `..body` splice. Core receives the resulting ordinary members and cells.

A [package template](../design/packages.md#publish-source-templates)
can accept a literal list of rows. In a logical procedure,
`static for field in Row(..)` visits a visible product's fields.
`(field, index)` adds a zero-based index. Expansion produces ordinary
operations in field order and keeps the procedure’s refusal edges.
A declaration-level selector on an alias such as
`type Message = Box<bytes<Packet>>` uses the visible fields of `Box`.
The named wire type `Packet` keeps its defining identity and can
remain private to the supplier. Opaque product fields stay hidden.
`Box` still cannot store a borrowed byte view.
No runtime type description or dispatch table is required. [Field operations](../../surface/SYNTAX.md#visit-and-copy-record-fields)

A file can declare Core procedures and indented Surface functions. Each function lowers to a Core procedure with an entry frame and two exits. File imports resolve relative to the declaring file. A module import such as `import std.search as s` selects the [installed library](../../surface/spec/SPEC.md#s-module-001) when the package provides no replacement. An optimizer snapshot retains the selected source files and import edges. Importing a module grants no native capability. [Entry points](../../surface/CORE_INTERFACE.md#boundary-and-entry-paths)

<!-- vive:check -->
```vive
pub fn packet_word(src:bytes, pos:word):word
  return src.u32be[@pos]
```

Here `@pos` counts bytes. If four bytes fit starting at that offset, the function returns their big-endian value in a fresh word slot. Otherwise it refuses with the result slot vacant. The input view stays live on both exits. [Byte indexing](../../core/tests/integration/compatibility/1.0/packet.vive)

With an indented Surface body, `proc` can list each slot and both exit masks explicitly. A shared `signature` can supply the layout. When it declares just the entry slots, the `proc` can supply the exit masks. The frame can declare type parameters, ownership transfers, borrows and several outputs on either exit. Its lowered slots and operations undergo the same specialization, control-flow checking and loan checks as handwritten Core. See [physical frame procedures](../../surface/spec/SPEC.md#physical-frame-procedures) for a success/failure example.

The [logical call](../../surface/SYNTAX.md#read-both-exits-of-a-procedure)
can use sibling and result types to infer a nested argument's storage.
Each consuming input still receives a place. A computed input supplies
a fresh place, and the checked frame governs its state on either exit.

In a Surface statement match, the selected arm continues at the join unless
it transfers control. Moving a call from beside the arrow to an indented
line preserves both continuations. An explicit `return` publishes the
success results and closes the enclosing scopes. [Match calls](../tests/integration/source_forms/match_calls.vive)

A multiline comment can contain text at the left margin. The file loader skips the hidden rows when discovering imports, signatures, declarations and templates. It retains any live tokens following a closing comment marker and their physical positions for body checking. An active fragment expands in its original scope. An indented namespace inherits the enclosing place types and arithmetic. Each scope may declare a broad place type and an arithmetic policy once. A child may shadow inherited place names. Named signatures keep their declared types and input permissions across groups. Dedenting restores the parent prefix and defaults. A lowered frame can publish a group of private helpers together with its procedure. [Source prepasses](../Vive/Source/Comments.lean) · [Imported calls](../tests/integration/packages/framed_files.py)

A value expression can call a procedure in the same file, including a later or private declaration. It evaluates word arguments into temporaries and preserves the extent of borrowed views. A refused call follows the caller's failure exit. The checker resolves the signatures used by the body. For multiple incoming views and other result layouts, consult the corresponding [Surface call form](../../surface/spec/SPEC.md#resolved-frame-calls).

Each `fn` is local to its defining file. Use `pub fn` for a function that an
importer can call. Logical signatures retain the input modes and ordered results for both
exits alongside the physical frame. `fn f(x:T):U` allocates one
anonymous slot of type `U`, vacant on entry and live only on success.
`fn f(x:T) -> U` names a place `U` whose type comes from the
enclosing defaults. An inline expression follows `=>` on the same line.
An indented body starts on the next line without a marker. Use `proc`
to place a vacant output among the inputs or select a named frame state. An imported call uses the declaring
module's signature, including the order of a returned taken input among
the results. A wildcard in a Surface input opens direct field paths after
reserving the explicit parameter, result and field names of the header.
Specialization substitutes the concrete types and the
caller's places for formal loan origins. The lowered call passes all
physical places in frame order. Core checks each actual's type and
authority, the two exit contexts and any live loans at the call.
[Surface call form](../../surface/spec/SPEC.md#resolved-frame-calls)

To implement the declared roles with Core instructions, append `= core`
and end the instructions with `end`. A qualified input keeps its full
path. For example, `set out price.base` reads the member `base` of
the input group `price` as one slot. When exporting a framed body, Vive
reserves group roots such as `price` when naming temporary slots and the
anonymous result. Keep backticks on a role or local slot
named `` `true` ``, `` `false` `` or `` `else` ``. Use them on the root
of a group or record path too, as in `` `else`.cost ``. Use the plain field
label after each dot. For example, `borrow.place x src.value.else` lends
the field named `else` from the input `src.value`.
In ``call next `else` out else refused``,
the call reads the slot and branches to `refused` on failure.
The [paired grammar reader](../../proofs/lean/ViveProofs/CoreSyntax/Composition/Forms.lean)
checks the role header against Surface and the instruction block against Core.
When a declaration family ends in an `= core` header, place the instructions
and `end` after `instantiate`. The generated scope encloses the entire body.
For an anonymous success result,
use `= core(name)` to name its slot inside the body. Quote a Boolean
name here too, as in `` = core(`false`) ``. In the following example,
callers can pass the input by its label `result`. The success result
has no label and occupies the second slot.

```vive
pub fn next(result:word):word = core(out)
  add out result 1
  return ok
end
```

Surface lowers scoped disposal to ordinary `drop` instructions. Before
entering a refusal handler it closes the scopes opened since registration
in reverse order, interleaving disposal with record reassembly. The
handler's fallthrough and its propagated refusals target
the enclosing continuation. Core checks ownership and loans at these
joins, including the state of outputs written before refusal.
For a [fresh owner passed to a taking parameter](../../surface/spec/SPEC.md#transfer-a-fresh-owner),
operand evaluation and the call can have different refusal edges. Each
edge drops only the anonymous owners that are still live there.
[Scoped handler](../../surface/spec/SPEC.md#framed-refusal-cleanup)

Surface storage-property reads resolve after Core type admission. The receiver selects the existing length or capacity operation, including the sparse store's live count and the extent of an exclusive child. A nominal record reads its declared field with the ordinary visibility and copy requirements.

A [record or variant](../../surface/spec/SPEC.md#s-record-001) occupies a nominal Core place. A record contains all its fields. A variant has a tag and one active payload. Copying the aggregate requires its copy capability. Moving transfers its fields and their duties. The selected host interface determines how the value crosses the call boundary.

A [Surface input](../../surface/spec/SPEC.md#s-infer-001) gets its type and access mode from the header and declarations in scope. A caller cannot change that contract. Core receives concrete slot types, modes and exit masks after specialization. It checks every write through a read-only input, even a write that restores the original value.

#### Calls across package boundaries

The Core package build profile admits a client against checked provider declarations. Entry and exit occupancy, returned-loan origins, required grants, method obligations and any callee facts used to admit a call are mandatory. A stored owner’s inferred read permission survives an object-only import. A pinned permission must cover every type substitution it previously allowed. A driver inherits its declared callback’s mandatory read conditions under the bound type arguments. Release and file API reports distinguish a body’s own read conditions from those passed to a selected method. An application found only while checking unreachable instructions carries `"reachable":false`. The same marker on an `ownerRead` duty means only such checks request preservation of that input. On either entry, `checkedBy` lists alternative paths through input checks. A mandatory loan reached by a positional input check can carry `ifChecked` conditions on inputs and type arguments. A replacement can restrict when such an obligation applies. Issued call summaries and concrete body imports can improve generated code. An opaque compiled worker carries the same partial writes, refusal and fault behavior. New generic instances require a checked definition. [Package format and build profile](../design/packages.md)

A package module lists its files under `sources`. An optional `interface` declares ordinary function headers without bodies. `implements NAME in FORMALS` names all frame positions, marking each vacant place with `?`. It inherits the declaration’s types, input permissions and exits. The published header uses the declared role names for arguments and loan roots. Core admits the instructions, checks promised word ranges and preserves checked loan origins and provider grants. Each caller uses the same logical procedure and stable worker symbol for either implementation language. A Surface body resolves local types, signatures and short calls in its own scope. A labelled call names its worker explicitly. An instruction label such as `places:` or `signature:` belongs to the body through its closing `end`. A source or compiled import must supply the mandatory call contract. Call summaries grant no type, effect or worker authority. [Mixed package guide](../design/packages.md#mix-surface-and-core-procedures)

Package native placement can group a private worker with its callers
when they belong to one planned object. Public/exported workers and workers
required by other units or native objects retain linkable definitions.
Archive placement uses producer-wide caller information, including generic,
method and resident references.
`objectCalls` lists native imports. `workerEntries` identifies available
replacements and local or separate worker requests. Only workers reached by
selected calls or prebuilt imports become implicit roots for grant checking.
`archiveWorkers` carries producer ownership. These inputs are independent of
the issued call summaries. Keep the package driver and compiler protocol paired.
Placement preserves declared exits, writebacks, faults and grants. Native
rendering and linking remain trusted.

## Operations and outcome edges

<a id="vc-003"></a>
### VC-003 - Every outcome has a contract

#### Returning an error, refusing a call or faulting

A value Result's returned `Ok` and `Err` both use Core's ordinary success exit with a discriminant. A modeled trap takes the failure path without publishing the fresh result. A provider can instead map its two physical exits onto the declared constructors. For a stored owning alternative, the selected branch takes custody of its exact payload. [Results](../../surface/spec/SPEC.md#s-result-001) · [Provider transitions](../../surface/spec/SPEC.md#s-owner-002)

A standalone `?` at the end of a fallible instruction continues on success and returns the enclosing `err` context on refusal. Before using it, settle or transfer every local owner and keep each promised `err` argument live. The return uses the current state directly. A fault follows the fault path. On success the instruction needs a successor. See the [`score` example](#reading-an-entry-and-its-exits).

A direct call to a fixed local implementation with a nonempty body and no `return err` has only a success continuation for ordinary custody checking. An explicit fault still unwinds the caller, and a nonreturning callee need not reach either continuation. A call with view windows must also check the state before entry because validating the windows can refuse. Foreign declarations, bodyless methods and bodies containing an ordinary refusal keep their declared refusal edges.

#### Preparing and transferring arguments

For a bare generic integer input, Surface can widen a read or value
argument to the common type selected by the typed operands. It evaluates
a fixed-width expression at its own width before promotion. If no typed
input constrains a generic integer result, the other operand can supply
the type of the call. The rule also covers a transparent alias of the parameter
in a producer’s signature. The Core call binds each occurrence of a
parameter to the same actual type.
An edit, transfer, loan or interface receiver retains its declared type.
Inferred integer arrays and bare generic fields select a common supplied
type the same way. A Boolean can join these inputs at a supplied
structural integer type that admits 0 and 1. Surface converts the
Boolean at its operand position. The integer supplies the width.
Core `pack` or `inject` receives each field at its final type.

Match parameterized inputs after expanding transparent aliases in
the declaring scope. An implicit borrow supplies the same referent
type as an explicit borrow. A narrower integer value can widen to
a type determined by a field, element or loan of another input.
When Surface lends a computed scalar, its type specializes the
call before the receiver widens the result. A shift uses its data
operand alone. Predicates produce `bool`.

A fresh copy, element, edit input or loan preserves the corresponding
resolved type. A change of container preserves the element type.
Core checks the storage and permissions.

A single aggregate can supply several independent type arguments.
Match computed aggregates and named inputs in declaration order.
A typed slot still fixes the parameter’s storage.
When a parameter repeats within or across fresh aggregate arguments,
Surface can widen their integer fields before storing them. A scalar
input sharing that parameter also contributes its type.
A stored aggregate keeps its declared field types.
A nested call matches its own inputs first. The receiving type can
fill missing arguments before specialization. A wider outer peer
cannot change the selected worker or its aggregate result type.
A receiving aggregate identifies contextual constructors through a
generic result. The typed fields supply their arguments before
literal defaults in calls, array elements and choices. Each arm of a
choice can supply different arguments. Only the selected arm runs.
Checked slots must agree after alias expansion. When a choice retains
a scalar loan, a value input reads the selected referent at its own type.

For a tuple match, collect the types supplied at each position and
preserve the links between positions that use the same open worker
parameter. Reordering disjoint arms MUST keep the specialization.
In the [linked result example](../tests/integration/source_forms/logical_calls/results.py),
a worker returns `T, T, Cell<U>` and another returns `T, U, Cell<U>`.
An arm yielding `u8(1), true, Cell(4)` fixes the linked integer
parameters to `u8` for both workers. The second worker writes 808
to the bill before converting its input to `u8`. If the input is
256, the conversion refuses, the bill stays 808 and the output
destination stays untouched.

After a peer fixes an open parameter, a computed numeric
argument can initialize storage of the formal's referent type.
When a choice retains a reference to that argument, the shared
slot for its lender uses the same referent. A Boolean choice can
supply a word value or initialize fresh borrowed word storage.

A Surface call evaluates arguments in source order. Taking arguments must identify distinct live duties by lexical binding and still be available when every actual is ready. A nested call that produces an owning argument gives the caller temporary custody until transfer. A failing argument or window check before transfer leaves cleanup with the caller. After entry the callee owns the transferred duties, including during input range checks. A retained loan never becomes an implicit cleanup target.

An owning value, including a nested call result or constructed alternative, moves as its checked nominal place. The caller retains temporary custody until all arguments are ready. Public visibility leaves provider and finalizer authority with the defining module. [Owning result rules](../../surface/spec/SPEC.md#s-module-012)

An owning result can carry an opaque resource or a named alternative. A stored provider result must be vacant on entry and live only on success. Every tag and substituted payload must match. Providers for the same linear source type must agree on its stored Core nominal. Taking an input into a stored variant consumes it on both exits. Retained views and immutable resource references survive. A source constructor cannot mint a provider-defined opaque variant.

#### Constructing and matching variants

A nominal variant declares named alternatives with zero or more typed fields. Before checking a body, the reader binds every nominal declaration in its file, including later declarations and the targets of transparent aliases. A source header records whether `pub` exports the type name. Core separately checks access to fields and constructors at the module boundary. The physical header uses `private` for an opaque representation. For example, `pub sealed variant Replacement<K> = Inserted | Displaced key:K | Refused key:K` lets the declaring module introduce cases and lets client modules match them. A `pub variant` exposes its constructors. A `pub opaque variant` restricts introduction and matching to its defining module.

Write inline cases after `=`, separated by `|`, or indent one case per line. Quote a case name that would start a clause, as in ``variant Phase = `derive` value:word | Done derive forget``. The case is named `derive`. Case ordinals start at zero in declaration order. Static iteration, array lengths and run-time tags use these same ordinals. Put any permissions on the final line of an indented declaration.

Within one case, a type applies to the preceding untyped payload names. In `opaque variant Node = Leaf | Branch left right:Box<Node>`, a `Branch` holds two boxes in the order written. Each group must end in a type before the next `|` or the end of the declaration. Every field must be live and names must be unique within the case. The source reader expands `..Fields:T` and the trailing type from `places:` within each case. A field group such as `first last:u16=9` gives both fields the same integer default. Defaults are checked against the resolved field types and belong to their own case. A constructor supplies each omitted value before emitting `inject`. Physical injection always lists the complete payload.

`inject result Displaced old` moves the payload into the result. `return result Displaced old` also takes the procedure's ordinary success exit. In either form, a statement fragment must receive the caller's result and payload places. `Displaced` selects the variant arm. `case result Displaced old -> hit other` consumes the result and initializes the selected fields on a hit. A miss retains the result. `match result Inserted -> fresh | Displaced old -> replaced | Refused key -> declined` must name every alternative exactly once. `match call replace set key with …` supplies the fresh variant result and dispatches its cases directly. An optional `else label` before `with` handles ordinary call refusal. Without it, ordinary refusal propagates through `?`. Both spellings use the same checked type and payload duties.

To match a slot named `call`, start the instruction with `` match `call` ``. Bare `match call` starts an invocation. In `match call else arg with …`, `else` is the worker and `arg` is an input. A statement fragment must receive a caller operand even when it is quoted. Quote an input named `with` before the case list, as in ``match call choose `with` with One value -> hit | Empty -> miss``.

For a variant declared with a case named `else`, write ``inject result `else` old`` or ``case result `else` old -> hit other``. The backticks keep the case name separate from a refusal edge. Core's `match` patterns and `return result else old` use the declared name directly.

An inferred `match call` resolves its operands like an ordinary call.
Case payload slots can determine type parameters. A discarded scalar
result supplies no type evidence. In the [`classified` example](../tests/integration/place_values/values.vive),
`"A["[offset,1]` supplies a one-byte window. An out-of-bounds offset
refuses the call before either payload arm runs.

For a concrete signed selector, `int.bits` transports the value to a word.
Adding the same offset to both keys makes neighboring signed integers
adjacent across zero. [`integer_match`](../../proofs/lean/ViveProofs/Arithmetic/Widening.lean)
proves that the resulting comparison preserves equality for two values
within the representation's bounds. An integer type parameter uses
`int.eq` so it can also accept a named interval without a bit width.

A logical value match evaluates its selector once. Each yielding arm writes the same destination or ordered group of places and closes the scopes it leaves before jumping to the join. Tuple updates and returns use the same scalar snapshots, owner transfers and direct loan grants. An indexed assignment stages the yielded value in a temporary and writes it at the join using the coordinates captured before the selector. In `return match` and `fail match`, the arm publishes the declared exit directly. Core checks the live duties and loans on each exit and at the join. [Surface match rules](../../surface/spec/SPEC.md#match-values)

A shared `ref<Replacement<K>>` can be the subject of the same `case` or
exhaustive `match`. A hit binds a shared `ref<T>` to each active payload of
type `T`. A miss binds nothing. Both exits retain the variant. Each returned
payload reference derives from the scrutinee, and its last use releases that
loan. For example, matching `Text bytes` on a borrowed DefraDB field gives the
reader a `ref<PackedBytes>` into the original field. [Shared field readers](examples/shared-field-readers.vive)

`read.place dst value tag` reads the active variant’s zero-based ordinal into
a word slot. It accepts a live variant or shared reference wherever its
cases are visible. It leaves the payload in place, even when the native
representation uses a null pointer to distinguish cases. A product field
named `tag` keeps its ordinary type and permissions.

Surface [scoped variant edits](../../surface/spec/SPEC.md#s-frame-001)
use `case` to take the payload and `inject` to restore it. A miss needs
no injection. Enclosing records use `unpack` and `pack`. Core checks
the live payloads on every path that rebuilds an owner.

A stored value holds one discriminant and the active payload. Moving the value transfers that payload. An implicit disposal requires a disposer for every possible arm. Matching recovers each arm's own permissions, including a key or ticket that requires explicit settlement. An anchored variant can carry a shared borrow of its declared root. A stored position that uses offsets relative to a descriptor requires that exact descriptor at construction and extraction.

For a provider that consumes an opaque input on both exits and returns a stored variant on success, the input is vacant after the call. The provider settles it before refusing. On success the caller installs the returned owner's cleanup before refining the payload. See the [Surface rule](../../surface/spec/SPEC.md#vc-003), [scripted cases](../../surface/tests/resources/buffered-writer/uncertainty/README.md) and [runtime observations](../../surface/tests/resources/buffered-writer/uncertainty/QUALIFIED.json).

#### Staging and discarding results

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

In a typed-storage call, an unbound `_` supplies a vacant scalar
place. The caller ignores its value on either exit. For example,
`call take_pair i out _ -> add refused` keeps the first result.
Each `_` has a separate private slot. On each visit, these slots
start vacant. The call still checks its windows, performs any
edits and follows the selected continuation.

The substituted type must be a word, octet, Boolean, integer or
floating-point type. An unbound `_` supplies no type evidence. Name
live inputs, loans and owners. If the caller declares a slot named
`_`, it is an ordinary place throughout that procedure.
[Success result](examples/discarded-scalar-result.vive) ·
[Both exits and a retained edit](examples/discarded-on-both-exits.vive) ·
[Rejected owner](examples/discarded-owned-result.vive)

#### System instructions

| System source form | Effect and outcome |
| --- | --- |
| `set dst value` | Write a word into a non-owner slot |
| `add/sub/mul/and/or/xor/shl/shr dst a b` | Read word operands and write the corresponding wrapping/bitwise result |
| `ctz dst value` | Write the trailing-zero count, including 64 for zero |
| `eq/lt/le a b` | Select success when the comparison is true, failure otherwise |
| `owner.new dst length` | Acquire an owner. Refusal leaves the destination vacant. |
| `owner.grow owner length` | Extend the owner with zero words under the size and allocation policy. Refusal preserves the original owner. |
| `owner.load dst owner index` | Read a word. An out-of-bounds index leaves the destination unchanged. |
| `owner.store owner index value` | Write a word. An out-of-bounds index preserves the owner and its contents. |
| `copy dst d src s count` | Copy checked ranges with overlap permitted; invalid ranges take failure without changing the owners |
| `move src dst` | Transfer a nonvacant value to a vacant destination |
| `release owner` | Consume the owner and record release; duplicate release is rejected |
| `clear slot` | Make a non-owner slot vacant. Surface can clear a taken scalar after lexical cleanup to meet the exit mask. |
| `cleanup` | Vacate the body-visible word and owner slots, release those owners and forget saved words. Other typed values and protocol grants retain their declared duties. |
| `save slot value` | Append a word to that bank's auxiliary stack |
| `restore dst slot` | Pop into a writable destination; an empty stack takes failure |
| `views owner program` | Execute the admitted finite view program against the actual allocation extent |

All operand positions above have exact arity. A value operand is a word slot or an in-range literal, not an expression. A destination must exist and satisfy the rule's writable/vacant requirement. Save/restore storage belongs to its bank; the separate activation library supplies private per-call scratch when that stronger contract is required.

## Ownership and finalization

<a id="vc-004"></a>
### VC-004 - Custody survives every path

Every allocation identity in the modeled history has one live holder or a release receipt. Calls, saved caller frames, running children and returned children all participate in that accounting. A move transfers identity; copying a descriptor does not mint ownership. The System executable boundary rejects either return with a live heap owner.

`release` and `cleanup` concern the System heap model. Transactions, channels, publication and external-resource models retain their own terminal policies. A generic call cannot drop an unrelated capability merely because it does not mention it.

A consuming call transfers the declared argument group. Fresh iteration-local owners must be settled or transferred on every back edge and exit. A live borrowed view never grants the terminal operation on its owner. [Owner and loop rules](../../surface/spec/SPEC.md#s-owner-004)

A continuing path must agree with its peers about the live duties. A loop can acquire and finish fresh duties in its body. A loop back edge or expression-match join preserves the entering duties. Postfix Result propagation requires the enclosing Result's exact error type. Its error edge runs marked keep/replace cleanup from the innermost duty outward, using the state **after** the operand returns. It releases active residents before cleanup and cannot abandon an unmarked duty. A trap, including an out-of-range provider value, is distinct from a returned error. [Composition cases](../../surface/tests/modules/composition/entry.vive)

The selected finalizer for a marked duty must consume it and leave it absent on both ordinary exits. Each binding keeps or replaces the current error according to its own policy. Input, domain and payload guards remain active. [Marked failure](../../surface/spec/SPEC.md#s-owner-012)

Typed storage can declare `opaque NAME`, a concrete nominal host value with no source fields or type parameters. It may move through the separately admitted owning-host path, but source text alone grants no Rust representation or destructor. A matching host grant supplies disposal authority for that exact declaring module and type. A disposable host value is distinct from an unsettled protocol resource; successful disposal does not prove a terminal protocol action occurred.

## Calls, partitions and loans

<a id="vc-005"></a>
### VC-005 - Loans refer to actual backing

At a call, track the place that owns the data and the arguments that borrow it. For example, a buffer owns its elements. A slice can borrow a range of those elements, and a reference can borrow one element of the slice. The reference keeps the slice live, which in turn keeps the buffer live. The [octet example](examples/owned-octet-cell.vive) reads the stored value 255 through exactly this chain, then drops the reference, the slice and the buffer in that order.

| What the caller needs | Rule |
| --- | --- |
| Transfer slots or grants into a callee | [Call arguments and continuations](#call-arguments-and-continuations) |
| Borrow a field or return a reference to one of several inputs | [Field paths and returned loans](#field-paths-and-returned-loans) |
| Keep a cursor valid while lending its results | [Positions tied to one or two views](#positions-tied-to-one-or-two-views) |
| Read or write a subrange of bytes | [Byte windows and call arguments](#byte-windows-and-call-arguments) |
| Edit two parts of one buffer | [Two mutable children of one buffer](#two-mutable-children-of-one-buffer) |
| Choose a collection or text iterator | [Borrowing from collections](#borrowing-from-collections) and [UTF-8 strings and cursors](#utf-8-strings-and-cursors) |

#### Call arguments and continuations

`call f a b -> yes no` binds the caller's locations `a` and `b` to the first and second formals of `f`. The caller retains every location outside that binding. Compact `call f else failed` supplies the first caller formals and the grants required by `f`. With `-> joined`, control reaches the same label on both ordinary outcomes. [Shared continuation example](examples/system-shared-call-target.vive)

In a direct call or tail call, list places immediately after the target, including a place named `with`. A target named `else` still supplies its operand types. Its name cannot end the operand list or hide a fragment’s use of a caller place. Use `-` for zero places. Grants can appear on either side of `-`. A list consisting only of grants selects the implicit prefix. A tail call returns the callee's ordinary outcome.

A [fork](../examples/relay.vive) lists the left child’s places and grants immediately after the two targets. A cut of grants alone passes no places. Only `->` ends the cut. Type inference respects targets and places named `with` or `else`. The right child gets the remaining formals. The caller resumes after both return. Joined success requires success from both children. The `parallel` form names the operands of each child and the continuation for each combination of outcomes, including failure to start.

`dispatch tag in f g with ... -> yes no [invalid]` selects a zero-based target. Both indexed call forms resolve each target in the lexical scope of that operand. The tag, actual places and edge labels retain their local names. In a fragment, `in` and `with` delimit the target list. Pass a caller slot named `with` or `else` as an input even if its type is inferred. [Dispatch and fork examples](../tests/integration/linked_calls/admission.py). Targets must have identical entry and exit contexts. An invalid tag takes the separate invalid edge, retaining the arguments; if omitted it shares the declared failure destination, which must still type-check for both situations. `taildispatch` supplies an explicit invalid-tag label. Indirect dispatch lowers to checked comparisons/calls while retaining source locations.

The cut after `with` supplies exactly the listed slots and grants. A grant-only cut such as `with @txn:left` supplies zero slots. To pass the selecting tag to the worker, include it explicitly, as in `with tag @txn:left`. [Binding proof](../../proofs/lean/ViveProofs/CoreSyntax/Dispatch/Binding.lean)

In a view program, `read start length` grants shared read access and `write start length` grants exclusive access relative to the given region. Concurrent overlapping writers or read/write conflicts are rejected by the admitted partition. Distinct addresses or handles do not establish distinct backing. Structurally admissible literal regions can still fail against a shorter actual buffer.

An index or capacity supplied to a storage operation stays read-only unless that place also serves as a destination. Reserving a buffer changes its storage. Moving a resident between sparse slots can change both stores. Neither operation edits its numeric selectors.

The [fork-outcome study](../design/protocol-obligations/fork/README.md) separately proves when one conjunction bit can recover two workers' exact return states: if all four outcome pairs are independently possible and the bit is the only observation, each worker must return the same state on both exits. This is not an equivalence for every checker admission. Its two-bit native adapter is an experiment, not a production instruction or ABI.

The same study's later `JoinPlan` prototype at `08ad40e` checks heap-only workers and four continuations, then selects a conjunction, one child bit or all four outcomes according to the actual destination identities. Its recombination theorem starts after ordinary child returns represented in one common valid world. This separately versioned experiment adds no production fork grammar or Surface syntax, and leaves fault unwinding, progress and emitted-C refinement open.

#### Field paths and returned loans

`ref<T>` grants immutable access to one live typed value; `T` must itself be an admitted stored type. `ref.local view value` borrows a slot; `buffer.borrow view buffer index else missing` and `slots.borrow view cells index else missing` borrow initialized/occupied residents. Failure leaves the new reference vacant and the source unchanged. `ref.field child parent field` projects a declared field. Outside a private record or resource's defining module, only a field explicitly prefixed by `read` may be projected, as in `opaque record Visit cursor:Cursor read key:Key`. The grant applies to that field only: every nested projection checks the nested record's own visibility. It does not permit packing, unpacking, mutation or escaping references. `ref.word` copies a referenced word; `ref.len` and checked `ref.load` read a referenced owned word sequence.

Each reference initially retains its immediate parent. While a descendant lives, its backing storage cannot be moved, dropped, overwritten, reallocated or passed for mutation. This includes scalar writes and callee outputs. At a join of inferred shared references or slices, Core can end intermediate `ref<T>` and `slice<T>` descriptors and record their surviving lenders. Owners and other kinds of loans must remain live. For explicit drops, close the descendants before their immediate parents. Dropping a local reference leaves its referent intact. Multiple local readers are supported, but a `ref<T>` actual cannot be repeated in one call. Unannotated borrowed parameters remain live on both returns and cannot be rebound or dropped. A [single-anchor record or variant](#positions-tied-to-one-or-two-views) may store a `ref<T>` or `slice<T>` field derived from its named view. The checker rejects either loan type in an unanchored field, as a container element or as a generic type argument. A borrowed reference must end within the lifetime of its backing.

A local loan ends after its last reachable use on each control-flow edge. Each use of a loan with inferred parents keeps the necessary backing storage live. A declared origin must survive for the full lifetime of the loan. An explicit `drop` still specifies a use. These rules apply across branches, loops and ordinary refusal.

With a reference as its source and no field names,
`borrow.place selected parent` lends the same referent through the
parent. Surface spells this `selected = &parent`. For a window, span or
slice, Surface spells the [whole loan](#byte-windows-and-call-arguments)
`selected = parent`. Both forms track the parent's lifetime and origin.

Core spells projected reads and borrows as `read.place` and `borrow.place`. Both accept a writable record field as their destination. For example, `read.place p.serial other serial` reads the field `serial` through `other:ref<Packet>` and assigns it to `p.serial`. The checker verifies the destination type and, for a borrowed field, its declared origin. [Field resolution](../Vive/Core/Check/PlaceOperands.lean) · [Packet example](../tests/integration/objects/packets.vive)

The source place can include the field path, as in `read.place p.serial other.serial`. Keep a field named `else` inside the path, for example `borrow.place view page.else`. A separate `else` introduces a continuation.

With `values:slice<word>` and an array field `packet.samples:array<word,3>`,
`borrow.place values packet.samples` lends all three elements. A whole
field loan has no bounds refusal.
For a buffer field, `set n row.items.len` reads the live element count
and `read.place limit row.items capacity` reads its capacity.
`read.place limit row.items.capacity` gives the same result, even
after `buffer.len n row.items` opens the field.
`set n row.side.tag` reads a visible variant's active constructor index.
These queries need no earlier read or edit of the field. A nominal record's
fields named `len`, `capacity` and `tag` keep their declared meanings.

The checker can bind a read-only input field before a window choice.
Repeated selections can use the same reference slot.
A call that passes the whole input can return to another field use
on either exit. Core renews the address before a join can retain it,
even if the other path lends a local array.
Each range checks its own bounds at the original instruction.

A named input group can supply the record. If `lot.offer.bid` is an input,
`set price lot.offer.bid.price` reads its `price` field and
`read.place result lot.offer.bid.else` reads its `else` field.
A projected borrow uses the same input and field boundary. The longest
declared prefix supplies the record even if a separate output or local
is named `lot`. Separate field operands start at the slot named by the
source operand. For example, `read.place result stock bid price` starts
at `stock` even if `stock.bid` is a different input.

A call through a shared record reference or a read-only record input
can copy an aggregate field into a temporary input when the field type
permits copying and forgetting.
The parameter must declare a checked read or use a value binding whose
incoming slot stays intact. An edit or transfer requires the actual place.

An owned field path such as `table.index.root` names a place. It may supply a vacancy, receive an update, or move into another place. The procedure must reinitialize a moved field before using the enclosing value as a whole. The checker distinguishes disjoint fields and tracks each field on both call exits. Opening a resource's fields retains its settlement duty. Passing a path to a `ref<T>` formal borrows the original field. Shared readers must have access to every component of a path. Writing or consuming a field requires permission to open its containing record.

[Ordinary logical procedures](../../surface/spec/SPEC.md#vc-005) can infer a single retained parent when a declared reference, slice or window result omits its origin. For an [inferred private result](../../surface/spec/SPEC.md#s-infer-004), Surface can supply the lenders selected by the expression. For an [inline open receiver](../../surface/spec/SPEC.md#choosing-a-dynamic-implementation), the first formal supplies the inferred origin of a fresh shared reference or slice. The frontend resolves the origin before specialization. Core checks the resulting named origin and its actual backing on each return. Physical `proc` results still require explicit origins.

An incoming shared reference keeps its lender on both ordinary exits. Marking the parameter for edit does not permit rebinding it. A vacant reference or typed-slice result can declare one or more incoming origins, as in `item?:ref<T>@left|right`. Every named origin MUST be a live shared reference or typed slice retained on both ordinary exits. The result is live only on its declared exits. The checker verifies that every possible origin path reaches a declared input and remaps those inputs to the caller's actual slots. While the result is live, every possible origin remains protected. Separate output slots on distinct exits can retain only the selected input. Other local references must close before returning. A returned [window](#byte-windows-and-call-arguments) names compatible incoming descriptors in the same way. A typed result can borrow a projected field of another element type. A writable result needs a writable parent. The projecting operation checks the layout and bounds. [Returned history field](../tests/integration/object_views/access.vive) Exporting borrowed results to C requires a supported [host interface](#vc-013).

Several shared readers in a call can use the same word span, byte view or typed view. The readers see the original element type and extent. A repeated actual shares its saved-word stack, so each callee position and any position it forwards to MUST leave the stack untouched.

When several initially vacant read-only byte or typed view results share one caller destination, the caller observes the last formal bound to that destination, including its exit-specific vacancy. The compiler stages earlier descriptors privately. Writing the second formal first in the worker still gives the second formal on return. [Staging proof](../Vive/Core/Check/ResultSlots.lean) · [Result cases](../tests/integration/optimizer_tools.py)

An exit may repeat the result type and its loan origin. If the formal is `found?:ref<word>@left`, both `ok = found` and `ok = found:ref<word>` inherit `@left`. An explicit annotation MUST match the formal, as in `ok = found:ref<word>@left`. The header checker rejects `ok = found:ref<word>@right` at that declaration. Use separate result slots when the two exits require different origins. [Header proof](../../proofs/lean/ViveProofs/CoreSyntax/Resolved/Header.lean) · [Accepted and rejected cases](../tests/integration/source_forms/check.py)

When both incoming states hold live read loans, a local reference or typed-slice join retains the union of their immediate parents. A vacant incoming state cannot supply a live value. Forwarding follows field and slice projections. Every alternative MUST lead to a declared origin. A Core call MUST give each `ref<T>` or `slice<T>` input a distinct actual slot. Surface can reborrow one shared reference or slice into several slots. [Returned-reference, slice and join examples](../bench/borrow-origins/README.md)
Two arms can reach a join through different shared reference types.
If `field(&box)` lends an integer field of a record, a choice between
that call and `&spare` protects both `box` and `spare`. The temporary
reference to the record can end before the join. A live owner or a
declared lender must still be available on every path that requires it.
A bare scalar, record, array or repeated shared argument can fill its parent slot
at call entry. An earlier scalar read may lend a saved value. A nested
call acquires the parents of a loan before the loan itself.
The arms can cut slices at different depths. The selected descriptor
retains its possible backing storage after an intermediate slice ends.
In either an `if` or a value match, fresh owners backing a joined
loan occupy matching slots in acquisition order. When a call opens
a slice of a fresh array or buffer, the owner slot has the type of
the whole array or buffer. When `read.place` copies an array field,
a slice of the resulting slot borrows the copy. If a later tuple
operand refuses, Surface emits ordinary drops for unpublished disposable
values in reverse order. Each moved input must still satisfy the
declared exit. A tuple yield that
supplies a scalar snapshot emits the read at that operand and releases
its temporary owners at the arm exit. A loan in an ignored tuple
position also releases its temporary owners there. Each surviving loan retains
its owners in the enclosing scope. Each arm starts with the
obligations left by the test.
[Surface reference choices](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields)

For a [fresh owner](../../surface/spec/SPEC.md#lend-a-fresh-owner)
passed through nested calls, Surface emits a checked drop once the
consumer publishes results that cannot borrow that input. Each arm
of an exit match retains the inputs that can back its own payload.

A byte input may be a window into the caller's byte view. A returned
`view<T>` or `mutview<T>` rooted there retains the caller's view and
addresses only the region opened inside the input. The window bounds
and separation rules still apply. In particular, a prefix and a suffix
starting at the prefix length can each lend a writable result. The
caller regains access to the parent after both loans end. An anchored
position that enters or leaves the call requires its original descriptor.

A checked procedure can also name an edited allocation owner as the
exact root of a returned window. The owner is a noncopyable nominal
product without a C layout, a scoped position or a method table. It
stays live on both exits. The window must come from that owner or
an owning field in its original storage. The checker follows each
intermediate window, including every alternative at a join. An
inline field, a staged copy or a reference to a temporary cannot
serve as the allocation backing the returned window.

#### Positions tied to one or two views

A shared reference names the actual projected place. Mutating a disjoint sibling through a helper preserves the loan. This also holds when the helper declares the reference through a transparent alias. Overlapping edits, transfers and disposal must wait until last use. A single-anchor record or variant may contain immutable `bytes`, `ref<T>` and `slice<T>` fields. Every possible origin of a stored loan must derive from the exact view named by the aggregate's slot. An extracted field can outlive the aggregate while retaining its backing. The anchor occupies no storage. This grants no right to store an unanchored loan or use a borrowed generic argument in a heap collection. [Borrowed map fields](../std/map.md)

The parent view MUST remain live after construction moves the payloads. To lend the parent's entire byte range as a field, first open another window covering that range. Unpacking the record or matching the variant returns the original descriptors. The [KV wire format](../../examples/durable-kv/wire/wire.vive) uses a sealed UTF-8 key and a value slice. A caller cannot manufacture the key or refill storage while its loan is live.

With `read row:Row@src`, a primitive such as `bytes.read n row.data row.at u16be ?` can use a stored loan in place. Opening the record's original field slots preserves the named anchor. A helper that declares `read tag:Tag` can receive `row.tag` even if `Tag` lacks copy permission. An edit to a field or its auxiliary stack requires edit access to the parent. Forwarding a field to a helper requires checking that the receiving position preserves the field, including its stack. [Stored window and forwarded bank](../tests/integration/source_forms/logical_calls/arguments.py)

A private anchored value can also carry evidence. In the [KV journal](../../examples/durable-kv/journal/journal.vive) a receipt borrows the exact store through its file until acknowledgement consumes it. This prevents a skipped sync, an intervening revision, a substituted view or a second acknowledgement in the checked client. The [journal proof](../../core/tests/integration/foreign_callback/README.md#journal-writes-before-acknowledgement) ties acknowledgement to successful writes and sync on the same file. Storage providers and the filesystem determine what persists.

Read the punctuation in a slot type as a dependency on the named input places.

- Moving `pos:Position@view` carries its dependency on this particular view.
- A result declared `item?:ref<T>@left|right` can borrow from either input. A caller must keep both possible origins live while using it.
- `pos:PairPos@a&b` depends on two specific views in the declared role order. [Reversing the roles](examples/paired-order-refusal.vive) fails admission.

An opaque record may require a shared view with `anchored Root`, as in `opaque record Position anchored HostRoot index:word`. A slot of that record MUST name its view: `pos:Position@view`, where `view` has type `ref<HostRoot>`. Generic anchors substitute the record's actual type arguments. The record owns its fields; the anchor is a checked dependency and occupies no runtime field. An anchored record is admitted as a direct procedure argument or local, with the single nested-position exception below. It remains excluded from container elements, type arguments and referenced referents.

A returned projection can follow borrowed descriptors to its declared root. The chain stops at an owned position. For `temp:Position@base` with an owned `item`, `ref.local result temp.item` borrows storage in `temp`. A `ref<owner>@base` result cannot carry that address out of the worker, even through an intermediate reference. Return a field of the original view, return the item as an owned value, or unpack a loan stored in the position that actually points into the original view. [Projection rule](../Vive/Core/Loans.lean) · [Return cases](../tests/integration/place_values/check.py)

A declaration may instead require a slice descriptor directly. For example, `opaque record WindowCursor<T> anchored slice<T> offset:word` permits `pos:WindowCursor<T>@data` when `data` is a live `slice<T>`. Its element type MUST be valid in storage. The descriptor remains a separate slot. A sibling or enclosing slice cannot replace that slot, even if both descriptors cover exactly the same bytes or are empty. After a control-flow join, a position may name the joined local descriptor. Either role of a paired position may have its own immutable typed slice as its root. The [paired slice example](../bench/slice-join/scopes.vive) opens `a` and `b` on the same vector and constructs `pos:Cursor@a&b`. Passing `b` before `a` to `read_pair` reverses the roles and fails admission. [Checked examples](../bench/scoped-records/slice-anchor/README.md) · [Library windows](../bench/slice-windows/README.md)

When Surface stages a computed `pos:Position@view` input, the temporary names the caller's actual view, even when the procedure lists `view` after `pos`. Both arms of a conditional must retain that same view. [Scoped call inputs](../tests/integration/source_forms/logical_calls/results.py)

Construction requires the named view to be live. Moving or passing an already-live scoped record MUST retain that exact view slot; a different view of the same root type cannot substitute. A scoped formal's view is a live incoming shared reference, typed slice or byte descriptor of the declared access mode. The procedure retains that view on both ordinary exits. Each exit independently declares whether the record remains live, and a returned record retains the corresponding caller view. A live scoped record prevents dropping or changing its view and backing through the ordinary loan chain. Closing it releases its own fields according to their disposal duties, not the collection. Returned item references may outlive the iterator when their declared collection view remains live. The [scoped-record facts](../Vive/Core/ScopedRecords.lean), including `live_protects` and `cannot_switch`, concern these per-frame dependency tests; they are not full checker/native or foreign-lifetime refinement proofs.

`opaque record LeftPosition anchored Boxes via left inner:Position` wraps one nested scoped position. The outer anchor MUST be a nominal record, its named field MUST be readable from the wrapper's declaring module, and the nested position's resolved anchor MUST equal that field's resolved type. The wrapper MUST have exactly that one field and MUST NOT expose it with `read`. Generic arguments retain their declared order. This exception does not admit ordinary stored scoped records or general stored references.

A private nonresource record anchored to an immutable view may store positions anchored to that same view alongside ordinary storable fields. Its fields are unexposed. Each nested position's resolved anchor type must equal the outer anchor type. Packing checks that **every** nested position belongs to the exact outer view. Unpacking checks the exact view of each destination before restoring its loan. The outer record retains the view until it is consumed or dropped. An anchored record with a `via` projection continues to use the one-field rule above. [Two positions and a scalar on one view](examples/same-owner-adapter.vive)

A sealed variant anchored to one immutable view applies the same origin rule to its active payload. Given `step:Step@view`, the Surface constructor `Ready(Cursor(i))` uses a scoped Core slot of type `Cursor@view`. Opening or matching `Ready` restores that exact view.

Packing or unpacking a wrapper declared via a field requires a live local `ref.field child view left` from its exact outer view, with the nested slot naming `child` as its view. Another field of the same type, another view or a shared ancestor cannot substitute. Ordinary reads may join projections of different fields from the same immediate parent, but that join forgets the exact field and cannot justify wrapping or unwrapping a position. The [projected-field fixture](../bench/scoped-records/projected.vive) and `field_identifies_view_and_index` cover the distinct view and field obligations; native layout and foreign lifetimes retain their separate boundaries.

An opaque record may instead declare two scoped-field roles with `paired left right`, as in `opaque record PairPos paired left right right:RowPos marker:word left:RowPos`. The two distinct named fields MUST each have a single-view scoped record type. Their declaration roles determine the ordered root types independently of physical field order or equal nominal types. A paired declaration MUST NOT be a resource, have an anchor, or expose any field with `read`. It remains excluded from stored fields, container elements, type arguments and referenced referents.

A slot `pos:PairPos@a&b` depends on the exact ordered pair of live shared views. Packing and unpacking associate each named role with its corresponding view, while field operands retain physical declaration order. Fresh fields of a Surface constructor for `PairPos@a&b` use those same view names for their scoped Core slots. Movement, calls and returns MUST preserve both view identities and their order. Each view of a paired formal is an incoming shared reference, immutable typed slice or immutable byte descriptor retained on both ordinary exits. Two distinct live views of the same owner are permitted; equal root types or common backing do not permit substituting one view for another. The view associations occupy no runtime fields.

Closing a paired position releases its owned fields and their disposal duties. An item declared `ref<T>@a|b` may outlive that position while its possible origins remain live. The `|` annotation is an alternative-origin loan, not an ordered pair, and cannot replace `@a&b`; an ordinary reference cannot use `&`. The [paired-position client](../bench/paired-positions/walk.vive) and [substitution controls](../bench/paired-positions/check.py) exercise the distinction. These static dependency rules do not establish foreign lifetime or native-renderer refinement.

#### Borrowing from collections

The generic map's `HashMapIter<K,V>` anchors its cursor to a shared map view. Each step lends the original key and value. A `HashMapDrain<K,V>` takes the map and yields owned entries. Finishing an empty drain returns the backing. Refusal retains the drain. Closing can also dispose of remaining entries.

A list can be cleared when its elements have implicit disposers. It releases original elements from front to back, retains storage, and can be refilled. Lists, hash maps and hash sets accept shared references for emptiness queries. A caller with mandatory-disposal elements must take and settle them explicitly. [Owning list history](../bench/linked-list/clear.vive)

The default owned hash map and hash set have capacity zero after a zero reservation. Construction makes no allocator call. The first insertion can allocate and can take its ordinary refusal exit. Shrinking an empty collection to zero releases its backing. [Empty map and set](examples/empty-hash-capacity.vive)

Hash maps and ordered maps offer three writes. A missing key installs the
offered pair. On an equal key, `try_insert` refuses and returns both offers,
`insert_if_absent` disposes of both offers and keeps the resident pair, and
`put` retains the resident key, installs the offered value and disposes of
the offered key and the old value. `insert_if_absent` returns 1 on insertion
and 0 on a duplicate. Each write returns both offers on allocation refusal.
`get` lends the resident value from the map. `copy` returns an independent
value and requires permission to copy. Both refuse a missing key.

Sets apply `try_insert` and `insert_if_absent` to a single key.
`replace` yields `None` when inserting a new key or `Some(old)` when
replacing an equal key. The caller owns the displaced resident. All three
writes return the offered key on allocation refusal. A hash set reports
dense slot capacity. Removal unlinks a resident without shrinking, clear
retains the cells and directory, and drop releases both.
[Hash collections](../std/owned-collections.md) · [Ordered collections](../std/btree.md) · [Duplicate and loan cases](../std/tests/collections/insertion.vive)

A shared ordered map or set iterator reports its exact remaining length across reads from either end. A checked clone copies its position while both iterators borrow the same tree. Returned keys and pairs stay live after either iterator closes while the tree view remains live. A refused clone leaves its original position usable. [Bounded set clone](examples/ordered-iterator-clone.vive)

An ordered map can lend separate key and value iterators. A client can read either end, retrieve the exact remaining length, and try to clone its position. Each item borrows the original map, independently of either cursor. Opening or cloning a nonempty traversal can refuse path storage. [Retained owning value](examples/projected-owned-value.vive)

A shared binary heap iterator retains its heap across either traversal direction, cloning and returned element references. Its length is exact, and opening or cloning requires no new backing storage. [Retained heap item](examples/shared-heap-resident.vive)

#### UTF-8 strings and cursors

UTF-8 emptiness, character-boundary, whitespace, ASCII, equality and
literal membership tests return `bool`. Byte lengths, offsets and the
validated byte count from `utf8_validate` return `word`.
[Clip a prefix at a character boundary](examples/utf8-prefix.vive)

The checked `u8` scalar stores an octet. `u8.from_word` accepts 0 through 255 and takes its refusal edge for larger words. `u8.to_word` preserves the value. `buffer<u8>` stores one byte per live element; a shared `slice<u8>` retains the same owner, including when empty. Structural keys compare octets in unsigned order and widen them into the existing word hash. Joined workers can share octet references and slices under the [structural sharing rule](#vc-008). [Octet cell](examples/owned-octet-cell.vive) · [Owning views and collection evidence](../bench/owned-octets/README.md)

A shared octet slice supports `slice.read` with the eleven byte layouts (including [Surface packed reads](../../surface/SYNTAX.md#read-or-edit-packed-fields-in-place)), plus `slice.find_byte` and `slice.rfind_byte` with an octet needle. Results are relative to the selected slice. Reads beyond its end and searches with no match take the refusal edge without changing the destination. [Checked field and search example](examples/utf8-octet-search.vive)

An owning UTF-8 string stores a contiguous sequence of initialized octets. Its byte view is a shared slice into that same allocation. A valid string subrange returns the corresponding byte subrange, and an empty slice still retains the string. Growth and mutation require the exclusive owner. [Checked string slice](examples/utf8-owned-octets.vive)

Indexed string edits use byte positions at UTF-8 character boundaries. An invalid position or refused growth preserves the original string. ASCII case conversion can edit an exclusive substring in place. With a shared view, it can create a new string or compare two views while folding only ASCII letters. UTF-16 conversion reads two-octet units. Strict decoding refuses an unpaired surrogate, lossy decoding emits U+FFFD, and an encoding iterator borrows its UTF-8 source. [Text operations and limits](../std/coverage/TEXT.md)

A line cursor borrows its original checked string. LF and CRLF terminate lines, and a final lone CR is part of the last line. A clone copies the remaining interval. Both cursors can read from either end, and a line remains valid after they close while the string view is live. [Cloned line positions](examples/utf8-lines.vive)

A Unicode whitespace cursor can be cloned and read from either end. It yields borrowed subranges of the original checked string and treats vertical tab, NEL and nonbreaking space as whitespace. The five trim spellings preserve the original byte positions, including the empty result of trimming an all-whitespace view. [Retained Unicode words](examples/unicode-whitespace.vive)

An ASCII whitespace cursor skips 0x09, 0x0a, 0x0c, 0x0d and 0x20 in both directions. A clone starts at the same unread range and advances independently. Its items and the three ASCII trim operations return validated subranges of the original string. Vertical tab and non-ASCII whitespace stay in those ranges. [Checked traversal](examples/utf8-ascii-whitespace.vive)

A literal match iterator retains its two exact shared string views in a paired record. Each result belongs to the haystack alone and may be used after the iterator and the pattern are released. Forward and reverse iteration independently choose disjoint matches and report offsets relative to the original haystack view. An empty literal visits every Unicode scalar boundary once. Once exhausted, the iterator stays exhausted while it retains its two input loans. [Runnable result lifetime](examples/utf8-match-outlives-pattern.vive)

A literal split cursor retains the same two ordered roots. Each result borrows only the haystack. A bounded cursor may return its entire remaining view as its final item. Even a zero-limit cursor retains the pattern until the cursor is dropped. [Executable remainder example](examples/utf8-split-outlives-pattern.vive)

#### Word spans and slices of unread elements

A [framed window read](../tests/integration/source_forms/logical_calls/windows.py)
such as `rows[first..stop][i]` opens the checked descriptor before
evaluating the subscript. It uses the same relative index, loan and
element type as a read through a named descriptor. In particular,
a typed octet read yields `u8` and a raw byte read yields `word`.
To edit `rows[first..stop][i].data[j..]`, the frame opens a mutable
window of rows before the mutable field projection. The field cut
uses the projected descriptor as its parent.

For a resident edit through a window, the first saved index
identifies the opened receiver in the call. The relay retains the
original window and indices. An indexed method uses the same operand
as a call to its procedure with an explicit loan.

A framed store such as `rows[first..stop][i].key = value` opens
the mutable descriptor, saves the indices and then uses the usual
typed store. A compound update reads its old value through the same
descriptor at those indices. The indexed store proof retains the
original range in the destination path.

Assigning a span in framed source lends its entire range with
`borrow.place`. A conditional can select a span or an owner window.
Only the selected arm evaluates its bounds.
[Borrowing a span](../tests/integration/source_forms/logical_calls/windows.py)

Surface allocation expressions supply a vacant destination to `owner.new`,
`owner.from`, `buffer.init` or `slots.init`. A storage type argument on an
initializer such as `buffer.init<T>(n)` determines the element type of
the destination. Core receives only the destination and its count or
initial words. Refusal leaves the destination vacant.

In a parenthesized Surface instruction such as
`slots.move(rows, i, rows, i + 1)?`, the caller evaluates the
`storage-word` inputs in order and preserves each across later edits.
Core receives slots or literals in those positions. A failed input
takes the caller's failure edge before the storage instruction runs.
The storage operation determines which places are live on each edge.
For `array.fill` and `buffer.repeat`, the seed reaches Core in a live
place of the destination's element type. A named seed stays live.
The caller releases a temporary seed on either exit if its type
requires disposal.

For a computed `view.write` value, Core receives a place of the
view's element type. For `slice.find_byte` and `slice.rfind_byte`,
the searched byte reaches Core in a `u8` place. These instructions
read the value and leave its place live.

A storage selector retains the written field or layout name.
For example, in `read.place dst row tag` the final operand names a
field even if a slot is also named `tag`.

A range supplied to a Surface storage query or slice copy reaches
Core as a checked span, slice or shared byte view. Its loan follows
the same lifetime and overlap rules as a named input.

Surface can prepare a computed offer in a fresh place before `buffer.put`,
`slots.put`, `prefix.put`, `compact.keep`, `cell.new` or `slots.fill`. A slot index
used across preparation retains its earlier value. Success transfers the
offer. On refusal, the caller drops a prepared temporary. If preparation
fails before `slots.fill`, the ticket stays live. A descriptor property
such as `dst.capacity` supplies a fresh scalar. A [field of a named
product](../tests/integration/source_forms/logical_calls/places.py) transfers
its place even when it has the same name.

A [take expression](../tests/integration/source_forms/logical_calls/places.py)
lowers to `buffer.take`, `slots.take`, `compact.next` or `compact.next_back`
into a vacant place. If a resident transfer introduces a named scalar in
a block that can repeat, Surface emits `clear` before the transfer. This also
applies to `cell.take`. To replace a live scalar, the caller stages the item
and publishes it only on success. Integer widening happens after the take
in the caller. A `compact.last` expression issues `compact.last dst cur`
with a `ref<T>` destination rooted in the `compact<T>` cursor.

A Surface read of `row.data[i]` for an `owner` field borrows the field
through the record and uses `ref.load` at word index `i`.
`items[r][i]` and `rows[r].data[i]` first borrow the indexed resident.
The inner word index runs only after the outer borrow succeeds. The read
releases its loan without moving the owner. An indexed write to an editable
record field uses `owner.store`. A compound update uses the same saved index
for both operations.

Core provides read-only word spans. `span.open view source start count` opens a local `span` over an `owner`, another span or a `ref<owner>`. Pass `source[start,count]` to a live `span` parameter to open the same range for a call. Both bounds count words. If the range does not fit, the call takes its refusal edge before entry. `span.len` and `span.load` read it. Each local span retains its immediate source until dropped, preventing mutation, movement or disposal along the chain. Dropping the span ends its loan without freeing the backing allocation. Borrowed span parameters remain live on both returns. Spans cannot be stored in records/containers or used as generic type arguments.

In typed storage, `slice.open dst cur start count` can borrow from a `compact<T>` or a `ref<compact<T>>`. Index zero is the first unread element. The kept prefix and any holes are outside the view. Opening succeeds exactly when `start ≤ unread_length` and `count ≤ unread_length − start`. A zero-length view at the end succeeds. Refusal leaves the destination vacant and the cursor intact. Opening or reading a slice transfers no element. While the view or one of its descendants is live, the checker excludes conflicting cursor advances, keeps, moves and closes. An independent cursor can still advance. [Executable example](examples/compact-unread-slice.vive) · [Rejected close](examples/compact-slice-release.vive)

#### Byte windows and call arguments

`bytes` and `view<u8>` grant shared access to an octet range. Both support `bytes.len`, `bytes.equal`, `bytes.window`, `bytes.load` and [packed reads](examples/octet-call-views.vive) with `bytes.read`. Use `mutbytes` or `mutview<u8>` for `bytes.store`, `bytes.write` and exclusive child windows. An incoming borrowed parameter must keep its descriptor live in its original slot on both ordinary exits.

A [single-anchor record or variant](#positions-tied-to-one-or-two-views) can store a `bytes` field. For example, `opaque record Item anchored bytes data:bytes` lets `item:Item@root` hold a window of `root` while `root` remains live. A `mutbytes` descriptor can [anchor a position](#positions-in-mutable-bytes) and lend a shared window to its `bytes` field. The checker rejects `mutbytes` fields and unanchored `bytes` fields. It rejects both descriptor types as container elements or generic type arguments.

As live call inputs, `bytes` and `view<u8>` have the same access and count individual octets. So do `mutbytes` and `mutview<u8>`. Either exclusive descriptor can lend either read-only form without copying storage. A raw byte view supplies `u8` when inferring the element type of a generic typed view. Plain octets can take the [packed format](examples/packed-buffer-call.vive) of a live formal or a loan destination. A cut on plain octets counts bytes. Packed formats and other element types retain their declared layouts. A [whole or bounded reborrow](examples/octet-result-views.vive) can use either octet spelling while retaining its parent. The caller’s fresh result slot must have the declared type.

A branch that selects a view uses one typed slot on every incoming edge.
The slot determines the layout and access at subsequent uses.
A shared `view<T>` can reborrow an exclusive `mutview<T>` with
the same element type.
A raw projection can expose the selected byte range for a different
packed layout. If the parent cannot supply that layout directly,
Surface opens a raw window and reborrows its extent. Neither
step can strengthen access.
[Surface window choices](../../surface/spec/SPEC.md#lending-bytes-to-a-call)
require a destination type when the supplied views differ.

If several parameters receive the same whole descriptor, all must be read-only. The usual [separation and refusal rules apply across both forms](examples/octet-call-views.vive). A mutable whole view may also share its parent with the literal empty window described below. Success and ordinary refusal restore the caller's original access. A fault has no caller continuation, and prior host-buffer writes can remain visible. This call admission does not introduce general subtyping, escaping views or a new host ABI. The typed C entry's separate interval admission is specified in VC-013.

Surface lowers `data[first..=last]` to a counted window. It checks
`first ≤ last < word.max` before computing `last + 1 - first`.
A failing check follows the caller’s refusal path before any later
argument runs. The ordinary range and loan checks still precede entry.

An array or buffer of `u8`, a reference to either or a `slice<u8>` can lend
initialized octets as `bytes`, `view<u8>` or [packed bytes](examples/packed-buffer-call.vive).
A `compact<u8>` cursor or a reference to it lends the unread suffix.
A shared `view<T>` parameter can infer `T` from these octet lenders.
A directly held writable array or buffer can lend an exclusive range.
One call can use a different format for each cut of the same storage.
A cut on the storage counts octets. For example, `data[1,3]` gives a
`bytes<u16be>` parameter one complete cell and a trailing byte.

The actual can be the whole place or a window `data[first,count]`. Bounds and separation are checked before transfer. Shared loans can overlap. A writer needs exclusive access to its range, including against other live views. Last use releases local views when their dependents have ended. The caller recovers the same storage after either ordinary exit. Completed writes remain visible even if the callee refuses. [Checked octet loans](../std/tests/byte_buffer/main.vive)

A shared `bytes`, `view<u8>` or packed byte result may borrow a row of a
retained `slice<bytes>` and name that table as its origin.
It may also name a retained reference, a `slice<u8>` or a slice of records, arrays, buffers, cursors, cells or slots. The projection may follow references to a byte array, a byte buffer or the unread suffix of a compaction cursor, including a place in an occupied indexed slot. A returned projection through one or more windows can still name the original window alongside a stored input. Every edge from shared storage into a window must lend the original octets. The selected octets provide the backing through the result’s last use. The reference machine retains their immutable contents. Native code uses the original address. Storage owned by the returning frame and temporary representations of other element types cannot escape this way.

A local window can name its compatible incoming or local lenders.
For example, `part:mutview<word>@left|right` can borrow a projected
array from either writable view. Shared byte windows can also name
references or the slices described above. The selected lender must be
live when it grants access. Ending an intermediate projection retains
the named lender until the child ends.
[Conditional projections](../tests/integration/object_views/README.md)

A shared reference to a `buffer<u8>` can also lend a `view<u8>`.
The view covers initialized elements and keeps the buffer borrowed
until its last use.

A shared record reference can lend a visible nested buffer field directly. For example, `p.chunk.payload[first,count]` lends a shared `bytes` window of a `buffer<u8>` without copying the buffer. Omit the bounds to lend all initialized bytes. A `slice<T>` input borrows the live elements of a `buffer<T>` place. In a typed Surface call, `p.rows` or `&p.rows` supplies `p.rows[..]`, with the length read at that argument's position. The temporary slice follows the same rules for simultaneous edits and returned references as the explicit window. Use `p.rows[first,count]` to supply a shorter interval.

A synchronous call can borrow inline storage or a directly held buffer
as a typed view. The requested element type determines the extent.

| Actual storage | View element type | Element count |
| --- | --- | ---: |
| `array<T,N>` | `T` | `N` |
| `buffer<T>` | `T` | Initialized length |
| A C product `T` | `T` | 1 |
| `array<T,N>` | `array<T,N>` | 1 |

The element has a C layout and every scalar leaf admits all bit
patterns. Padding is allowed in a typed view. A `view<T>` shares
the storage. A `mutview<T>` requires exclusive access. An inline
place behind a shared reference grants only read access. Overlap
rules apply even when one argument borrows a whole array and another
borrows its elements. A child view keeps its lender borrowed through
its last use. Passing the lender to an exclusive byte or typed view
parameter [requires ending that loan](examples/typed-call-bypass.vive).
Both ordinary exits preserve completed edits. Buffers retain their
length and capacity.

An array can also supply `slice<T>` with the same backing and bounds
as a full `slice.open`. An octet array can also lend a whole or
bounded byte view.
For other layouts, [`view.project`](../tests/integration/object_views/README.md)
checks whether the selected object can be exposed as bytes.

A vacant local `slice<T>` may name one or more incoming references or slices
as lenders. Each assignment must trace its source to those inputs. The slice
then retains its declared lenders, so references to intermediate fields and
elements can expire. A local reference or an edited owner cannot serve as a
named lender of a slice.

A whole `slice<T>` can supply a live `view<T>` input for the same
unrestricted scalar `T`. The view begins at the slice's first element
and keeps its element count. This loan and any returned views are
read-only. The reverse conversion would give a typed reference into
byte-backed storage and is unavailable.

For a live `view<T>` or `mutview<T>` formal, `data[first,count]`
borrows that many elements starting at `first`. The parent is a
typed view or storage that can lend its elements at the requested
access mode and type. Raw bytes still require an explicit `view.open`
to interpret their layout. An invalid range takes the call's refusal
edge before entry. Several ranges on the same array or buffer share
one loan. Any two ranges must be disjoint if either permits edits.
[Resident split](../tests/integration/object_views/access.vive) ·
[Typed windows](../tests/integration/packages/record-client.vive)

For a live `slice<T>` formal, `data[first,count]` opens a temporary
`slice.open` loan from any parent accepted by that operation. Both
bounds count elements. Each argument gets its own descriptor. A range
outside the parent takes the call's refusal edge before entering the
callee. A returned loan retains the backing through its last use.
It may leave the caller only through a declared origin.
[Returned slice loans](../tests/integration/source_forms/logical_calls/windows.py) ·
[Shared slice windows](../tests/integration/object_providers/provider.vive)

A fixed array with a live shared loan can supply a declared read or
`val` array input. The receiver must retain the input on both ordinary
exits. The retained input goes through the read-only storage check even
when the body edits the private `val` copy. A live mutable window still
prevents access to its parent array.

Distinct fields of an editable record can lend their arrays in the same
call. The ordinary exclusivity and window checks still apply. An edit
requires the actual array and cannot use a copy of a shared field.
A returned byte or typed view keeps the lender live through its
last use. On return or refusal the array retains all completed edits, including a prefix
written before a later bounds failure.
[Array call examples](../tests/integration/object_views/access.vive)

Call elaboration supplies the view materialization and restoration instructions. A configured source program cannot insert them into a procedure body. Restoring a materialized region requires its live descriptor and the exact lender. Pass the storage or its byte window to the call so the compiler can issue both operations. [Source admission](../Vive/Core/Check/Declarations.lean) · [Lender rule](../Vive/Core/Check/SlotEffects.lean)

`bytes.window child parent first count ?` checks the half-open range and initializes a local byte descriptor on success. A rooted result such as `child?:bytes@parent` can return it to a caller. A writable child requires writable access and excludes conflicting uses of its parent until the child ends. Empty windows keep the parent pointer. The check compares against the remaining length before forming an address. A child inherits exactly the requested length, so a successful four-byte window can feed a four-byte load at offset zero with one range check. Replacing the descriptor invalidates facts about its earlier extent.

A logical prefix such as `data[..count]` uses the ordinary counted window
with offset zero. The same rule applies to a typed sequence, with the
count in elements. The existing lender and bounds checks apply on both
shared and exclusive calls.

Surface lends a whole window, slice or span with `borrow.place child parent`
in one total step.
The [Reference rule](../../proofs/lean/ViveProofs/Surface/SharedResult.lean)
preserves the complete descriptor of a live parent. The checker
enforces the lender, permission and lifetime of the loan. In the
[`renderedObjects` profile](../design/checked-declarations.md#check-proof-coverage),
[the certified C statement](../Vive/Core/Native/ObjectC/Access.lean)
copies the parent address and length, even for an empty loan.
A dynamic cut retains its bounds check and can refuse.

A `slice<T>` destination can borrow all initialized elements of a
named array or buffer of `T`, or all unread elements of a compaction
cursor, directly or through a shared reference. Use `borrow.place`
or pass the place as a `slice<T>` call argument. The total projection
retains the lender. Native C uses a null pointer for a newly formed
empty slice. Reborrowing an existing slice preserves its pointer.

A shared cut such as `slice.open child batch.pending i n ?` can use a
visible field of a record reference. For a cursor field, `i` counts
from the first unread element. To lend the whole field, use
`borrow.place src batch pending` then `borrow.place child src`.
A shared descriptor argument may name a visible array, buffer or cursor
field of a read-only product input. The loan leaves the product intact.
An [indexed result](../../surface/spec/examples/observations.vive) can
first select a row with `slice.get` and lend one of its array fields.
A typed object view projects the array with `view.project`.

For a shared raw, typed octet or packed destination, `borrow.place` can
lend all initialized octets of a named `slice<u8>`, octet array or octet
buffer, or the unread octets of a `compact<u8>` cursor. The array, buffer
or cursor can also be a reference. This total
[shared projection](../Vive/Core/Check/CallAccess.lean) keeps the lender
live. Reference holds immutable octets. Native C points into the original
storage. A returned loan still requires a compatible retained input.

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

A statement fragment used in an instruction body MUST receive each
caller place it names, including destinations. In
`call first {src}[{start},1] {dst} ?`, the view, start and destination
can come from separate syntax inputs. An omitted default that names
`off` cannot read the caller's `off`.
[Window operands](../tests/integration/source_forms/logical_calls/packed.py)

A call can narrow a view with `view[offset,count]`, as in `call decode input[pos,n] output[0,n] written else refused`. The bounds are unsigned 64-bit literals or live word registers. For `view<T>` and `mutview<T>`, both bounds count elements of the same type. Raw and packed Core byte descriptors count bytes. A nonempty typed window starts `offset * sizeof(T)` bytes after its parent’s address. The count remains in elements. This works for records with padding and restricted fields.

Each window requires `offset <= parent.len` and `count <= parent.len - offset`. The caller checks every window against the original descriptors before transferring any arguments. Failure takes the ordinary refusal edge with no callee effects. An empty window keeps the parent’s address, even at the end of the view or on a null-backed empty parent. The callee can narrow its window again. Either ordinary return restores the complete parent descriptor and retains completed writes.

A Surface logical caller can compute both window coordinates as expressions, as in `shade(edit packet.tags[0,n])`. It evaluates the coordinates and scalar inputs in written order. A scalar read before a later edit supplies its earlier value, including in an explicit `invoke`. If preflight and callee refusal need different continuations or live places, Surface opens the requested descriptors before dispatch. The caller then retains every untransferred offer on preflight failure and gets the callee's declared places on refusal. Simultaneous writable sibling windows use one checked call to grant the disjoint views.

A Surface tuple such as `left right := row.items[..cut], edit row.items[cut..]` uses the call rule to lend both windows. On an array or buffer it infers a shared and an exclusive typed view of the element. Other windows in this tuple can have their own parents and element layouts. Cuts share one parent only when their selectors resolve to the same layout. The caller preflights each parent’s grants before publishing the tuple. Each grant keeps its captured start and length, including the last element of an inclusive interval. For a contiguous partition of one parent in a tuple, a call or a worker pair, Surface can split each remaining prefix with another two-window call. Calls, tuples and worker groups can split one projected array field. Within one call or tuple, disjoint fields of a typed row can share the selection. When a window edits a row, siblings that repeat its index name or literal reuse the first selection and any common array projections. If any worker requests an edit, the first matching argument opens the array with write access. A shared child still has read access only. Each cut counts units of the original parent, even when the children interpret its octets differently. Each call proves separation at its own cut. Every cut must succeed before the tuple binds its results or the consuming callee or workers enter.

Once a tuple holds a distinct descriptor for each result, it can
reborrow those places directly in result order. Asking twice for
`edit rows[i].cells[..]` still [conflicts](../tests/integration/source_forms/logical_calls/windows.py)
even if the first binding is unused.

Several shared view formals can use one parent, including overlapping windows. Repeated slots share their saved-word stack. If either formal writes, the caller can pass the whole parent and `view[offset,0]` in either argument order. The offset may equal the parent length. A larger offset refuses before the callee runs. A count held in a word does not supply this evidence even when its value is zero. The `empty_whole` procedure exercises both argument orders. [Core example](../bench/byte-windows/native.vive)

Other pairs that write through a shared mutable parent must both be windows. Literal offsets and counts qualify when their half-open intervals are disjoint, including adjacent or empty intervals. Endpoint comparison uses unbounded arithmetic. A dynamic prefix `view[0,cut]` may also be paired with `view[cut,count]` when both use the same resolved word or literal for the cut. `call exchange buf[0,width] buf[width,width] width ?` passes adjacent writable blocks. Independently selected dynamic positions need a checked split even when particular runtime values are disjoint. Every window must fit its parent before the call. [Checked split example](../bench/byte-windows/split-at.vive)

The common refusal edge must admit both the unchanged preflight state and the callee's declared refusal state. A windowed call that consumes an owner on refusal can therefore be rejected even when the equivalent whole-view call is admitted. The final `?` uses the same rule. Uncatchable faults retain the existing unwind behavior and any completed external writes. Windows are temporary call descriptors, not stored slice values or a new Surface connector.

A synchronous C provider may borrow shared or exclusive byte views through a `noescape` declaration. The views stay live on both ordinary exits. Readers may overlap each other. A writable view must be disjoint from other active arguments. An out-of-bounds projection refuses before C receives the pointer. [Foreign byte inputs](#foreign-byte-inputs)

#### Packed reads and named byte fields

`bytes.read dst view offset layout` reads one unsigned packed element at a byte offset using any `byte-layout` listed in VC-007. The complete element must fit within the view; otherwise the failure edge preserves every slot and byte. Successful reads zero-extend into a word, except that a 64-bit layout fills the word. A six-byte `u48le` or `u48be` field occupies exactly six bytes at its offset. Its decoded word ranges from `0` through `0xffffffffffff`. Alignment is not required, and reading through a mutable view does not modify its bytes. `bytes.load` remains the one-byte form.

A quoted byte literal can also supply the source view for `borrow.place`, `bytes.len`, `bytes.load`, `bytes.read` or `bytes.window`. It has the same read-only backing and decoded length as a byte literal passed to a procedure. In a logical frame, the compiler resolves `.len` and `.stride` on a quoted literal to word constants. The length counts decoded bytes and the stride is 1.

A live immutable byte local obtains its entry value from its byte initializer. In a program supplied through the Core API, the slot must omit a separate loan-origin annotation. The initializer identifies either the literal or the live immutable byte parameter providing the capture. [Initial slot theorem](../Vive/Core/Check/SlotDeclarations.lean)

`bytes.write view offset layout value` writes one unsigned packed element through a `mutbytes` view, using any `byte-layout` listed in VC-007. Before any byte changes, the complete element must fit at the byte offset and the word must fit the selected unsigned width. All words fit a 64-bit layout. Either failure takes the ordinary failure edge with all slots and bytes unchanged. Alignment is not required. `bytes.store` remains the one-byte form. Earlier successful writes retain their existing visibility after a later refusal or fault.

The [scalar and view libraries](../std/modules.md#bytes-and-words)
use ordinary checked declarations. `std.be` and `std.le` share a
nominal byte width from 1 through 8. A short read refuses. A write
checks the length before the value, returns `Short` or `Overflow`
on refusal, and leaves the bytes untouched in either case.
`std.words` scans readonly spans with checked addition. Missing
keys give a successful `None` result.

A named packed view carries its layout identifier through type checking
and interface transport. It uses the byte descriptor ABI and retains its
full byte count. A named scalar field lowers to `bytes.read` or
`bytes.write` with the declared byte offset and format. An indexed
member selects a packed scalar view over the same extent. Its ordinal
uses the existing checked cell offset. Exposing that view keeps the
permissions and origin of the original descriptor. [Named packed
views](../../surface/spec/SPEC.md#read-and-write-packed-fields)

A `bytefields` declaration names an unsigned 64-bit extent in bytes and one or more unsigned fields. For example, `pub bytefields Header 8 kind:u8@0 length:u32be@1` gives `Header.extent` the word value 8. A read using `Header.kind` expands to offset 0 and layout `u8`. A write using `Header.length` expands to offset 1 and layout `u32be`. Each field has a distinct name, and `extent` is reserved. Fields must fit within the declared extent and must be disjoint. Gaps and unaligned offsets are permitted.

A bound place such as `g.extent` or `g.item.extent` keeps its value even if an import adds a byte layout with the same name. This applies to saved procedures and to ordinary inputs, outputs and byte offsets. In `bytes.read value data g.field u16be ?`, `g.field` is the offset. In `bytes.read value data g.field ?`, it selects a named byte field.

Core and proof coverage resolve a value operand ending in `.extent` using the types declared before specialization. If `row:T` exposes no field and `row` names a byte layout, `row.extent` keeps the layout’s size even when the caller supplies a record with an `extent` field.

The layout name must be distinct from type names declared in the same scope. Omit `pub` to keep the layout local. After `import "wire.vive" (Header as Packet)`, use `Packet.kind` or `wire.Header.kind`. The same rule applies to `extent`. Use `pub import` to re-export the selected name. Two providers can define different layouts named `Header`. Each procedure uses the names in its own file.

In a [fragment or family](../tests/integration/source_forms/logical_calls/packed.py), a literal layout name belongs to the template's defining file. A statement fragment that reads the literal `row.extent` keeps the layout even when the caller imports it and has an input group named `row`. Pass the group explicitly to read its fields. A supplied layout name belongs to the file that supplied it. A slot or visible field in a family’s declared frame still takes precedence in a value or typed offset. For `bytes.write dst Header.kind {layout}.extent ?`, the template selects the field and the argument selects the size written there.

Each named access checks only the bytes it reads or writes. A one-byte view can supply `Header.kind`. If a procedure writes the kind first, a later refusal writing the length preserves that earlier write. The view supplies the access authority, and writes require `mutbytes`. The extent is a word constant and introduces no runtime object or custody. A library that requires a complete frame must explicitly check the view length. The library also defines which encoded values are valid for its protocol. [Executable field example](examples/named-byte-fields.vive)

For linked typed storage sources with named layouts, the declaration query includes `byteLayouts`. Each entry gives its `name`, `sizeBytes` and `fields` in declaration order. Each field gives its `name`, source `layout`, `offsetBytes`, `widthBytes` and `byteOrder`. The byte order is `"little"` or `"big"` for multibyte fields and `null` for `u8`. The query omits `byteLayouts` when no layouts are declared.

#### Proofs about byte ranges

Select any caller slots whose physical byte ranges are known. [`CallerLoans`](../Vive/Core/ByteCalls.lean) assumes those loans are pairwise compatible and every selected exclusive view has write access. For whole arguments, `ByteRanges.checked_call_loans` proves that each formal using one of those slots borrows the parent's extent with the formal's access. The borrowed loans are pairwise compatible, including repeated readers. `checked_join_loans` gives the same compatibility across two workers with separate inputs. `callArguments_slots` relates positions to the resolver's arity check. [`Native.Argument.read_descriptor`](../Vive/Core/Native/Transfers/Layout.lean) proves that when a live reader borrows an exclusive view, `wholeArgument` selects a read-only descriptor and preserves whether the worker expects a value or an address. Type substitution, execution, return restoration, foreign provenance and native-C refinement require separate evidence.

`ByteRanges.Window.window_reborrows` proves that a bounded window of a valid parent has representable nonempty addresses and reborrows the parent's loan. `checked_pair` preserves compatibility after independently narrowing already compatible parent loans. Their premises include parent validity, bounds and the admitted parent permissions. They do not prove interpreter restoration or C-emitter refinement; those have separate [reference and guarded native checks](../bench/byte-windows/README.md).

`ByteRanges.Window.checked_siblings` proves compatibility for two windows of one parent when the original caller expressions are readable, both windows fit the valid parent and the concrete call passes the checker. These offsets and counts are in bytes. For Reference windows with a common element stride, [`Portion.apart`](../Vive/Core/Reference/WindowSeparation.lean) proves that cuts admitted as disjoint remain disjoint after scaling to bytes. `supplied_guard` shows when a retained non-prefix start bound on that same actual also establishes a prefix bound. Both expressions are read from the untouched caller frame. A prefix guard may therefore be omitted only when the independent retained guard implies it. These results do not prove pointer provenance, interpreter restoration, C rendering or provider behavior.

### Quoted byte arguments

In typed storage, an ordinary synchronous `call` can pass `"..."` or `b"..."` to a `bytes` parameter. The callee receives an immutable view over exactly the decoded bytes, with no terminator. `""` has length zero. Spaces, `#` and angle brackets inside the quotes are data. Raw characters use UTF-8 without normalization. Both forms accept `\"`, `\\`, `\n`, `\r`, `\t` and `\0`. Only text accepts a Unicode scalar escape such as `"\u{ff}"`, which yields C3 BF. Only a byte literal accepts `\xHH`, which consumes two hexadecimal digits and emits one byte. For example, `b"\xff"` supplies FF. A raw line feed, a surrogate or a scalar above `0x10FFFF` is invalid.

For example, `call ascii_prefix text 0 "<window" 1 matched ?` supplies the seven bytes of the pattern without adding a parameter to the enclosing procedure. The callee may pass the view to further synchronous reads. A `mutbytes` formal rejects the literal. The existing backing rules also apply when a callee validates its input locally. A literal cannot stand in for the incoming descriptor of a position rooted in another view. [Checked byte-input example](../bench/byte-inputs/aliases.vive)

For a read-only window, attach `[offset,count]` to the closing quote.
In `call write_read dst "[é\0"[offset,2] result ?`, the first bracket
is a data byte. At offset 2 the callee sees the bytes `0xA9, 0`. At
offset 3 the window exceeds the literal and the call refuses before
the callee can write to `dst`.

### Immutable package data

`locals table:bytes=palette` binds a live immutable view to the
[package data symbol](../design/packages.md#compute-a-shared-byte-array-at-build-time)
`palette`. The slot takes an ordinary physical name, so
`locals color-table:bytes=palette` refers to the same symbol.
The package or a direct dependency must declare its positive
byte size. Reference resolves the symbol to one interned payload.
Native workers refer to the same constant array by name and size.
No view of this storage may be used for a mutable access or escape
as a loan from an unrelated formal.

The initializer is a concrete public procedure with one live
`mutbytes` formal retained on both exits. Reference starts it on zero
bytes and publishes the contents only on success without a fault or
allocation attempt. The instruction budget is 100,000 per destination
byte. The concrete call graph must be isolated and have checked bodies.
Parallel dispatch, scheduled operations and conversions between raw
bytes and aligned native objects are excluded.

[Reference proofs](../../proofs/lean/ViveProofs/Compiler/ByteLiterals/Reference.lean)
connect published bytes to the successful checked run and a matching
slot. The [native declaration proof](../../proofs/lean/ViveProofs/Compiler/ByteLiterals/Native/Declaration.lean)
covers the emitted symbol and extent. The C toolchain and linker
remain responsible for the definition and its address.

### Positions in immutable bytes

An opaque record can anchor its fields directly to an incoming immutable byte descriptor. For example, `opaque record Utf8Bytes anchored bytes size:word` permits a local or formal `pos:Utf8Bytes@data` when `data:bytes` is live. The record holds its declared fields. The named dependency adds no pointer or runtime identity test. A library can validate `data` before it constructs `pos`; its validation determines what callers may infer from that value. [Checked UTF-8 client](../bench/utf8/raw-view.vive)

### Positions in mutable bytes

A position can name a layout, as in
`opaque record ReadingPos anchored mutbytes<u24be> index:word`.
The anchor must have that layout. The same rules for exclusive edits
apply to both plain and packed mutable bytes. A position anchored to
`bytes<u24be>` follows the immutable rules above.
[Pass a position to a writer](../tests/integration/object_views/access.vive)

A private position may also name an external `mutbytes` descriptor. For example, `opaque record RecordSpanMut anchored mutbytes base:word count:word width:word` stores three words and borrows its exact named byte slot. At most one such position on that descriptor may be live at procedure entry, on either ordinary return, or after construction. While the position lives, the descriptor cannot be written directly or forwarded to a mutating procedure that does not receive the position. A checked transition can consume one position and return another on the same descriptor. Distinct descriptors can each have their own position. A synchronous read-only byte call may inspect checked subranges while the position remains live. The comparator's noescape promise belongs to the granted host implementation.

Constructing a variant with `inject` checks the same exclusive descriptor ownership as constructing a record with `pack`. For `opaque variant Cursor anchored mutbytes = CursorAt pos:word`, a second injection on the same descriptor must consume or transfer the live position. A distinct descriptor can support an independent position. Paired roles require an ordinary record, including in a program supplied through `Compiler.fromFiles`. [Variant constructor proof](../Vive/Core/Check/Flow/Products/Variants.lean)

A provider can restore an incoming mutable position after lending a
window rooted in its exact descriptor. The following procedure opens
the position, lends one byte at the saved offset and restores the
position on either exit.

```vive
opaque record Position anchored mutbytes x:word
fn lend edit data:mutbytes edit pos:Position@data -> child:mutbytes@data
  with edit pos as x
    bytes.window child data x 1 ?
```

Access through `data` is suspended for the lifetime of the mutable
child. After the last use of `child`, the caller can pass `data` and
`pos` together again. Constructing a fresh mutable
position requires sole access to the descriptor.
[Window and position lifetime checks](../bench/mutable-records/check_safety.py)

The [fixed-record library](../std/record_span.vive) checks the start, positive stride and record count by division before creating a position. `record_span_row`, `record_span_u32le` and `record_compare_windows` borrow the descriptor and position for reading. A [returned row](../bench/mutable-records/README.md#read-a-row) has type `bytes@data`. `record_span_swap(data, edit span, i j)` validates both indices before writing and exchanges complete records, including padding. [Record bounds](../bench/mutable-records/Bounds.lean) · [Rejected alias and projection cases](../bench/mutable-records/check_safety.py)

### Passing a position with its byte descriptor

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

<a id="vc-006"></a>
### VC-006 - Liveness is not validity

The retained-reference model names the issuing realm, bank, generation, offset and access mode. Replacing an allocation invalidates old references; moving the same allocation preserves identity. Siblings without authority cannot gain it from copied descriptors. Arena and key models have explicit validity and exhaustion rules.

These are named model/API guarantees. Ordinary `word` is not automatically a checked reference or index witness, and the ordinary source grammar does not expose every retained-reference operation. A Surface connector must retain or establish the particular validity fact it uses.

#### Two mutable children of one buffer

A storage caller can lend one live `buffer<T>` to a checked procedure synchronously. `Vector<T>` resolves to that same buffer type. The caller spells the operation once, as in the forwarded library example.

```vive
split.call forward_siblings<T> root mid li ri first second reverse outcome -> restored restored
```

The callee MUST take exactly two leading live `mutslice<T>` formals with the same element type and retain both in their own parameters on both ordinary exits. The caller supplies the root, the cut, then the ordinary arguments in declaration order. The cut counts initialized elements. A cut greater than the live length MUST take the refusal edge before entering the callee. Otherwise the first child covers `[0, mid)` and the second covers `[mid, len)`. Either can be empty. Each child uses indices relative to its own start. [Direct caller and callback](../bench/typed-slice-loans/lexical/halves.vive) · [Forwarded caller](../bench/typed-slice-loans/lexical/forward_pair.vive)

The implicit prefix of a call uses the authored formals. A leading child may pass to a corresponding child parameter, including through a type alias. Its backing owner and bounds are private to the generated worker. Within a child worker, an ordinary target with a nonempty input list needs explicit operands. A target with zero inputs can use an omitted cut. [Implicit argument proof](../../proofs/lean/ViveProofs/CoreSyntax/Policy/Children/Implicit.lean)

In the [mutable-child example](examples/storage-mutable-child-view.vive), the buffer starts as `[7, 11, 13]`. A cut at 1 gives the callback `[7]` and `[11, 13]`. The callback reads 13 at index 1 of the right child, releases its read loans and swaps the two elements there. The caller regains `[7, 13, 11]`. Taking the last element produces 11, so the example returns `13 + 11 = 24` on success.

The standard library uses these child calls for chunk endpoints and mutable slice visitors. Endpoint widths are checked runtime words. A pair visitor receives its children in source order. An indexed clone can read one checked child while its policy edits the other. The source remains borrowed, the destination retains completed edits on refusal, and a read of the destination still excludes a mutable call on it. [Chunk endpoints](../std/slice_chunks_mut.vive) · [Clone into a mutable child](../std/slice_clone_by.vive)

A callback can lend one of its live children to a second checked callback with `split.call visit child cut ...`. The cut counts from that child's start. If the parent starts at `first` and has length `count`, a valid cut produces the adjacent ranges `[first, first + cut)` and `[first + cut, first + count)` in the original backing. A cut greater than `count` MUST refuse before the second callback starts, even when the same cut fits the root. Zero and `count` are valid. The caller regains the parent on either ordinary exit. Earlier completed edits stay committed. A nested split may lend one child while a shared view of its sibling remains live. It must refuse overlapping mutable access at check time. [Nested caller](examples/storage-nested-split.vive) · [Read across a nested sibling split](examples/storage-nested-live-view.vive) · [Checked span arithmetic](../Vive/Core/ExclusiveSliceBounds.lean)

A storage caller can lend two nonadjacent ranges of the same buffer or existing child with `ranges.call callback parent a b c d tail...`. The callee takes two leading mutable children and keeps both on either exit. Its first child denotes `[a,b)` and its second child denotes `[c,d)`, each relative to `parent`. Before entry the compiler checks `a ≤ b ≤ len(parent)`, `c ≤ d ≤ len(parent)` and either `b ≤ c` or `d ≤ a`. The callback receives its children in request order. Invalid or overlapping requests refuse before a visitor can touch either range. The library’s `slice_split_first_mut` and `slice_split_last_mut` pass the singleton endpoint first and the disjoint remainder second. An empty input refuses before the callback. Empty ranges at either edge are valid. An empty range inside a nonempty neighbor overlaps it.

Once admitted, both children use the same checked operations and sibling-loan rules as a split. The caller regains its parent on success and ordinary refusal, including any edits the visitor completed. [Whole-buffer and interior-child example](../examples/checked-range-pairs/words.vive) · [Sibling read](../examples/checked-range-pairs/borrowed-sibling.vive)

#### Editing and forwarding a mutable child

A synchronous call can lend one initialized window of a live buffer or child to a leading `mutslice<T>` parameter. For an editing parameter, `visit(edit parent[lo..hi])` lends the half-open interval. Core writes `window.call visit parent offset count tail...` with the remaining arguments and the original continuation. The adapter checks the offset against the parent length and the count against the remaining length before adding the offset to the parent's start. An empty interval at the end is valid. The callee receives the original backing and the selected absolute start and count. The caller keeps any completed edits on both ordinary exits. A live shared sibling remains usable.

For two leading children, `visit(edit parent[a..b], edit parent[c..d])` uses the `ranges.call` adapter. Both windows MUST name the same parent. They use the bounds and separation rules above. A conditional call checks both windows before choosing a handler exit. If argument preparation refuses, the caller still owns any input marked for transfer. A raw storage adapter that receives a taken input and refuses a grant before entry drops that input if the handler’s refusal mask requires it to be vacant.

The same argument can use `[offset,count]`. An invalid window refuses before callback entry. In a tested call, preparation failure takes the enclosing refusal edge with taken inputs still live. The test branches on the entered handler's outcome. As with indexed edits, the handler can return taken inputs but cannot require a fresh output on refusal. [Checked calls and refusal example](../tests/integration/source_forms/logical_calls/windows.py)

A callback may pass one child or two distinct children to a statically bound method. Each selected implementation borrows precisely the ranges named in the call and returns those children to its caller on both ordinary exits. The same child cannot fill both arguments. A method cannot acquire the backing buffer by declaring a buffer parameter in place of a child. [Checked single-child binding](examples/storage-bound-child.vive) · [Distinct siblings](../bench/slice-chunks/mutable/pair-binding.vive) · [Resident edits inside two bound chunk visits](examples/storage-chunk-resident-edit.vive)

An explicit protocol cut on `edit.call`, `split.call`, `ranges.call` or a single mutable window supplies the same grants as an ordinary call. For example, [`edit.call(write, rows, 0, @txn:left)?`](../tests/integration/source_forms/logical_calls/places.py) gives the transaction to `write`. If `write` requires it, `@txn:right` is a type error.
Grants do not occupy positions in the handler’s storage.
Write each selector without a place label.
For `proc write(@tx, edit cell:word, out?:word) ok(=,out) err(=)`,
`edit.call(write, rows, 0, .., @tx)?` forwards `out` by name.
Omit the cut to infer the grant.

A window handler can receive into a local while keeping its bounds and other
inputs read-only. In [this handler](../tests/integration/source_forms/logical_calls/windows.py),
`channel.recv(dst)?` writes to `dst` and the caller supplies `42` for `seed`.

A direct call forwarding live children can receive fresh outputs on either ordinary exit. A split, range pair or single-window grant must be able to form the refusal frame before handler entry. It cannot supply an initially vacant output on refusal.

The callback can read a child's length with `slice.len` and exchange a live replacement for one initialized element with `slice.exchange`. Success transfers the displaced value back to the replacement slot. An out-of-range exchange refuses and retains the incoming replacement. Prior exchanges, including exchanges in the other child, stay committed. The caller regains its single root on either ordinary exit. Ordinary slots follow their declared exit dispositions and carry their resulting values. A `val name:word` formal uses a private word copy, so mutating that copy leaves the caller's word intact on either exit. [Element exchange](../bench/typed-slice-loans/lexical/replace_child.vive) · [Copied word](../bench/typed-slice-loans/exclusive/value-input.vive) · [Partial refusal](examples/storage-lexical-split.vive)

A checked callback can edit an initialized resident through `edit.call handler child index state ...`. The index counts from the child's start. An index outside the child takes the refusal edge before calling the handler. The handler is an ordinary checked procedure. Its first parameter is the resident and MUST remain live on both ordinary exits. A vacant argument MUST remain vacant on refusal. If selection fails, the editor drops live inputs absent from the refusal exit in reverse parameter order without calling the handler. After dispatch the handler is responsible for those inputs. Success follows the handler's declared exit, so it can consume another input or publish a fresh result.

A grouped record input can supply the collection. For example, with
`stock.bin` an editable input and `items` an array field,
`edit.call restock stock.bin.items index ?` edits that array's indexed
resident. An out-of-range index refuses before calling `restock`.

With a `buffer<T>` root, `edit.call handler root index ...` uses an absolute index into the live prefix. A root named `with` remains an operand in `edit.call`, `split.call` and `ranges.call`. The selected item returns to the buffer on either ordinary exit. An enclosing record can supply the buffer through a field. [Indexed fields and callback results](../tests/integration/objects/storage.vive)

An [editor block](../../surface/spec/SPEC.md#edit-one-indexed-resident) yields local results on worker success and takes worker refusal on `yield fail`. If the block can also leave its enclosing function, a private variant carries the selected exit and its payload back on worker success. A yielding or bare exit that still needs a captured owner carries it in the variant if another arm consumes it. The caller matches the result after regaining its resident and puts each retained owner back in its original slot. Worker refusal and missing positions preserve captures consumed only in exit operands. This mask also retains any captured input named on the enclosing refusal.

On either exit, the child again owns the value the handler left in the selected slot. A refusal can therefore preserve changes made by that handler as well as earlier completed edits. The bounds check also applies to an empty child. A caller may retain a shared view of one checked child while editing the other. A read of the destination child or the whole backing excludes the edit. [Both exits and a child-relative bound](examples/storage-resident-edit.vive) · [Scoped slice operations](../std/slice_edit.vive) · [Resident restoration proof](../Vive/Core/ExclusiveSliceBounds.lean)

For an owned `cell<T>`, `edit.call handler box 0 ...` edits the only resident. Any other index refuses before dispatch. The item returns to the same allocation on success or refusal. On a fault the handler settles the item and the caller releases the storage. The edit acquires no storage of its own.

The same handler can edit an occupied cell of `slots<T>`. In `edit.call handler slots index state ...`, the index is absolute. A vacancy or an index outside the capacity refuses before the handler runs. The owner regains the selected item on either ordinary exit, with the handler's edits to the item and state intact. A fault unwinds the handler and the remaining owners. The [storage proof](../Vive/Core/ExclusiveSliceBounds.lean) shows that taking and restoring the item preserves the live count and changes only that cell. [Fault and cleanup example](../bench/slice-edit/exception.vive)

[Surface indexed edit arguments](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields) build a handler that forwards the selected places to an ordinary callee. A nested path builds one editor per selected container. An outer editor lends the inner store and any separately selected fields of the same item. For windows, the handler receives the captured bounds and lends the selected parts of the item to the callee or the next editor. Consecutive cuts use the same grants as a direct call. Each captured interval must fit both the field and any prefix used to grant it. The caller opens its other windows before dispatch. Each container determines how the handler gets the item and when its edits become visible. To distinguish a failed selection from callee refusal, Surface first checks the captured indices, occupancy and window bounds. Failure there follows the caller's handler before any named offers transfer. An explicit `edit.call` still uses its own refusal mask for both failures.

For a `mutview<T>` element, `edit.call` checks and reads a complete snapshot before invoking the handler. Surface also validates nested inline array selections through the typed view when testing the outcome. An invalid index or malformed representation refuses before the callback. Either ordinary exit writes the resulting fields back to the selected element, preserving its padding. An abrupt fault skips that writeback. [Example](../tests/integration/object_views/README.md)

`edit.call` can edit a resident of a fixed `array<T,N>` or an exclusive array field when `T` supports `copy` and `forget`. An index at least `N` refuses before invoking the handler. The checked worker exchanges the updated value back into the same cell. An eligible native worker lends the cell directly.

In `edit.call`, `split.call` and `ranges.call`, a named frame such as `%State` supplies its members in declaration order after the index, cut or four endpoints. Group expansion preserves the target, store, coordinates and exit labels. When `..` covers an optional scalar, Surface passes the declared default. Each file retains its own field visibility.

With `edit.call` the handler, container and index precede the handler’s remaining places. `..` fills one contiguous sequence of those places by parameter name. An explicit output can rename a result. In `edit.call replace_at holder 0 .. previous ?`, the handler edits cell zero, receives the caller’s `index` and `value`, and binds its `old` result to `previous`. A logical procedure can infer the fresh result type from a generic handler and the resident. [Editor example](../tests/integration/objects/storage.vive)

Inside the callback, `slice.view dst child` opens a shared `slice<T>` over exactly that child's initialized range. Index zero is the start of the child. An empty child produces a zero-length view. The operation uses the ordinary success and refusal edges of `slice.open`. A successful open fills `dst`. A refused open leaves it vacant. In a framed callback, `data := child[..]` binds this same view. A shorter window opens a checked range within it. `scan(child[lo..hi])` lends that range to a synchronous helper. [Child windows](../tests/integration/source_forms/logical_calls/windows.py)

The view and its derived references keep the split buffer live. A checked worker may edit, swap, reverse or split only children disjoint from that read. Access to the same child or to the whole buffer requires the read to end. At a control-flow join, an ambiguous read continues to protect the backing. Reading a child’s saved length leaves resident values untouched. A view of the hidden backing cannot be returned from the scoped callback using `slice<T>@child`. [Read the right child, then swap](examples/storage-mutable-child-view.vive) · [Write through a sibling with a live view](examples/storage-live-sibling-view.vive) · [Returned view](../bench/slice-bound-sort/rejected/escape-view.vive)

`slice.swap child i j` exchanges two complete residents of the same mutable child. Both indices count from that child's start and must be below its length. An out-of-range index refuses before either resident moves. Equal valid indices leave the child unchanged. Success preserves the backing, capacity and all residents outside the child. It also preserves the identity and disposal duty of each exchanged value. The library uses this operation to reverse a child without taking ownership of its sibling. [Swapping and reversing children](../bench/typed-slice-loans/lexical/swaps.vive) · [Reference machine proof](../Vive/Core/ExclusiveSliceBounds.lean)

An ordinary `call` inside the callback can forward one live child to a one-child procedure or the two distinct live children to a two-child procedure. The order of the two actuals determines their roles, including when a helper reverses them. An independently forwarded sibling remains live in its calling frame. Passing the same child twice, supplying the parked root again as an ordinary owner, moving a child into a local or returning it as a new value MUST refuse. A child formal cannot be a foreign procedure's entry. Authored calls retain their original module visibility, and generated exchange workers and split wrappers are private. The checked declaration query exposes the authored child roles. These rules cover synchronous storage calls. [Repeated-child refusal](../bench/typed-slice-loans/lexical/repeated_child.vive) · [Parked-root refusal](../bench/typed-slice-loans/lexical/wrong_root.vive) · [Escaping-child refusal](examples/storage-lexical-split-escape.vive) · [Reference-machine proof and its premises](../bench/typed-split/machine/README.md) · [Compiler source and conformance](../../docs/spec/results/core-lexical-split.json)

## Typed records and storage

<a id="vc-007"></a>
### VC-007 - Values compose their duties

Core storage declarations support nominal records, opaque resources, transparent type aliases, generics, initialized-prefix `buffer<T>`, sparse `slots<T>`, the scoped views in VC-005 and joined workers with whole mobile captures. Protocol instructions require their file-local library imports and declared grants. General escaping references and user-defined implicit destructors remain outside this profile.

Every declared type parameter of a transparent alias **MUST** occur
in its resolved target. Recursively expand aliases and retain nominal
types with all their arguments, including arguments absent from the
stored fields. Reject a declaration with a missing parameter even
when the alias is private, imported or unused. An operation can take
an explicit type argument. A record or variant can carry a distinct
type argument without adding a stored field.
[Surface alias examples](../../surface/spec/SPEC.md#transparent-type-aliases)

Substitution changes an alias's parameters while preserving nominal
types bound in earlier declarations. A transparent alias of `ref<R>`
retains the shared reference and the visible fields or cases of `R`.

| What the program stores | Start with |
| --- | --- |
| One value at a stable address | [Cells and arrays](#cells-and-arrays) |
| A product with owned fields or a recursive structure | [Records and recursive storage](#records-and-recursive-storage) |
| Data shared with C | [Object layout and allocation](#object-layout-and-allocation) |
| A dense prefix of live elements | [Buffer range operations](#buffer-reverse-range), [appending](#scalar-buffer-extend) and [compaction](#compacting-a-buffer) |
| Independently occupied positions | [Sparse slots](#sparse-slots) |
| Values whose cleanup depends on their concrete type | [Generic requirements](#generic-requirements) and [disposal](#disposal-and-fault-cleanup) |

For the notation used by these operations, see [typed procedure headers](#typed-procedure-headers) and the [grammar and operation table](#typed-storage-grammar-and-operations).

#### Typed procedure headers

An implicit worker generated while lowering a declaration cannot
satisfy an authored call in the same module. Printing Core source
gives the worker a fresh private name and emits its declaration.

A module cannot export a value type and a separate procedure or interface
under the same name. An inline `dynamic` declaration names its receiver
and method group together. Import qualifiers must be distinct from
declared or imported value type and interface names.

Procedure names must be unique within their defining module. Public procedure names must also be unique across the linked program. An ordinary call or byte-map mapper first resolves to a declaration in the calling module and otherwise to a public declaration. An expanded template binds a private worker to the file that supplied that target operand. This rule also covers the mapper in a byte map and the worker named by `via` in a provider or record. The other targets of a `parallel`, `fork`, `dispatch` or `taildispatch` keep their own scope, even when they use the same spelling. In a generated `bind` declaration, the method and implementation can each select a private worker. Each such operand retains its own issuing file at link time. The receiver and specialization ownership rules still use the module that owns the binding. Independent modules may reuse the same private procedure name, including for generic helpers, tables and trusted foreign leaves. Native export of a foreign leaf requires authorization for its declaring module and uses its declared C symbol. [Cross-module checks](../bench/foreign/private_names.py)

A manifest module identifies its public workers by package, module and member. Re-exporting a member preserves its identity. A public declaration from a file included only by relative path retains that file's component. Each component contributes its exact UTF-8 spelling. A file-private worker retains its defining file and name. [Public identities](../../proofs/lean/ViveProofs/Effects/Package/Names.lean) · [Private identities](../../proofs/lean/ViveProofs/Packages/Loader/Private.lean)

```vive

record Reading sensor:word samples:owner
type Vector<T> = buffer<T>

proc forward<T> in item:T output?:T ok output err -
  move item output
  return ok
end
```

A typed entry can use parentheses. Each group ends with a type.
`proc divide(n d out?:word) ok = out err =` declares three word slots.
Only `out` starts vacant. `=` keeps the live inputs on that exit, so
success also publishes `out` and refusal leaves it vacant. A retained
input can change value. Each exit name must be unique and refer to an
argument.

- `(val x y:word, low? high?:word)` passes both inputs by value and
  reserves two results. The mode and type apply to the whole group.
  As in a role header, `?` follows each vacant name. Separate groups with
  whitespace or a comma. In `(n:range<1,99>,out?:word)`, the first
  comma belongs to the type and the second starts a new group.
  In a family, each type name keeps the scope that supplied it even
  without a space after the comma. A trailing comma is optional.
  `()` is an empty entry.
- `(read x y:word, out?:word)` requires both live inputs to pass
  the same readonly check as ordinary logical inputs. Core verifies
  scalar effects on both exits, including calls. A method's installed
  implementations must declare each promised read position. Core checks
  their bodies after substitution. A helper can forward a scalar
  through `read x:T` to a promised read of an open method. Every
  receiving position must preserve the scalar. A retained read of an
  owner, record or inline array forbids changing or taking its storage and lending a
  writable view of it. A reference or slice that exposes a stored
  `destinations<T>` grants permission to reserve and fill its slots.
  Lending it requires write access to the owner. A phantom type
  argument stores no arena. Core checks forwarded positions in available
  bodies. At a concrete application of a generic helper, Core uses the
  substituted loan type. An opaque callee must declare a read or a
  private value copy.
  Borrowed inputs keep the access permissions of their view types.
- `(edit state:State)` binds a live input for updates to the
  caller's place. Native exports pass an edited scalar or inline object by
  address and require it to stay live on both exits. Unmarked
  physical places keep their existing write-back rules. Use `val`
  for a private copy. When a live slot shares a mode's name,
  attach its type as in `edit:word`.
- With `in`, each annotation applies to one slot. `in x y:word`
  starts `x` vacant and `y` live. `(x y:word)` starts both live.
  Use `in` for bare vacant places. Either form can include a frame
  state or grant between complete groups. In
  [`(edit n:word, @tx, %Message.empty)`](examples/typed-grants.vive),
  the frame starts vacant. The sending worker fills it and returns
  the updated number, the grant and the filled frame on both exits.
- Both spellings use the same `ok` and `err` clauses. The storage
  grammar uses `GROUPED-SLOTS` for the sequence of typed groups in
  parentheses. [Two byte-order results](examples/borrowed-fields.vive)

Before the first instruction or label, declare scratch slots with `locals`.
In `locals i j:word left right:owner`, the first two slots hold words and
the last two hold owners. All four start vacant. A type applies back to
the preceding untyped names on the same row. An initializer such as
`table:bytes=palette` binds only the named slot. [Division example](examples/literal-divmod.vive)

Procedure and record names declare parameters such as `<T,U>`. A `K:key` procedure bound permits structural key operations, `T:ord` permits comparison through shared references, and `T:integer` requires an integer type even when the procedure only forwards it. A call supplies its physical arguments. Written type arguments bind leading parameters in declaration order. Slot types and an interface receiver’s associated types can determine the rest. For example, `call map_merge<Sum> counts key proposal ?` fixes the policy and infers both key and value types from the map. Inference matches corresponding type constructors. Nominal types must have the same name and argument count, and every occurrence of a parameter must agree. A vacant output of type `buffer<word>` can determine `T` for a formal `buffer<T>`. A parameter absent from all formals needs an explicit argument, as in the [byte-window `read_pair<word>` call](../bench/byte-windows/native.vive). Conflicting slot types reject the inferred call. The complete tuple must satisfy the type bounds, slot occupancy, visibility and aliasing rules.

In a checked storage procedure header, `val name:word` accepts a live word. At entry, the body receives a private copy under the declared name. The body may overwrite or drop the copy. A jump back to the first source label continues with the current copy. On `return ok` and `return err`, the caller keeps the original word even when the exit list omits it. Other formals follow their declared write-back and occupancy rules on each exit.

A literal or a repeated actual still requires every receiving position that uses it to satisfy scalar-input admission. Vacant inputs and foreign declarations cannot use the marker. Other admitted
types require their existing checked copy permission; a noncopyable byte view
or owner cannot acquire that permission from `val`. This is the existing copy
contract, not a new type restriction or an implicit duplication of custody. [Mixed calls, loop and generic examples](../bench/scalar-inputs/value-bindings.vive)

The separate final `?` token propagates an ordinary refusal under [VC-003](#vc-003); it is distinct from the `?` inside a vacant slot declaration such as `result?:word`. For example, a failed read below returns with `value` vacant and `src` retained. A successful read continues to `return ok`.

```vive
proc read_header in src:bytes value?:word ok = value err =
  bytes.read value src 0 u32be ?
  return ok
end
```

Use an explicit failure label when a refusal needs cleanup, recovery or another result. The [executable propagation fixture](../tests/integration/source_forms/README.md) covers retained and consumed owners, rejected exits and fault unwinding.

#### Records and recursive storage

[Surface constructor ranges](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields) lower to the same explicit field operands of `pack` or `inject`. A qualified variant case selects the same tag for `inject` as a bare case with a declared destination. For a generic record or variant, Surface supplies the same specialized slot type whether the arguments came from the constructor, the destination or the fields. Numeric literals take the inferred field type. Core checks every operand against its specialized field. For a fixed array, Surface `[a, b]` and `.(a, b)` lower to the same ordered `pack` of the two elements. If the bracket list supplies the type, the Core slot still declares the element type and length. A matching shared argument or slice initializer packs the list into a local array and uses the ordinary loan of that slot. When every arm of a choice is a list of the same length, the selected arm publishes to one shared array slot before lending it. A local `bytes[]` list, with a declared or inferred type, lowers to `slice.table` with a borrowed descriptor for each row.

Surface groups of edited or moved places expand to separate ordered inputs.
A [receiver call](../../surface/spec/SPEC.md#methods-and-associated-types)
lowers to the selected procedure with the receiver as its first input.
Core checks the same argument modes, loan origins and exit obligations
as for an ordinary call. The storage instruction `buffer.init(data, n)?`
retains both operands even if a local is named `buffer`.
Surface can initialize a typed place, constructor fields or fresh
`val` and `take` inputs with `..0`. Each fresh input has its own slot.
If a later input refuses before the call, the caller drops staged owners.
Plain values expand to scalar constants, `pack` and
`array.fill`. For elements that require individual construction, a
local `array<array<T,n>,prefix>` owns the initialized elements.
`array.begin cur` starts empty and `array.open cur rows` moves a full
array into the prefix. `prefix.put cur item` appends by move if space
remains. `prefix.take cur item` moves the last element out if present.
`prefix.exchange cur index item` swaps an initialized element with the
item. `array.close rows cur` moves a full prefix into the array.
Each checked operation retains its operands on refusal. Dropping the
prefix disposes its initialized elements. This lets a constructor
publish a complete array and an editor restore the modified element
on either return edge.

An empty buffer or slot store uses its checked `init`
operation with zero capacity. A private Surface product can grant an
empty value through `derive zero`. A variant with this permission
injects its first case. Named integer overrides in `derive zero` apply
to that case, and each remaining field takes its own typed empty value.
A trusted region edit that faults restores the same first case and overrides.
Where a representation is hidden
or requires special initializers, the fill calls a checked procedure
from its declaring module. A constructor stages unnamed owned
fields and drops them in reverse order on a later propagated refusal.
Named moves stay in their source slots until `pack` or `inject`.
The same domain, ownership and borrow rules apply to the expanded operations.

Start top-level declarations in column 1. Blank lines and indented comments are allowed. A record or resource header with no fields may introduce an indented block. Keep layout and origin modifiers on the header. Each field line must contain one or more complete typed groups. Put the `derive` clause on the header or on the last line of the block. The next unindented declaration ends the block. A declaration keyword at the start of a field line must carry its own type, as in `record:word`. Field order, permissions and layout are the same as if the lines appeared in order on one header.

`repr C` fixes a record's object layout. Copy and forget are independent
permissions. To request both for a C product, write
`pub record Point repr C x y:word derive copy forget`.
The checker verifies each requested permission on every field. Emitted type,
static table and code family declarations preserve public visibility.
Type headers also retain field defaults and any `derive zero` initializers. A physical call such as `call ..0<Counter> out ?`
resolves the type, including aliases and generic arguments, to its
declared empty constructor. The outer name selects a declared grant or
alias. In `call ..0<Box<Member,T>> out ?`, if `Member` aliases the record
`T` and the caller has a parameter `T`, the first argument names the
record and the second names the parameter. To keep an argument fixed at
`u8`, write `u8` or use an unshadowed alias. Without the grant the call is
rejected.
The checked worker is internal to the declaration.

Use `packed` to define a named layout on borrowed bytes and `pub packed`
to publish it. The reader binds its fields to a byte-view schema. The
declaration takes no product permissions. A transparent `type` alias can
name the resulting view.

In a line-oriented storage product, consecutive field names may share the type on the last name. For example, `record Cursor repr C start count:word tag:u8 derive copy forget` declares two word fields followed by one byte. Each field keeps its position, layout and permissions. Each group reaches Core with a typed final field. Surface resolves an omitted type from `places: T` and expands a group such as `..Channels:u8` in collection order. A name in backticks can share the final type and appear in a child selection. All names must be distinct across the product after removing the backticks.

A child field can expose the names of selected members. In `bounds(start limit):Span`, both `start` and `limit` must be fields of `Span`, and neither may name another field or selection of the parent. A lone `*` in `bounds(*):Span` selects directly stored fields readable at the parent declaration, in declaration order. It excludes projections declared by `Span`. Uniqueness applies to these selected names, and access still requires permission at the use site. A read grant on an opaque parent's stored child does not export the parent's selections. Storage and construction use the single `bounds` field. A Surface access to `page.limit` resolves to the same checked path as `page.bounds.limit`.

A leading `read` or `order` applies to every name in the group. For example, `read a b:word c:u8` marks only `a` and `b` as readable. Existing restrictions on origins and field types apply to each expanded field. At the start of a group, write a field named `read`, `order`, `repr`, `align`, `allocator`, `anchored`, `paired` or `vtable` with its type, as in `read:word`. After the first bare field name, those words name fields until the type ends the group. In `x read paired y:word`, all four names denote ordinary fields. The bare word `derive` always introduces permissions. Write `derive:word` for a field with that name. [Variant payloads](#vc-003) share types within each case. Vtable members require a type for each argument.

The by-value type graph must be acyclic. Products and alternatives
can nest. For example, `Result<Result<A,E>,F>` uses two instances of
the [standard variant](../std/result.vive). The selected case
determines which fields are initialized. A native caller must use the
tag to select the active fields. An [adapter](../../surface/tests/fixtures/match_results.vive)
can explicitly fill unused scalar outputs when it encodes a case.

A product with an owning field owns the entire product. A field keeps
its nominal type and the defining module’s disposal authority even
when the product is declared in a different module. Cleanup releases
the active owning fields in reverse declaration order. A public
signature does not authorize native owner transport.

For an owning record, `pack` consumes the supplied fields and `unpack` transfers each live field. A return transfers the complete product. Scalar metadata is copied without acquiring a second owner. [Nested products](../../surface/spec/SPEC.md#s-record-012)

Surface [field locals](../../surface/SYNTAX.md#build-a-record-that-owns-several-collections)
produce one ordinary vacant Core place per declared field.
The subsequent `pack` consumes those places under the usual ownership rules.

A record or variant can declare `derive copy forget`, or either use separately. The checker derives the requested permission from its fields or all case payloads. A generic declaration inherits conditions only on the parameters its representation uses. `dup dest src` requires copying. If `dest:T` and `src:ref<T>`, it copies the referenced value. Dotted operands follow the same type and visibility rules. Overwriting an occupied place, `clear`, and leaving a local in scope on an ordinary exit require permission to forget its contents. Explicit disposal, mandatory settlement and permission to cross a worker boundary have their own rules. A nominal wrapper around a word can grant the same uses as a word. A resource with the same bits still requires settlement.

A `resource` reserves construction and settlement for its defining module.
For example, `pub resource Ticket id:word` lets importers name a ticket and
transfer it. They cannot pack or unpack it. The public declaration reports
`constructible: false` and exposes no readable fields in this example.
Inside the module the declaration exposes the layout and permits both
operations. [Resource header cases](../tests/integration/private_resource_headers/ADOPTION.json)

Nominal type equality includes every ordered type argument, recursively through records, buffers, slots and references, even when an argument has no stored field. `Ty.beq_iff` connects the checked equality test to complete type equality. Given the resolver's actual-slot list correspondence, `checkCallArgs_named` proves that an admitted named argument has the complete declared type and its actual slot occurs exactly once. This concerns type identity and argument admission, not foreign-provider behavior or general protocol completion. The pending-read library uses distinct `ReadJob<ActiveRead>` and `ReadJob<CancelRequested>` types with the same one-word representation; structural System frames retain the separate limits in VC-011.

A record can own descendants of its own type. For example, `Node<T>` can store `children:slots<Node<T>>`. An initialized buffer, sparse slots or a compaction cursor stores a fixed-size descriptor. The size of that descriptor is independent of the element type. A user-defined record around such storage has the same property for any parameter it stores only behind a descriptor. Storing a record inline still requires the complete size of its inline fields. A cycle requiring its own size is rejected.

The reachable field types must also have finitely many specializations. Recursive declarations can forward or permute their parameters or choose a concrete type. A parameter that returns to itself under a new type constructor on each trip around a cycle is rejected. Removing a child from an occupied slot transfers its existing ownership. A refused take preserves the parent, and dropping a disposable parent releases each remaining live descendant with its ordinary field and element disposal rules. A resource in any reachable field retains its explicit settlement duty. [Stored child example](examples/recursive-stored-record.vive) · [Expanding type rejection](examples/recursive-expanding-record.vive)

Native disposal visits live elements of recursive stores in their ordinary reverse order. The generated traversal allocates no memory and uses stack space bounded by the concrete type layout, independently of the number of live descendants. A registered host destructor receives its original element address. [Iterative construction and disposal](../bench/owned-vector/recursive.vive)

#### Cells and arrays

In a Surface frame call, `invoke keep<u8[4]>(row)?` supplies the same Core
type argument as `invoke keep<array<u8,4>>(row)?`. The usual element,
length and loan rules apply to either spelling.

`cell<T>` owns exactly one initialized value at a stable address. In Surface, `cell.new(dst, item)?` can introduce `dst:cell<T>` from `item:T`. The Core instruction `cell.new dst item ?` allocates storage and moves the item into it. Allocation refusal leaves the item live and the destination vacant. `cell.borrow view src ?` lends a shared reference rooted in the cell or its incoming shared reference. `cell.take src dst` consumes the cell, moves out its value and frees the storage. A live loan prevents taking or dropping the cell. A cell cannot be copied or forgotten. Disposal and worker transfer require the corresponding permission on `T`.

`cell.borrow view src index ?` accepts only index zero. `buffer.from_cell dst src` transfers the allocation to a buffer of length and capacity one. `cell.from_buffer dst src ?` transfers a buffer with exactly that length and capacity into a cell. On refusal the buffer remains live and the destination vacant. On success each conversion consumes its source and keeps the address, the item and the allocator. The source must have no outstanding loans. A buffer can subsequently grow, which may move its storage.

`array<T,N>` holds a positive constant number of initialized elements inline. Pack and unpack transfer the elements in order. An array can lend one element or a bounded slice, exchange a resident with another live place, or fill every position by copying one value. Indexing an array, buffer or slice reads a copy. Assignment through exclusive access requires permission to forget the displaced resident. Copying, forgetting, disposing and transferring an array to a worker each require the corresponding permission on its elements.

The array operations include `array.get`, `array.exchange` and `array.fill dst value`. An exchange leaves the index unchanged unless it is itself the exchanged scalar place. Write `view.open dst data offset count ?`, `view.read result view index ?` and `view.write view index value ?`. `view.len` gives the element count. C view inputs take typed pointers and element counts. Rust value bindings borrow shared or mutable slices.

A loan from a copied inline array uses that copy’s backing address. After `dup copy cell` and `slice.open view copy 0 1 ?`, an exchange into `cell` can update its value while a read through `view` observes the earlier array. The same rule applies to an element reference. [Loan-source preservation](../../proofs/lean/ViveProofs/Typing/Allocation.lean) · [Reference and native regression](../tests/integration/objects/packets.vive)

For a resident array or buffer of `u8`, `view.open` can open a byte window directly. On a `compact<u8>` cursor, a shared window starts relative to the unread suffix. An implicit element loan has the access mode of the destination. Normal element admission and lifetime checks apply. The offset and count address the original octets. A shared loan cannot back a mutable window.

`view.project dst src index fields... ?` borrows a checked projection of one typed view element. The field path may be empty, or identify a nested field. An inline array field supplies a view of its elements. A single field supplies a one-element view. For example, `view.project entries rows i entries ?` opens the array and `view.project stamp entries j stamp ?` opens one field at its own index zero. Opening checks the index and the complete source element, including restricted siblings. The loan is anchored to the original backing. A mutable child requires a mutable source. The projection borrows its region in place and needs no copy permission. [Source examples](../tests/integration/object_views/access.vive) · [Typing, containment and access](../Vive/Core/Typing/Projection.lean)

[An array window in Surface](../../surface/spec/SPEC.md#open-records-and-borrow-their-fields)
uses this projection for each subscript in `rows[i].data[..]`.

Two projections of one live typed descriptor may coexist. If either
is exclusive, their byte intervals within a single element MUST be
disjoint. Each interval includes the entire selected array or field.
The indices need not match. If a loan has lost its precise field
origin, it reserves the whole lender. Ordinary reads of a parent with
a live exclusive loan remain forbidden.
In `rows[i].data[first,count]`, the final window narrows the projected descriptor.

A live `mutview<T>` can lend a shared `view<T>` of the same element type to a call. A fresh destination requires the exact result type. `view.project` can also expose the selected field as `bytes` or `mutbytes` in native object order. The selected object, including nested arrays and records, must have zero padding and admit every bit pattern. The source element is checked in full, including restricted siblings. A mutable byte loan requires a mutable source and retains the original parent.

#### Object layout and allocation

`repr C` on a public product fixes C object layout in declaration order. Optional `align N` requests a power-of-two minimum alignment. Public C products contain fixed scalars, inline arrays and other C products. The generated header checks the product’s size and alignment and each field’s offset at compile time. C11 and C++ use the same assertions, including in builds with `NDEBUG`. A buffer or sparse store retains resident alignment through growth. A [Box](../std/box.vive) wraps a cell and keeps its value at a stable address across descriptor moves. [Objects and alignment](../tests/integration/objects/README.md)

**Native disposal.** A private, unscoped record with one or more
`word` fields can name `dispose c symbol` after its layout options.
It cannot derive copy, forget or share. On disposal the host receives
every word in field order as a `uint64_t` argument and returns `void`.
Moving the token or relocating its enclosing store preserves custody.
Editing a field in place keeps the token live for fault cleanup. Its
disposer receives the current words. Explicitly unpacking the token
in the declaring module takes custody of the fields and
suppresses the call for that token. An explicit `resource` still
needs its own terminal operation.

In a native package, `dispose via worker` names a concrete procedure
visible where the worker operand was written. It takes one unbranded input word per
field in declaration order, has no protocol capabilities and returns no
values. The package links a private entry for every reachable worker,
including workers selected by nested records. Cleanup discards its status.
The worker must settle the obligation on either exit. If it requires
default floating-point controls, implicit cleanup supplies them. Otherwise
it starts with the caller’s controls. Both exits restore those controls
and retain accrued exception flags. Explicit calls keep the worker’s
entry requirements. The host grants any native providers it reaches.

For `dispose c`, the host grants the defining module for each reachable
instance, even inside another product. A phantom type argument by itself needs no
disposer. The trusted module and provider must maintain the ownership
represented by the words. The provider must preserve the floating-point
environment and complete without refusal, reentry into the same storage
or unwinding. Worker use requires a safe concurrent provider.

An optional `clobbers_fp` after `dispose` allows a C provider or a
Vive worker to change floating-point controls. The rule applies to the
whole dropped value, including the owned contents of records and stores.
Releases within it run in order and can observe changes from earlier
releases. A caller that requires deterministic controls restores them
after the drop, including during fault cleanup. Other callers can
observe the changes. A worker that itself requires deterministic
arithmetic still receives default controls and restores its caller's
controls. A callback borrowing controls with `noescape ambient` cannot
release such storage. Merely borrowing it incurs no disposal effect.
All other disposal and provider obligations remain.

Reference consumes the logical token without executing the host release.
[Host owner example](../design/packages.md#retain-a-host-owner)

**Allocation policy.** A product may name `allocator c pool_alloc pool_free` after its representation and alignment. The two distinct symbols must be valid C identifiers. Each instance selects this pair when it is the direct resident of a buffer, sparse store or compactor, including the cell in a box. Inline containment propagates alignment independently of allocation policy. Erased descriptors, compiled workers and a C state retained across calls carry the resident's allocation and release policy.

The provider supplies `void *pool_alloc(size_t bytes, size_t alignment)` and `void pool_free(void *data)`. Allocation returns fresh aligned memory or null. The requested size can include sparse membership bytes and need not be a multiple of the alignment. After relocation or disposal of initialized residents, release receives the original non-null pointer. Failed resize preserves occupancy, values and capacity. The provider must preserve the floating environment, return without unwinding and support concurrent use by workers. The declaring module's grant follows reachable storage across package boundaries. Reference uses its own logical allocator. [Allocation examples](../tests/integration/allocators/README.md)

With the ordinary C allocator, `VIVE_PAYLOAD_ALIGNMENT` requests a host-supported power-of-two alignment for fresh whole buffers and word owners, including zero-filled allocations. If the requested alignment exceeds ordinary alignment and the payload size is divisible by it, allocation uses `aligned_alloc`. Other sizes use ordinary allocation at their exact byte count. A resize can move the allocation and lose the extra alignment. Use a record layout with `align` for an enduring alignment requirement. [Allocator configuration](../tests/integration/allocators/README.md#align-a-fresh-payload)

A generic type parameter in an object field, typed view or scoped callback argument must satisfy `cObject`. Substitution carries the requirement through fields and calls. An unused type parameter and the opaque callback context impose no object requirement. A closed instance cannot use a private product, owner or borrowed descriptor as an object resident.

**Object views.** `view<T>` and `mutview<T>` borrow a region with T's object layout. Opening checks a starting position, an element count and, on a nonempty view, alignment of the resulting address. At a public C entry, an element of type `u8` has size and alignment one, so the host checks the same byte range as it does for raw bytes. A mutable view suspends parent access. Reading checks the index and the validity of restricted integers and booleans, including in nested fields. Writing preserves padding. Native accesses copy object bytes through typed temporaries and use native byte order. Reference models aligned bases and little-endian storage. [Object views and native callers](../tests/integration/object_views/README.md)

For a known type `T`, `type.size dst T` assigns the inline size in
bytes to a word. `type.align dst T` assigns its alignment in bytes.
The grammar's `LAYOUT-TYPE` accepts a `TYPE-ARG` or a protected type
name. For example, ``type.size dst `else` `` queries the record or
alias named `else` in the declaration's module. The protected name
cannot introduce a refusal edge. The paired grammar also reads a Surface
`place-type` in that slot, including qualified names and fixed array
counts. For example,
`type.size dst u16[(2 + 1) * 2]` assigns 12. Spaces inside balanced
square and angle brackets stay with the type. The checker computes the constant
again for each concrete type argument. Only the result occupies a
frame slot. A layout query grants no access to fields or bytes.

The numeric queries use the same `dst T` operands and produce a word.
A known layout property in Surface keeps this word type. For inferred
calls, Surface preserves the applied type of `T.min`, `T.max`, `F.inf`
and `F.nan`. If `T` has integer storage parameter `I`, the `int.set`
operand is `I.min` or `I.max`.
For a fixed-width integer or float, `type.bit_width` gives the bit
count, `type.bit_mask` sets all bits of that width and `type.msb_mask`
sets only the highest bit. A widthless nominal interval admits none
of these queries. `type.is_signed` gives 1 for a signed integer
representation and 0 for an unsigned one. For an IEEE float,
`type.fraction_bits` and `type.exponent_bits` give the two field
lengths and `type.exponent_bias` gives the bias. The lexical type
determines the requirement even in a procedure with no inputs.

For `type.all_bits_valid dst T`, `T` must have a C object representation.
The word is 1 if every bit pattern of every scalar field is valid and
0 otherwise. Arrays use their element type. Products include all
nested fields. A boolean or a restricted integer makes the answer 0.
Padding has no effect on the answer. A generic use infers `cObject` for
parameters stored in the object, including through a call.

For size and alignment, the 64-bit native profile supports scalars, fixed arrays, ordinary records
(including private and mobile records), borrowed descriptors, buffers and
sparse slots. Products
use their declared field order and alignment. Padding at the end of each
element counts toward an array's size. An empty record occupies at least
one byte. A `buffer<T>` descriptor contains a data pointer, length and
capacity. A `slots<T>` descriptor also has an occupancy pointer. The
element layout is separate. A `ref<T>` occupies one pointer (8 bytes).
A `span`, `bytes`, `mutbytes`, `slice<T>`, `view<T>` or `mutview<T>`
contains a pointer and a length (16 bytes). All these borrowed
descriptors have 8-byte alignment. The queried type must be valid in a
slot, so a typed object view still requires a C-representable element.
Opaque handles, variants and resources have no layout query. A result
too large for a word is a compile-time error. [Checked example](../tests/integration/objects/README.md#measure-storage-without-creating-it)

For a place `rows` of type `view<T>` or `mutview<T>`, `read.place width rows stride` sets the word `width` to the size of one object of type `T` in bytes, including padding. The same instruction yields 1 for `bytes` and `mutbytes`, or the encoded field width in bytes for a packed byte view. Core resolves the size after type substitution. The size must fit a word. This operation reads no storage and also works on a vacant place.

In `view.open child parent start count ?`, `start` is measured in units
of the parent. `count` is measured in elements of the typed side.

| Parent | Child | Range and result |
| --- | --- | --- |
| Bytes | Typed view of `T` | `count` elements at byte offset `start` |
| Typed view of `T` | Typed view of `T` | `count` elements starting at index `start` |
| Typed view of `T` | Bytes | `count * sizeof<T>()` native bytes starting at element `start` |

A byte child requires every bit pattern of `T` to be valid and no padding
anywhere in `T`. For generic `T`, the checker propagates
[`bytePlain(T)`](../design/checked-declarations.md#resolve-generic-requirements-and-returned-loans)
through calls and checks the whole substituted type.
`view.int_bytes child parent start count ?` accepts only a typed parent
and a byte child. It adds the `integer(T)` requirement of slice equality
to `bytePlain(T)` and uses the same range and access rules as `view.open`.
The range and the resulting byte count must fit. A
buffer, inline array or scalar slice may supply the same typed element
loan it would supply to a call. A mutable child requires an exclusive
parent. A shared child may use either parent. An empty range can start
at the end. `slice.open` also accepts a `slice<T>` parent and uses its
element positions. [Subrange example](../tests/integration/object_views/README.md)

A checked storage procedure can export live words and shared byte views to Rust. It can return named word results and use internal floating locals without exposing floating formals. The host keeps ownership of the bytes for the call. [Borrowed field example](examples/borrowed-fields.vive)

#### Generic requirements

Core infers generic requirements from reachable operations and author-declared bounds. `ref.hash` on `ref<T>` requires `key(T)`. A comparison through shared references requires `ord(T)`. For a record with a declared ordering projection, only the selected fields contribute ordering requirements.

An explicit drop contributes an unconditional disposal duty. An ordinary error exit follows its declared frame. A fault unwinds the live caller slots that were kept across the call. When an open callback determines whether that fault can occur, the disposal duty carries the callee and its type arguments through every forwarding call. A non-faulting selection discharges the duty. An ordinary specialization with no reachable faulting choice contributes no fault-only disposal requirement through forwarding. A faulting selection requires a disposer for each retained resident. An external query can report a visible condition in the optional `ifFault` field of `dispose`. [Expected declaration JSON](../bench/static-methods/conditional-duties.json)

Worker transfer and incoming joined reads contribute mobility and shared-element requirements respectively. Calling an abstract method requires a binding for its concrete type tuple.

A recursive call can reach a different tuple. Suppose `rotate<P,A,B>`
calls `pick<P,A,B>` and recurses as `rotate<P,B,A>`. A binding for
`pick<Plain,word,u8>` alone does not cover `pick<Plain,u8,word>`.
The declaration can report the direct binding and a `selectedCall`
on `rotate` instead of listing every ordering. Check the implementations
reached from the actual arguments, including any exact overrides.

An ordinary call substitutes its actual types into the callee's requirements. Recursion propagates requirements seeded by a use, so a cycle that only forwards an argument leaves that argument unconstrained. Explicit `:key` and `:ord` bounds also apply when the body leaves the parameter unused. A declaration query exposes the residual requirements. A fixed nominal receiver contributes its implementation’s duties through ordinary forwarding calls. If an exact override could still win, the query names an application to check once its types are concrete. An external query names the public caller when the choice is private. A query inside the defining module can name the private method. Core checks the concrete body selected for that tuple and enforces the author's declared bounds. All binding selection happens before native emission. [Checked declaration interface](../design/checked-declarations.md)

#### Static procedure bindings

A library can export a generic procedure signature with `pub method` or keep it local with `method`. Its first type parameter selects a nominal policy. In that nominal’s defining module, `bind` can associate a complete tuple of concrete type arguments with an ordinary concrete procedure. The procedure is resolved in that module’s lexical scope, so its author may keep it private. Different modules can use the same private procedure name for their own policies.

```vive
pub method compare_by<P,T>(policy:&P previous item:&T order?:Ordering) ok = order err =
bind compare_by<Ascending,word> rank
```

Here `previous` and `item` share the type `&T`. The `order` slot starts vacant and holds an `Ordering` on success.

When inferring a method call, a type parameter cannot select the
implementation of a nominal receiver with the same name. A known
nominal keeps its implementation inside a generic worker.

A nominal receiver can also supply one implementation for all remaining type arguments. For example, `bind compare_by<Ascending,_> rank_by_value` forwards the element type to `rank_by_value<T>`. The first argument must be a fully specified nominal type. Every following position is `_`, and the implementation declares one parameter for each in order. An exact tuple takes precedence regardless of declaration order. A second receiver binding for the same nominal type is an error.

At a reached call, the forwarded types must satisfy the selected implementation’s declared bounds and its inferred requirements. This includes the duty to settle a live local when returning. An exact implementation can settle a resource that the receiver’s generic implementation would implicitly discard. Calls through generic helpers and separately compiled packages follow the same rule. Recursive calls must have finitely many instances. Matching the complete receiver fixes its parameters for that edge. A parameter that can still grow around a cycle is rejected. [Resource settlement](../bench/static-methods/receiver.vive) · [Finite receiver](../bench/static-methods/finite-receiver.vive) · [Unbounded free argument](../bench/static-methods/unbounded-receiver.vive)

The implementation must match the substituted argument types, entry occupancy, occupancy on both ordinary exits, by-value inputs and returned borrow origins. Formal names may differ. Binding the same method and type tuple twice is an error. A generic caller can leave the implementation open. Every reachable call from a concrete procedure must resolve, including through a generic helper. Normal `call` inference selects the tuple from the arguments whenever it can. Native code calls the selected procedure directly. Reference evaluation selects the same implementation. Resource and worker checks follow the concrete target’s effects, including through generic calls.

`pub policy proc` gives a statically selected operation an ordinary default body. The owner of a nominal policy can bind an exact implementation with the same argument and outcome types. A primitive receiver can be bound in the method's defining module. Finite specialization resolves the selected call. The standard hash policy uses independent hash and equality operations bound to the same receiver. Equal keys must produce the same digest.

An ordinary generic procedure can also use `bind`. Only its defining module may supply a specialization, and the concrete implementation must belong to that module. The complete tuple may contain built-in types. For example, `bind score<word> word_score` selects `word_score` when `score<K>` is instantiated with `word`. The tuple may use the same array and loan notation as frame slots. For example, `bind score<u8[1]> first` selects `first` for a one-element byte array without a type alias. Every other permitted tuple executes the generic body. The same signature, ownership and duplicate-binding rules apply. The declaration query presents the ordinary generic signature to callers. The implementation may produce different values or refuse on different inputs. The library author is responsible for behavioral promises such as sort stability. [Library and client](../bench/static-methods/default_client.vive)

A method may declare one or two leading live `mutslice<T>` formals. Its concrete implementation MUST declare the corresponding mutable children and preserve them on both ordinary exits. A valid binding can call other checked child procedures and use child-relative edits. Calls through different nominal policies may select private procedures with the same name in different modules. The declaration query reports the authored child types and the concrete policy tuples. [Range visitor](../std/slice_visit_mut.vive) · [Chunk pair visitor](../std/slice_chunks_mut.vive) · [Two private implementations](examples/storage-bound-child.vive)

A declaration query reports exact tuples in `methodBindings`. A method with receiver bindings also reports `methodReceiverBindings`, with each receiver type and its `keyParams` and `orderParams` in the method’s public parameter names. The binding grants callers access to the method while the implementation keeps its declared visibility. The library’s [slice ordering operation](../std/slice_order_by.vive) uses this facility to compare borrowed residents with a caller-owned policy. A successful comparator returns the [Ordering](../std/ordering.vive) type defined in the standard library. Its only values are less, equal and greater. Use `order_refs` for structural order, `order_words` for unsigned words, or the three named constructors. `order_code` consumes the result and returns 0, 1 or 2 respectively. External modules cannot pack an arbitrary word into an Ordering. A comparator’s ordinary refusal leaves the sorted-result slot vacant.

#### Literal and repeated scalar arguments

Typed word operands accept decimal or `0x`/`0X` hexadecimal literals below `2^64`. Hexadecimal literals require at least one digit and do not permit underscores. This does not extend the separate ordinary System operand or exit grammar.

A typed call may pass such a word literal to a live, certified read-only `word` parameter. A live scalar slot may fill multiple parameters when every receiving position is certified read-only. This applies alongside byte-window arguments and introduces no floating literal or implicit conversion. Outputs, owners, spans and typed references keep their existing rules.

When a Surface result call saves a scalar value and grants an edit of
the same place, the two inputs occupy distinct physical slots.

While a scalar is lent, it may also fill a declared read-only or `val` input.
The physical input must be live on entry, success and refusal. Core checks
that the callee and its helpers preserve it. A `val` binding edits a private
copy. The loan still prevents replacing the scalar or passing it for edit
or transfer. See the [logical call tests](../tests/integration/source_forms/logical_calls/arguments.py).

A formal of type `T` with bound `integer` or `float` has scalar
storage at every permitted type. The checker can certify that a
generic body preserves such a formal, including reads forwarded
to other procedures. A call that repeats a scalar still requires
that certificate for every receiving position.

A call can also supply a scalar for an unbounded type parameter.
When the abstract graph cannot certify a required read, Core checks
the selected instance and the formals reached through its helpers.
For example, `call keep<word> n n ?` inside a generic library can
qualify before any caller instantiates the enclosing procedure.
This also covers exact method bindings. In `call route<Policy,T> n n ?`,
a binding for `Policy,_` can establish the read while `T` is open if no
exact override can take precedence. A worker that may overwrite an input
still needs a distinct writable place.

An open tuple can fix every slot and every forwarded call. For example,
suppose `keep<T,A,B>` preserves both inputs of type `T` except at
`<word,i16,u32>`. In `call keep<word,V,V> n n ?`, the inputs are words
and no substitution for `V` selects the writer. Core can certify the
read without another caller. With independent parameters `V,W`, that
writer can win, so the same repeated input is refused.

The scalar check also covers calls in unreachable labeled blocks. If
a protected input passes through such a call, Core can check its
selected instance without a reachable caller of the same instance.
A cycle that grows a type parameter through an unreachable call cannot
supply a new instance for that read. Executable specialization still
follows reachable calls.

For example, `call quotient value value out ?` reads `value` twice and writes the distinct `out` slot. `call quotient 0xffffffffffffffff value out ?` initializes a private word at entry. All occurrences of the same literal share that private word. Branches to the original first label skip its initialization. The result and refusal edges keep the callee's declared behavior. [Executable examples](../bench/scalar-inputs/inputs.vive)

The checker inspects the resolved Vive callee and every formal reached by forwarding a selected scalar. Joined dispatch chooses whether the workers start. It preserves every caller slot at that step. The checker follows both worker calls separately, so a worker that writes a selected scalar prevents that position from qualifying as read-only. Each receiving formal in an ordinary Vive body must be a live scalar. Every checked instruction must preserve its value and occupancy on both ordinary returns; a selected formal cannot occupy a byte-window descriptor position. Mutually recursive helpers may qualify when the complete reached set satisfies these conditions. Moving, dropping or writing the selected scalar, including a write that restores its initial value, prevents certification.

At a trusted C leaf, each occurrence of a repeated scalar must cross by
value and remain live on both ordinary exits. A word literal also requires
a `word` formal. An edited or consumed input needs a distinct caller slot.
This rule applies to direct calls and checked forwarding paths. Every
intervening Vive body still needs its preservation check. The leaf needs
its own declaring-module grant under [VC-013](#vc-013).
[Word and floating-point examples](../bench/scalar-inputs/foreign.vive)

Creating a shared reference with `ref.local` or `ref.field` writes only its destination slot. A scalar input can therefore lend its value to a helper and remain read-only. The ordinary loan rules still apply. Reading with `ref.word` also writes only the destination. For structural keys, `value.eq` preserves both operands on either outcome. `value.hash` and `value.cmp` write only the destination. Writing to a caller’s input place requires `edit`. Borrowed `ref.eq` and `ref.cmp` conservatively include both operands and the result in their write footprint. Unrelated scalar inputs qualify when the complete checked forwarding closure preserves their slots on both ordinary exits. This grants no repeated-reference argument or foreign purity. The [logical callers](../tests/integration/source_forms/logical_calls/arguments.py) and [borrowed-read fixture](../bench/scalar-inputs/borrowed.vive) admit repeated and literal inputs. The [refusal-edge write control](examples/scalar-borrowed-write-refusal.vive) rejects a write to the selected scalar on the refusal edge.

A private worker needs an address for each input it or a callee borrows.
A literal or repeated read-only argument can supply a temporary slot.
When a Vive worker receives a shared scalar reference, it can take other
retained scalars by value if neither it nor a callee borrows them.
The public host signature stays the same.
[Input placement](../bench/scalar-inputs/README.md)

The checked footprint of `pack` and `unpack` includes the record slot and every field slot. A literal or repeated scalar input outside that footprint can remain certified across those operations and their checked forwarding closure. Moving or writing the selected scalar still prevents certification. Record movement grants no repeated-reference admission or whole-procedure purity. The [record-input fixture](../bench/scalar-inputs/inputs.vive) and [writeback controls](../bench/scalar-inputs/check.py) exercise this admission boundary.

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

Byte loads can replace only their successful destination, and byte stores change byte memory without replacing slots. Scalar indices/values may therefore qualify alongside byte windows without claiming purity or unchanged byte memory. The [scalar-forwarding proof](../Vive/Core/ScalarForwarding.lean), `ScalarInputs.preserves_slot`, preserves the selected slot's complete value and occupancy along actual checked reference histories, including either ordinary call return. It neither proves termination of recursive calls nor supplies a restored caller successor after a fault. Native rendering and host/provider obligations remain separate.

#### Field snapshots and staged results

A live record or a shared reference to it can supply a `word` field. For example, `set dst row.header.size` reads the current size. With `read row:Row`, calls and arithmetic such as `add dst row.header.size 1` read the field without unpacking `row`. A write or `clear` of the field requires access to the original place. Every field on the path must be readable from the caller's module. The checker applies the usual ownership and shared-borrow rules, and the temporary references end at the read. [Native cases](../tests/integration/source_forms/logical_calls/arguments.py)

An auxiliary stack belongs to a particular slot. Saving to or restoring from the stack of an owning input requires write access to that input, including through forwarded calls. You can `save stack row.header.size` through a shared record. Both `save row.header.size value` and `restore dst row.header.size` require writable access to the field.

Storage queries borrow their source. For example, `buffer.len n row.data` and `buffer.borrow r row.data i ?` can read an initialized buffer in a read-only record. The buffer stays in place, and `r` keeps it borrowed until last use. Array and cursor lengths, buffer capacity, `cell.borrow` and `span.open` can use a shared field the same way. On a shared owner field, `owner.len` and `owner.load` read through a loan with the usual bounds and failure rules.

An ordinary call takes field snapshots before transferring its inputs. In `call consume sample sample.key out ?`, the callee receives the key and may consume `sample`. A direct field argument requires the receiving word parameter to preserve its value on both ordinary exits. To capture a change, use `sample.key => dst`. The callee then works on a private word, and only success publishes it into `dst`. [Retained field value](examples/scalar-field-snapshot.vive) · [Private field rejection](examples/scalar-field-private.vive)

A target such as `wire.extent` always names a procedure, including each target of a parallel or indexed call and the handler of a storage call. For a place or value operand ending in `.extent`, Core first looks for a declared slot or an accessible record field at the complete path. If neither exists, it uses the extent of the named byte layout. This rule covers arithmetic, call inputs and writebacks, drops, moves and typed byte offsets. To select the layout when a place shares its name, import the layout with a distinct alias such as `Packet` and write `Packet.extent`. [A local field and a layout sharing a name](examples/scalar-field-extent-clash.vive)

An ordinary call can pass a live word or a word literal as `input => result`. Each such argument receives a private word initialized before the call. On success, the final value of that word is assigned to `result`. On refusal this assignment is skipped, so a vacant result can stay vacant. Other arguments have their usual effects on either exit. Each named result destination must be distinct within the call. For example, `call weights cursor => weight ?` looks up a weight while preserving the cursor for the next iteration.

Framed Surface uses `invoke weights(cursor => weight)?` for the same
staged call. The destination can be a fresh word, vacant on refusal.
[Staged inputs and named results](../tests/integration/source_forms/logical_calls/places.py)

For layout inference, `input => result` occupies one argument position. In `call use key => result scratch ?`, `scratch` receives the second formal’s type. The same grouping determines which input a named effect permits and where the emitted call reads it.

An ordinary call may name the same continuation for both results with
`call f args -> joined`. It has the same two edges as `-> joined joined`.
The caller must satisfy the ownership and borrow requirements on each edge.
A staged `input => result` publishes its writeback on success before control
reaches the label. On refusal the label sees the previous result.
[Staged call example](examples/shared-call-target.vive)

#### Word arithmetic in typed storage

`clz dst value` and `ctz dst value` count leading or trailing zero bits of a 64-bit word, returning 64 for zero. The operand may be a word register or literal. It is read before the destination is written, so the destination may reuse the input slot. These typed-storage operations write only their destination and retain the ordinary loan and scalar-call certification rules. System retains its existing `ctz` operation; this addition does not choose a Surface numeric default.

The ordinary library procedure [`bits_count_ones`](../std/bit_count.vive) counts the set bits of a word using existing wrapping word operations. It adds no instruction, numeric type or Surface default.

`divmod quotient remainder dividend divisor else failed` computes unsigned word division and remainder together. The two destinations must differ and can be live or vacant word slots. Both inputs are read before either result is written, so a destination may reuse an input slot. A zero divisor takes the failure edge with both destinations unchanged. For a nonzero literal divisor, `divmod q r n 5` falls through on success. An explicit refusal edge is also valid. If you name a refusal label, it must resolve even though execution can only take the success edge. Read loans permit a word as input but prevent overwriting it as a result. The explicit two-edge form is `divmod q r a b -> done failed`.

`sext dst value width` interprets the low `width` bits as a two's-complement integer and sign-extends it to a 64-bit word. `sar dst value count width` shifts that signed value right by `count % width`, rounding toward negative infinity, and returns its 64-bit encoding. The width must be the literal `8`, `16`, `32` or `64`; values and counts may be word registers or literals. Operands are read before an aliased destination is assigned. These operations belong to typed storage and do not change the ordinary System word operations or choose a Surface numeric default.

#### Floating point in typed storage

Typed storage also admits distinct `f32` and `f64` scalar types in procedure slots, records, resources and generic storage. They carry binary32 and binary64 representations. The compiler rounds an exact [decimal literal](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision) once at the selected precision to nearest with ties to even. A logical procedure loads a decimal literal or an explicitly evaluated `static(expr)` with `fp.from_bits`. Each arithmetic step in `static` rounds at the selected precision before the next step. At a generic call, a concrete parameter type inferred from a sibling input or result applies to the argument before it is evaluated. A private ambient formula embeds the rounded magnitude as a bit constant at its declared precision. Both `static` and ambient formulas interpret whole base-ten literals at the selected floating precision. Unary minus in the formula negates the rounded value. Use explicit operations to convert a numeric value. A floating field prevents structural `key` admission; an `order` projection may omit it while comparing other admitted fields. These scalars have no disposal duty, while a containing resource retains its explicit settlement policy.

`fp.from_bits dst word` imports an exact representation. For `f32`, a word above `2^32 - 1` refuses with every slot unchanged; `f64` accepts every word. `fp.bits dst value` exports the representation into a word. Moves, aggregate/storage transfers, bit import/export and `fp.neg dst value` preserve payload bits; negation toggles only the sign. Inputs are read before an aliased scalar destination is written.

An `fp` instruction on a generic place requires its type argument to be
`f32` or `f64`. The checked procedure records its operands and any refusal
edge. Specialization selects the precision before execution. Arithmetic
operands have the same type as the destination. Conversion can use two
independent parameters, as in [`read_encoded<A,B>`](../tests/integration/integers/generic.vive).

`fp.from_bits dst narrow wide` resolves both words and imports `narrow` for
an `f32` destination or `wide` for `f64`. The selected word follows the
same refusal rule. A generic procedure can supply both encodings of a
closed expression. If the narrow encoding is a literal below 2³²,
ordinary fallthrough suffices at either precision.

The continuation checker permits ordinary fallthrough for a binary32 import of a literal word below 2³², a binary64 import, or an octet import of a literal word below 256. A binary32 import or octet import from a word register needs a refusal successor. The source can still write `?` for a primitive that admits propagation when a particular operand makes refusal impossible. Operand liveness and typing apply on both forms. [Continuation admission](../Vive/Core/Check/Continuation.lean) · [Feasible scalar refusal](../Vive/Core/Reference/Refusal.lean)

`fp.of_word dst x` rounds an integer once to the destination precision. A word literal and a `word` slot are unsigned. A typed slot uses its declared signedness and storage width. `fp.convert dst value` rounds to the destination precision. At equal precision it copies every bit, including signaling NaN payloads. `fp.add`, `fp.sub`, `fp.mul` and `fp.div` take two floating operands of the destination precision; `fp.fma` takes three and rounds the exact product-plus-addition once. Arithmetic and conversions use round-to-nearest, ties-to-even with gradual underflow. A NaN-producing arithmetic instruction may choose any quiet NaN representation once; subsequent instructions observe its stored bits. No such choice applies to bit transport or sign changes. Division by zero and invalid floating arithmetic produce their IEEE values rather than an ordinary refusal. The reference interpreter uses exact integer intermediates and rounds the final result; it chooses a canonical arithmetic NaN.

Logical `sqrt(x)` and `fma(a, b, c)` use `fp.sqrt` and `fp.fma` under ordinary arithmetic. Under ambient arithmetic they call the corresponding native leaves and require the same authority as ambient addition. Inside `static(expr)` they use the exact IEEE reference at compile time, even under an ambient policy. [Logical arithmetic rules](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision)

`fp.sqrt dst src` takes one `f32` or `f64` value and writes a result of the same precision. Positive finite inputs round once to the nearest value, ties to even. Square root preserves both signs of zero and positive infinity. A negative nonzero input or a NaN yields a quiet NaN under the existing arithmetic observation rule. A precision mismatch fails source admission. [Signed-zero fixture](examples/sqrt-zero.vive) · [Mixed-precision rejection](examples/sqrt-mixed.vive)

For an input `x:I` with `I:integer` and `F:float`, the strict
conversion `F(x)` uses `fp.of_word dst x`. Specialization selects the integer
representation and the result precision. The source interval needs no
declared bit width. The [rounding proof](../../proofs/lean/ViveProofs/Arithmetic/Conversion/FromInteger.lean)
covers every input at either precision, including the most negative
signed integer. Zero produces positive zero.

For a word containing a two’s-complement encoding, use
`f64(i64.from_bits(x))`. The ordinary library helper
[`i64_to_f64`](../std/int_float.vive) implements this conversion.
The [signed-bit fixture](../bench/ieee/signed64/bits.vive) and [independent conversion oracle](../bench/ieee/signed64/check.py) retain separate admission and execution evidence.

These operations run in the ordinary typed procedure graph with the existing custody, loan, call and refusal rules. `ScalarStep.frame` preserves memory and non-destination slots, and `ScalarStep.bitOnly` relates a bit-only step to the ordinary reference machine. These are model results, not a proof of emitted C, hardware arithmetic or floating-environment refinement. Native admission is described in VC-013.

#### Typed storage grammar and operations

In normalized declarations, `SYMBOL` is a name or a linked identity
beginning with a hash and a backtick, followed by a name. This marker
cannot occur in a source identifier, even a quoted one. Refer to imports
by their qualified or selected names. A value inferred from a call can
have a private type. For an imported template expansion or an inferred
type with no visible spelling, text export publishes the entry from its
original file. C object labels beginning
with `module_` or `mixed_` identify imports. Local types with those
prefixes use escaped labels. Read the generated header for the C spelling.
For standalone files, a dotted standard import such as `std.result`
qualifies the selected file by module name. Its C labels are independent
of the installation directory. A quoted path that selects a different
physical file keeps a distinct identity.

```ebnf
integer-type = "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" ;
signed-bound = [ "-" ], NAT ;
record-layout = [ "open", "in", PATH ], [ "repr", "C" ], [ "align", NAT ], [ "allocator", "c", C-SYMBOL, C-SYMBOL ],
                [ "dispose", [ "clobbers_fp" ], ( "c", C-SYMBOL | "via", SYMBOL ) ] ;
storage-type = integer-type | "bool" | "f32" | "f64"
             | "range<", signed-bound, ",", signed-bound, [ ",", integer-type ], ">"
             | "array<", storage-type, ",", NAT, ">"
             | ( "view<" | "mutview<" ), storage-type, ">"
             | "word" | "owner" | "span" | "bytes" | "mutbytes"
             | ( "bytes<" | "mutbytes<" ), packed-layout, ">"
             | SYMBOL, [ "<", storage-type, { ",", storage-type }, ">" ]
             | "buffer<", storage-type, ">" | "slots<", storage-type, ">"
             | "ref<", storage-type, ">" | "slice<", storage-type, ">" ;
typed-slot = NAME, [ "?" ], ":", storage-type, [ slot-origins ] ;
slot-origins = "@", LOAN-ROOT, { "|", LOAN-ROOT } | "@", LOAN-ROOT, "&", LOAN-ROOT ;
storage-nominal = storage-record | storage-resource | storage-variant
                | storage-host | storage-opaque | storage-vtable ;
record-origin = "anchored", storage-type, [ "via", NAME ] | "paired", NAME, NAME ;
field-markers = "read", [ "order" ] | "order", [ "read" ] ;
selected-field = CORE-NAME, "(", ( "*" | CORE-NAME, { CORE-NAME } ), ")", ":", storage-type ;
record-field = [ field-markers ], { CORE-NAME }, ( typed-slot | selected-field ) ;
derived-use = "copy" | "forget" | "share" ;
derived-uses = "derive", derived-use, { derived-use } ;
storage-product = [ record-origin ], { record-field }, [ derived-uses ], NL ;
storage-record = [ "private" ], [ "mobile" ], "record", GENERIC-NAME, record-layout, storage-product ;
storage-resource = [ "private" | "mobile" ], "resource", GENERIC-NAME, record-layout, storage-product ;
storage-arm = CORE-NAME, { { CORE-NAME }, typed-slot } ;
storage-arms = storage-arm, { "|", storage-arm } ;
storage-variant = [ "private" | "sealed" ], [ "mobile" ], "variant", GENERIC-NAME,
                  [ record-origin ], [ "=" ], storage-arms, [ derived-uses ], NL ;
storage-host = "host", SYMBOL, storage-product ;
storage-opaque = "opaque", SYMBOL, NL ;
vtable-member = NAME, { [ "edit" ], typed-slot } ;
vtable-members = vtable-member, { "|", vtable-member } ;
storage-vtable = [ "private" ], "record", SYMBOL, "vtable", vtable-members, NL ;
storage-alias = "type", GENERIC-NAME, "=", storage-type, NL ;
storage-signature = ( "in", TYPED-SLOTS | "(", GROUPED-SLOTS, ")" ),
                    "ok", LIVE-NAMES, "err", LIVE-NAMES, [ "!{spawn}" | "!{}" ], NL ;
storage-header = GENERIC-NAME, [ "cold" ], [ "deadlock_free" ], storage-signature ;
storage-proc-header = [ "pub", [ "policy" ] ], "proc", storage-header ;
storage-proc = storage-proc-header, storage-body, "end", NL ;
storage-body = { storage-directive }, { storage-line } ;
storage-line = [ NAME, ":" ], [ storage-instruction ], NL | unwind-row ;
storage-instruction = instruction | storage-call | ( storage-value | storage-request ), [ edges ] ;
storage-request = "copy", place, storage-bank-operand, place, storage-bank-operand, storage-bank-operand
                | "save", place, storage-bank-operand
                | "restore", place, place
                | "views", place, view-program
                | ( "channel.send" | "channel.recv" | "channel.try-send" | "channel.try-recv" ), place
                | ( "type.size" | "type.align" | "type.all_bits_valid"
                  | "type.bit_width" | "type.bit_mask" | "type.msb_mask" | "type.is_signed"
                  | "type.fraction_bits" | "type.exponent_bits" | "type.exponent_bias" ), place, LAYOUT-TYPE ;
storage-bank-operand = place | DECIMAL-WORD ;
storage-method = [ "pub" ], "method", storage-header ;
storage-binding = "bind", GENERIC-NAME, GENERIC-NAME, NL ;
storage-assembly = "asm", "proc", SYMBOL, storage-signature,
                   assembly-section, { assembly-section }, "end", NL ;
assembly-section = "target", assembly-target, NL, { assembly-member, NL } ;
assembly-target = "x86_64", { X86-FEATURE } | "aarch64", { ARM-FEATURE } | TARGET-MACRO, { ASM-NAME } ;
assembly-member = "clobber", { ASM-CLOBBER } | "operand", ("rm" | "scratch"), ASM-NAME, { ASM-NAME } | "|", ASM-TEXT ;
storage-foreign = [ "pub" ], "extern", ( "c" | "vtable" ), foreign-mode, "proc", GENERIC-NAME, "=",
                  foreign-target, [ "via", GENERIC-NAME, [ "bind", NAME, { ",", NAME } ] ], [ provider-effect ], [ "abi", ABI-SCHEMA ], storage-signature
                | [ "pub" ], "extern", "region", "proc", GENERIC-NAME, "=", NAME, ( NAME | "1" | "-" ),
                  [ "via", GENERIC-NAME, [ "bind", NAME, { ",", NAME } ] ], storage-signature ;
foreign-target = [ "." | "const:" | "address:" | "defined:" | "sizeof:" | "alignof:" ], C-SYMBOL | NAME ;
provider-effect = "effect", provider-spec | "nowait", provider-spec ;
provider-spec = "pure" | NAME, { ".", NAME }, "@", NAME, [ ":", NAME ] ;
foreign-mode = [ "threadsafe" ], [ "noescape", [ "ambient" | "default_fp" | "saved_fp" ] ] | "transfer" ;
storage-parallel = storage-workers, NL ;
storage-directive = "locals", LOCAL-SLOTS, NL
                  | "tabulate", [table-width], NAT, NL
                  | "stage", "results", NL ;
table-width = "u8" | "u16" | "u32" | "u64" | "word" ;
table-row = table-entry, { table-entry }, NL ;
table-entry = TABLE-WORD | BE-QUOTED-BYTES | QUOTED-BYTES ;
table-header = [ "pub" ], "table", SYMBOL, table-width, [ "offsets", SYMBOL, table-width ] ;
storage-table = table-header, NL, { table-row } ;
byte-layout = "u8" | "u16le" | "u16be" | "u24le" | "u24be"
            | "u32le" | "u32be" | "u48le" | "u48be" | "u64le" | "u64be" ;
packed-layout = byte-layout | "f32le" | "f32be" | "f64le" | "f64be" ;
storage-bytefields = [ "pub" ], "bytefields", SYMBOL, WORD-LITERAL, byte-field, { byte-field }, NL ;
byte-field = NAME, ":", byte-layout, "@", WORD-LITERAL ;
storage-map = [ "pub" ], "map", SYMBOL, [ "reverse" ],
              ( byte-layout, byte-layout | "inplace", byte-layout ),
              ( SYMBOL | MODULE ), [ "with", ( "word" | "bytes" ) ], [ "!{spawn}" | "!{}" ], NL ;
place = OPERAND-NAME | FIELD-PATH ;
storage-view = place | QUOTED-BYTES ;
storage-word = place | WORD-LITERAL ;
storage-integer = storage-word | NEGATIVE-DECIMAL ;
bit-width = ( "8" | "16" | "32" | "64" ) | BYTE-EXTENT ;
lane-width = ( "8" | "16" | "32" ) | BYTE-EXTENT ;
boolean-literal = "true" | "false" ;
storage-value = storage-word-op | storage-integer-op | storage-lane-op | storage-float-op
              | storage-data-op | storage-reference-op | storage-byte-op | storage-array-op
              | storage-buffer-op | storage-slot-op ;
storage-word-op = "set", place, storage-word
                | ( "clz" | "ctz" ), place, storage-word
                | "sext", place, storage-word, bit-width
                | "sar", place, storage-word, storage-word, bit-width
                | "divmod", place, place, storage-word, storage-word
                | ( "add" | "sub" | "mul" | "mulhi" | "and" | "or" | "xor" | "shl" | "shr" ),
                  place, storage-word, storage-word
                | ( "eq" | "lt" | "le" ), storage-word, storage-word
                | "select.nz", place, storage-word, storage-word, storage-word
                | ( "select.eq" | "select.lt" | "select.le" ),
                  place, storage-word, storage-word, storage-word, storage-word ;
storage-integer-op = ( "int.set" | "int.cast" | "int.bits" | "int.neg" ), place, storage-integer
                   | ( "int.add" | "int.sub" | "int.mul" | "int.div" | "int.rem" ),
                     place, storage-integer, storage-integer
                   | ( "int.wrap_add" | "int.wrap_sub" | "int.wrap_mul" ),
                     place, storage-integer, storage-integer
                   | ( "int.and" | "int.or" | "int.xor" | "int.shift_left" | "int.shift_right" | "int.shl" | "int.shr" ),
                     place, storage-integer, storage-integer
                   | ( "int.eq" | "int.lt" | "int.le" ), place, storage-integer, storage-integer ;
storage-lane-op = ( "lane.splat" | "lane.widen_lo" | "lane.widen_hi" | "lane.reduce_add" ),
                  place, storage-word, lane-width
                | ( "lane.add" | "lane.sub" | "lane.mul" | "lane.add_sat" | "lane.sub_sat" ),
                  place, storage-word, storage-word, lane-width
                | ( "lane.min" | "lane.max" | "lane.absdiff" | "lane.avg" | "lane.avg_up" ),
                  place, storage-word, storage-word, lane-width
                | ( "lane.shl" | "lane.shr" | "lane.pack" | "lane.dot" ),
                  place, storage-word, storage-word, lane-width ;
storage-float-op = ( "fp.from_bits" | "fp.of_word" ), place, storage-word
                 | "fp.from_bits", place, storage-word, storage-word
                 | ( "fp.bits" | "fp.convert" | "fp.neg" | "fp.sqrt" ), place, place
                 | ( "fp.add" | "fp.sub" | "fp.mul" | "fp.div" ), place, place, place
                 | "fp.fma", place, place, place, place ;
storage-data-op = ( "clear" | "release" | "drop" ), place
                | ( "move" | "dup" ), place, place
                | "bool-set", place, boolean-literal
                | ( "bool-eq" | "bool-word" | "str-eq" ), place, place
                | "bool-xor", place, place, place
                | "u8.from_word", place, storage-word
                | "u8.to_word", place, place
                | ( "pack" | "unpack" ), place, { place }
                | ( "inject" | "case" ), place, OPERAND-NAME, { place }
                | ( "value.hash" | "value.eq" ), place, place
                | "value.cmp", place, place, place
                | "field", place, place, FIELD-REF
                | "len", place, place
                | "get", place, place, storage-word ;
storage-reference-op = "borrow.place", place, storage-view, { NAME }
                     | "read.place", place, place, { NAME }
                     | ( "ref.local" | "ref.u8" | "ref.word" | "ref.len" | "ref.hash" ), place, place
                     | "ref.field", place, place, NAME
                     | ( "ref.cmp" | "ref.eq" ), place, place, place
                     | "ref.load", place, place, storage-word
                     | ( "cell.new" | "cell.take" | "cell.from_buffer" | "cell.borrow" ), place, place
                     | "cell.borrow", place, place, storage-word ;
storage-byte-op = ( "owner.new" | "owner.grow" ), place, storage-word
                | "owner.from", place, { storage-word }
                | ( "owner.len" | "span.len" ), place, place
                | "bytes.len", place, storage-view
                | ( "owner.load" | "span.load" ), place, place, storage-word
                | "bytes.load", place, storage-view, storage-word
                | ( "owner.store" | "bytes.store" ), place, storage-word, storage-word
                | "span.open", place, place, storage-word, storage-word
                | "bytes.window", place, storage-view, storage-word, storage-word
                | "bytes.window",
                  place, storage-view, storage-word, storage-word, storage-word, storage-word, storage-word
                | "bytes.read", place, storage-view, storage-word, byte-layout
                | "slice.read", place, place, storage-word, byte-layout
                | "bytes.read", place, storage-view, FIELD-REF
                | "bytes.write", place, storage-word, byte-layout, storage-word
                | "bytes.write", place, FIELD-REF, storage-word
                | "bytes.equal", place, storage-view, storage-view ;
storage-array-op = ( "view.open" | "view.int_bytes" | "slice.open" ), place, place, storage-word, storage-word
                 | "view.project", place, place, storage-word, { NAME }
                 | "array.begin", place
                 | ( "array.open" | "array.close" | "prefix.put" | "prefix.take" ), place, place
                 | ( "view.len" | "array.len" | "array.fill" | "slice.len" | "slice.view" ),
                   place, place
                 | "slice.table", place, place, { place }
                 | ( "view.read" | "array.get" | "slice.get" ), place, place, storage-word
                 | ( "view.write" | "array.exchange" | "prefix.exchange" | "slice.exchange" ), place, storage-word, place
                 | ( "slice.find_byte" | "slice.rfind_byte" | "slice.equal" ), place, place, place
                 | "slice.swap", place, storage-word, storage-word
                 | "slice.reverse", place ;
storage-buffer-op = ( "buffer.init" | "buffer.reserve" | "buffer.shrink_to" ), place, storage-word
                  | ( "buffer.len" | "buffer.capacity" | "buffer.put" | "buffer.take" | "buffer.from_cell" | "buffer.extend_from_slice" ),
                    place, place
                  | "buffer.borrow", place, place, storage-word
                  | ( "buffer.exchange" | "buffer.repeat" | "buffer.extend_to" ), place, storage-word, place
                  | ( "buffer.swap" | "buffer.extend_within" | "buffer.reverse_range" ),
                    place, storage-word, storage-word
                  | "buffer.copy_within", place, storage-word, storage-word, storage-word
                  | ( "buffer.copy_from_slice" | "buffer.fill" ), place, storage-word, storage-word, place
                  | "buffer.release_empty", place
                  | ( "compact.open" | "compact.len" | "compact.close" | "compact.last" ), place, place
                  | "compact.open", place, place, storage-word
                  | ( "compact.next" | "compact.next_back" | "compact.keep" ), place, place ;
storage-slot-op = ( "slots.prepare" | "slots.init" | "slots.reserve" | "slots.has" ),
                  place, storage-word
                | ( "slots.claim" | "slots.mask" | "slots.borrow" ), place, place, storage-word
                | "slots.fill", place, place, place
                | ( "slots.cancel" | "slots.finish" | "slots.len" | "slots.capacity" ), place, place
                | "slots.find", place, place, storage-word, storage-word
                | ( "slots.put" | "slots.take" ), place, storage-word, place
                | "slots.exchange_field", place, storage-word, NAME, place
                | "slots.release_empty", place
                | ( "slots.rotate" | "slots.move_within" ),
                  place, storage-word, storage-word, storage-word
                | "slots.move", place, storage-word, place, storage-word ;
storage-edges = "else", NAME | "->", NAME, NAME | "?" ;
storage-target = GENERIC-NAME | "..0<", TYPE-ARG, ">" | NAME, ".", storage-target
               | NAME, "<", storage-target, { ",", storage-target }, ">" ;
storage-index = OPERAND-NAME | WORD-LITERAL ;
storage-window = place, "[", storage-index, ",", storage-index, "]" ;
storage-projection = OPERAND-NAME, ".", NAME, { ".", NAME } ;
storage-operand = storage-projection | storage-index | storage-window | frame-ref | CUT-CAPABILITY
                | QUOTED-BYTES, [ "[", storage-index, ",", storage-index, "]" ] ;
storage-argument = storage-operand | storage-index, "=>", OPERAND-NAME ;
storage-cut = empty-cut | storage-argument, { storage-argument } ;
storage-direct = ( "call" | "call.isolated" | "call.permit[", [ permit, { ",", permit } ], "]" ),
                 storage-target, [ storage-cut ] ;
storage-child = ( "split.call" | "edit.call" ), storage-target, OPERAND-NAME, storage-index, { storage-operand }
              | "window.call", storage-target, OPERAND-NAME, storage-index, storage-index, { storage-operand }
              | "ranges.call", storage-target, OPERAND-NAME, storage-index, storage-index, storage-index, storage-index, { storage-operand } ;
worker-cut = { storage-operand } | empty-cut ;
dispatch-head = ( storage-index | storage-projection ), "in", storage-target, { storage-target } ;
storage-dispatch = "dispatch", dispatch-head, "with", worker-cut, "->", LABEL, LABEL, [ LABEL ]
                 | "taildispatch", dispatch-head, "->", LABEL ;
storage-workers = "parallel", storage-target, worker-cut, "|", storage-target, worker-cut,
                  "->", LABEL, LABEL, LABEL, LABEL, LABEL ;
storage-branch = NAME, { OPERAND-NAME }, "->", LABEL ;
storage-branches = storage-branch, { "|", storage-branch } ;
storage-match = "match", CORE-NAME, storage-branches ;
storage-match-call = "match", "call", storage-target, { storage-operand | CORE-NAME }, [ "else", LABEL ], "with", storage-branches ;
storage-return = "return", OPERAND-NAME, NAME, { storage-operand } ;
storage-call = ( storage-direct | storage-child ), [ edges ]
             | "tail", storage-target, [ storage-cut ]
             | "fork", storage-target, storage-target, worker-cut, "->", LABEL, LABEL
             | storage-workers | storage-dispatch | storage-match | storage-match-call | storage-return ;
```

`GENERIC-NAME` is an identifier optionally followed by angle-bracket parameters/applications. Whitespace within balanced type arguments is retained as part of that token. `WORD-LITERAL` follows the decimal/hexadecimal rule above. `LOCAL-SLOTS` follows `TYPED-SLOTS`. In a role body it also admits the quoted names `` `true` ``, `` `false` `` and `` `else` ``. `TYPED-SLOTS` and `LIVE-NAMES` admit `-`; an exit also admits `=` followed by zero or more additional argument names. Type/application arity, bound satisfaction, imports, nominal privacy, borrow placement and uniqueness are checked. Inline fields must have finite size. Recursion through an owned storage descriptor is admitted when the reachable generic specializations are finite. A resource is opaque. Mark it `mobile` to allow transfer and `pub` to publish its name. The defining module controls packing and unpacking. An opaque host type uses the complete header `opaque NAME`. [Resource declarations](../tests/integration/private_resource_headers/provider.vive) · [Nominal declaration parser](../Vive/Frontend/Nominal.lean)

A `LOAN-ROOT` names a lending input. Use its full path for a grouped input, as in `@price.data`. In the physical frame, protected roots keep their backticks, as in `` @`else` `` or `` @`true`.data ``. Each alternative in `@a|b` or member of `@a&b` can use a path. The compiler also uses marked names in lowered slots. These marks have no source spelling.

A `CORE-NAME` permits backticks around a declared case, selected child or match operand. An `OPERAND-NAME` is a Core name or one of the [protected role names](../../proofs/lean/ViveProofs/Grammar/Operands.lean) `` `else` ``, `` `true` `` and `` `false` ``. A `FIELD-PATH` joins an operand name and one or more field names with dots. A `FIELD-REF` joins a layout or host type and a field, as in `model.Box.value`. The first component is a `SYMBOL`. Each later component is a name. A `BYTE-EXTENT` ends in `.extent`, as in `model.Header.extent`. For a static width, its value must be one of the listed widths. `NEGATIVE-DECIMAL` is a minus sign followed by at least one decimal digit. An integer literal must fit its operand representation. The operation productions give the lexical arguments. Slot types, layout visibility, aliasing, and continuations are checked in their enclosing procedure.

A `provider-spec` occupies one physical word. `pure` has no operands. A named effect such as `lock.acquire@id:wait` has an ASCII identifier in each dot-separated label component. Its identity and optional wait flag name formal slots in the same provider. Lock and channel transitions determine their own wait behavior. For a custom effect label, `nowait` marks the provider as immediate. [Provider effect reader](../Vive/Frontend/Provider.lean)

A shared reference or typed-slice result slot can append `@origin` or `@left|right` to its type. The origin names and their lifetime obligations are checked under [VC-005](#vc-005).

An anchored product has a private representation. An anchored variant permits public case inspection while retaining construction in the declaring module. The anchor names a storable referent, a direct `slice<T>` of a storable element type, or a byte descriptor (`bytes` or `mutbytes`). The anchored product itself cannot be a resource or opaque host type. Its referent may be a resource. The exact-view and placement rules are specified in [VC-005](#vc-005); the marker alone stores no reference and grants no host authority. An anchored record requires one exact view. A paired record requires its ordered pair of exact views under `@left&right`. An origin union cannot replace either dependency. The mutually exclusive `paired` marker names two distinct single-view scoped fields and follows the private, unexposed-field restrictions in VC-005. The owning-host returned-loan boundary still requires its one shared receiver.

When opening a product or variant containing a position, the original anchor descriptor must be live at its recorded place, including any projected field. Every name for one physical place is subject to its live loans. This applies when a worker is rechecked after placement or specialization. [Selected source typing](../../proofs/lean/ViveProofs/Typing/Producer/IssuedProjection.lean)

The two members of a private `paired` position may each be anchored to an immutable typed slice descriptor. Each member names its original slot, in its declared role. An equal or overlapping sibling descriptor cannot stand in for it, and either descriptor remains live on both outcomes while the position depends on it. The record stores its ordinary fields only. Generic slice join uses this rule to return a borrowed item from either the row or the separator while its pending slot retains both descriptors. [Executable example](../bench/slice-join/scopes.vive)

| Typed-storage family | Source operations and responsibility |
| --- | --- |
| Scalars | `set`, `add`, `sub`, `mul`, `xor`, `shl`, `shr`, `sext`, `sar`, `and`, `or`, `eq`, `lt`, `le`; wrapping words and checked comparison outcomes. `divmod` has two word results and a zero-divisor refusal edge. |
| Nonzero word selection | `select.nz dst test yes no` assigns `yes` for a nonzero test and `no` for zero. Both arms must be live. |
| Word selection | `select.eq dst a b yes no`, `select.lt`, `select.le`; choose a word without a source branch. All operands must be live, and are read before an aliased destination is assigned. |
| Structural moves | `move src dst`, `drop value`, `pack record fields...`, `unpack record fields...`; ownership moves rather than duplicates |
| Owned words | `owner.new`, `owner.from`, `owner.grow`, `owner.store`, `owner.load`, `owner.len`; checked allocation/index outcomes and non-consuming length |
| Initialized cell | `cell.new`, `cell.borrow`, `cell.take`, `cell.from_buffer` |
| Initialized prefix | `buffer.init`, `buffer.repeat`, `buffer.extend_to`, `buffer.fill`, `buffer.reserve`, `buffer.shrink_to`, `buffer.len`, `buffer.capacity`, `buffer.put`, `buffer.take`, `buffer.from_cell`, `buffer.exchange`, `buffer.swap`, `buffer.reverse_range`, `buffer.copy_within`, `buffer.copy_from_slice`, `buffer.extend_within`, `buffer.extend_from_slice`, `buffer.release_empty` |
| Compaction cursor | `compact.open`, `compact.len`, `compact.next`, `compact.next_back`, `compact.keep`, `compact.last`, `compact.close`; retain selected elements and close contiguous live storage |
| Sparse owned slots | `slots.init`, `slots.reserve`, `slots.len`, `slots.capacity`, `slots.find`, `slots.mask`, `slots.has`, `slots.put`, `slots.take`, `slots.exchange_field`, `slots.move`, `slots.move_within`, `slots.rotate`, `slots.release_empty` |
| Scoped access | `slice.open`, `slice.len`, `slice.get` for typed ranges; `span.open`, `span.len`, `span.load`, `bytes.len`, `bytes.load`, `bytes.read`, `bytes.store`, `bytes.write`; `ref.local`, `buffer.borrow`, `slots.borrow`, `ref.field`, `ref.word`, `ref.len`, `ref.load` under VC-005 |
| Keys | `value.hash dst key`, `value.eq a b`, `value.cmp dst a b`, `ref.hash dst key`, `ref.eq dst a b`, `ref.cmp dst a b`; content semantics, never descriptor/address identity |
| Calls/control | `call f<T> args...`, `jump`, `return ok/err`, explicit `fault` and `parallel` with two checked workers and five continuations. [Worker outcomes](#vc-008) |

When a typed operation can refuse, specify `-> yes no`, `else no` with success at the next instruction, or the final `?` to propagate refusal. For the `divmod`, `value.eq` and bounded scalar imports whose operands [rule out refusal](#branches-and-calls), you can omit the suffix or keep `?`. An operation that never admits propagation, such as `fp.from_bits` into `f64`, rejects `?`.

A failed insertion retains the original element and storage. A `buffer<T>` owns its initialized prefix; `slots<T>` owns each occupied cell. Moving between sparse slots checks source/destination before altering either. `buffer.exchange buf index item` swaps a live caller item with a resident; `buffer.swap buf left right` swaps residents, with equal valid indices leaving the element in place. Both preserve length/capacity, allocate and dispose nothing, and leave the original positions unchanged on refusal. Empty-storage release requires zero residents, not zero capacity.

`buffer.repeat dst count seed ?` initializes a vacant `buffer<T>` with `count` copies of a live, copyable `T`. The seed can require explicit disposal. Success sets both length and capacity to `count`. A zero count creates an empty buffer. Refusal leaves the destination vacant. Both exits preserve the count and seed, including floating-point bits. Named success and refusal edges are available. [Initialization](../std/owned-vector.md)

<a id="buffer-fill-range"></a>
#### Filling reserved storage

Use [vector fills](../std/owned-vector.md) for a count. A
[Surface storage call](../../surface/spec/SPEC.md#calling-core-storage-procedures)
can evaluate a seed expression at the element type.
The spaced storage instructions take an exclusive end and a live seed of the
buffer's element type. They retain the seed and capacity on both exits.
An outstanding loan of the buffer excludes the edit.

- `buffer.extend_to dst stop seed ?` requires copy. It initializes
  the vacant suffix up to `stop` and leaves a longer prefix alone.
- `buffer.fill dst first stop seed ?` requires copy and forget. It
  replaces residents in `[first,stop)` and initializes any part of
  the interval beyond the live prefix. Exterior residents stay intact.

A gap, reversed interval or end past capacity refuses without writing.
A fitted empty range succeeds. Neither instruction requests storage.
[Cross the old end](examples/storage-fill-range.vive) or
[check an outstanding loan](examples/storage-fill-loan.vive).

<a id="buffer-reverse-range"></a>
#### Reversing an initialized interval

`buffer.reverse_range dst first count` reverses the `count` initialized elements starting at `first`. It accepts the operation when `first` is at most the current length and `count` is at most the remaining length. An invalid interval takes the failure edge before changing any element. Empty and one-element intervals succeed, including the empty interval starting at the end. Length, capacity and the elements outside the interval stay the same.

The operation exchanges whole elements. A value that owns a resource keeps that resource as it changes position. Reversal neither clones nor disposes of a resident and requires no allocation. The checker requires exclusive access to the destination, including for an empty interval. Inside an exclusive split helper, `slice.reverse child` applies the same operation to exactly the selected child's interval. [Executable range and child reversal](examples/storage-reverse-range.vive) · [Rejected shared child](examples/storage-reverse-shared.vive) · [Rejected live root loan](../bench/typed-slice-loans/lexical/borrowed_reverse.vive)

<a id="scalar-buffer-copy"></a>
#### Copying overlapping initialized elements

`buffer.copy_within buf first stop dest` copies the original elements at indices `[first,stop)` to the range beginning at `dest`. It requires exclusive access to a `buffer<T>` where `T` permits copying and forgetting. Overwriting a resident uses both permissions. `first`, `stop` and `dest` count elements. The operation succeeds when `first ≤ stop ≤ length`, `dest ≤ length` and `stop − first ≤ length − dest`. An empty copy can start or end at `length`. An out-of-range position refuses even when the copy would otherwise do nothing.

On success the length, capacity and backing stay the same. Each destination element gets the source element’s original bits, including when the ranges overlap. Refusal leaves every element untouched. A live resident loan prevents the write. A nominal element can grant the required uses with `derive copy forget` when its fields permit them. The native implementation checks both extents and uses one `memmove` for a nonempty copy to a different start. One Core instruction has its own fuel cost. [Runnable overlap example](examples/storage-scalar-copy.vive) · [Reference rule and native comparisons](../bench/slice-range-transforms/README.md) · [Checked outcomes](../../docs/spec/results/core-checked-ranges.json)

#### Assembling borrowed byte rows

`slice.table dst home a b` writes a `slice<bytes>` over the descriptors
of `a` and `b`. The list can have any fixed length, including zero.
`dst` is a vacant local slice. `home` is a live local word that names
the table storage and must be free of outstanding loans at construction.
The numeric value of `home` is immaterial. The result retains `home`
and the input slots. `slice.get` reads the original descriptor at a
valid index and takes its refusal edge past the end. Surface captures
quoted rows in local byte descriptors before `slice.table`. A bracketed
argument to a `bytes[]` parameter uses a slice and home in the caller.
A direct row selection such as `rows[i][j]` runs `slice.get` before evaluating
`j` and loading the byte. The
[construction and lookup theorems](../Vive/Core/Reference/HostTable.lean)
give these outcomes in the reference machine.
For a call argument such as `(if pick then src[start..] else rows[i])[..n]`,
the [framed call rule](../Vive/Compiler/Correspondence/Framed/Grants/Received.lean)
follows the selected descriptor through its whole loan before the outer cut.

<a id="scalar-buffer-copy-from"></a>
#### Copying from a disjoint slice

`buffer.copy_from_slice dst first stop src` replaces the initialized interval `[first,stop)` with the complete contents of a disjoint, immutable slice of the same element type. The element must permit copying and forgetting. The interval must be in bounds and its length must equal the source length, including for an empty source. Success preserves the source, exterior elements, length, capacity and backing allocation. A refused copy makes no writes. Floating-point payloads are copied bit for bit. A source view of the destination keeps it borrowed, which prevents the exclusive access required by the copy.

<a id="shared-word-slice-equality"></a>
#### Comparing two shared word slices

`slice.equal out left right` accepts two `slice<T>` operands of the same integer type, including signed and bounded integers. For a generic element, the procedure infers `integer(T)` and passes that requirement to its callers. The operation writes 1 to the word destination if the lengths and all corresponding elements agree, otherwise 0. Empty slices compare equal. The inputs may overlap. The operation preserves both loans, their storage and allocator state. Editing the lender still requires ending its loans.

Each admitted integer has a unique representation. Native equality compares exactly the initialized elements and skips the memory read for empty or unequal lengths. This rule excludes floating-point values, pointers and record padding. [Overlapping slices](../bench/utf8-mutate/word_equal.vive) · [Typed fields](../tests/integration/packages/record-client.vive)

`bytes.equal out left right` compares the lengths and contents of two byte views and writes 1 for equal or 0 for unequal. Each operand may be read-only, mutable or a quoted byte literal. Empty views compare equal. Overlapping views are valid. The operation preserves the input descriptors and backing bytes.

<a id="packed-word-byte-windows"></a>
#### Reading logical bytes of initialized words

The `WordByteWindow` library record is anchored to an exact shared `slice<word>`. Construction checks the logical byte length against its initialized words, then checks the requested start and count against that logical length. A child window narrows the range and retains the same source, including when empty. A read beyond the child takes the ordinary failure exit even if neighboring bytes are initialized. The first byte of a word occupies its most significant bits. Only complete words wholly inside the window can be lent as a typed slice. Construction, reads, subwindows and searches take shared inputs, including their scalar bounds and search keys. For example, `word_byte_window_find(words view, wanted reverse)` returns the byte offset within `view`. Zero selects forward search and a nonzero `reverse` selects reverse search. A two-byte search returns the first or last neighboring pair wholly inside the window, even when it crosses a word boundary. [Runnable nested window](examples/packed-word-window.vive) · [Rust and Reference checks](../bench/utf8-mutate/README.md)

<a id="scalar-buffer-slice-append"></a>
#### Appending a borrowed slice

`buffer.extend_from_slice dst src` appends the complete immutable `slice<T>` to the live prefix of an exclusive `buffer<T>` when its spare capacity suffices. Both operands must have the same element type. Appending to vacant storage requires permission to copy. Success copies the original bits in order, including floating-point payloads. A short destination refuses with its complete original contents. Neither outcome allocates or changes the source. A view of the destination keeps its root borrowed, so the checker rejects that destination even for an empty view. Elements with an explicit clone or transfer protocol use the corresponding library operation. [Executable example](examples/storage-scalar-slice-append.vive) · [Borrowed-root refusal](examples/storage-slice-append-alias.vive) · [Reference frame theorem](../Vive/Core/Reference/Primitive.lean) · [Scalar and loan probes](../bench/slice-join/bulk/check.py)

<a id="scalar-buffer-extend"></a>
#### Appending an initialized range

`buffer.extend_within buf first stop` appends the original elements in `[first, stop)` to the end of an exclusively held `buffer<T>` whose element permits copying. Both bounds count elements. The operation succeeds if `first ≤ stop ≤ length` and `stop − first ≤ capacity − length`. The source lies entirely in the initialized prefix, and the destination lies in the reserved tail. Success preserves the original prefix, capacity and backing, copies every source bit, and increases length by the copied count. An empty range at the end succeeds, including on a zero-capacity buffer.

On refusal, the buffer and allocator stay unchanged. The caller can reserve space separately. A live resident loan prevents the call. Appending a copy into the vacant tail needs no permission to discard a resident. The Reference rule preserves allocator memory on both exits. Native code checks both extents before writing and uses one `memcpy` for a nonempty range. [Runnable word example](examples/storage-scalar-extend.vive) · [Reference proofs](../bench/scalar-extend/Semantics.lean)

<a id="buffer-contraction"></a>

#### Reducing buffer capacity

`buffer.shrink_to buf floor` requires an exclusively owned `buffer<T>` and a word floor. Its target capacity is `min(old_capacity, max(length, floor))`. A target equal to the old capacity succeeds with the same backing. A smaller zero target releases the empty backing without allocating. For a smaller positive target the allocator can relocate storage or refuse. Success preserves the length, order and ownership of every initialized element. Refusal preserves the original backing, capacity and elements. The reference allocator records a positive allocation attempt even when it refuses. A live loan of a resident excludes the operation.

The ordinary native buffer uses its contraction allocator. The owning Rust-host buffer allocates with the element alignment, transfers the initialized descriptors, then deallocates the old layout. The host provider supplies the layout and allocator behavior. [Reference rules and physical host fixtures](../bench/buffer-shrink/README.md) · [Contraction observations](../../docs/spec/results/core-buffer-contraction.json)

#### Sparse slots

When the storage is a visible field of a shared record, `slots.has`, `slots.len`, `slots.capacity`, `slots.mask`, `slots.find` and `slots.borrow` take a shared reference to the field.

`slots.len`, `slots.capacity` and `slots.has` accept either `slots<T>` or `ref<slots<T>>`. These observations preserve the storage and its residents and may run while read references are live. They do not permit mutation, movement or release of borrowed storage. The deque and linked-list getters return read references to the original resident slots; those references remain tied to their collection or cursor view.

`slots.exchange_field table index field item ?` exchanges a live item with one field of an occupied product in exclusive indexed storage. The field and item types must agree, the product must be open to the caller and the item must be separate from the table. A missing resident leaves both operands unchanged. Success preserves occupancy, the other fields and the backing address.

`slots.find dst cells start limit` reads live sparse storage or its shared view. It returns the first occupied index at least `start` and below both `limit` and capacity, or the original `limit` if there is no such index. Empty, reversed and wholly out-of-capacity intervals therefore return `limit`. It takes the ordinary success continuation, preserves storage and its residents, and borrows or moves no element. Both word bounds are read before writing `dst`, which may reuse either bound's slot; obtaining a resident still requires `slots.borrow`. `IndexedBuffer.findOccupied_spec` proves the reference first-hit and preceding-vacancy property. The [reference and native checks](../bench/slot-search/README.md) retain their separate source and execution scope.

`slots.mask dst cells start` reads live sparse storage or its shared view and returns a 64-bit occupancy word. Bit zero describes `start`; bit `i` describes `start + i` for `0 ≤ i < 64`. Bits at or beyond capacity are zero, including when `start` is wholly out of capacity. The operation takes its ordinary success continuation, writes only `dst` and changes neither storage, occupancy nor residents. It reads `start` before writing the destination, so that slot may be reused. A set bit grants no reference or pointer: a resident still requires `slots.borrow`. `IndexedBuffer.occupiedMask_bit` proves each modeled bit; the [mask fixture and scalar guard-page control](../bench/slot-search/MASK.md) retain their finite native scope.

`slots.move_within cells first stop dest` moves the occupied range `[first, stop)` into the same exclusive sparse backing at `dest`. Both ranges must fit in the capacity. Every source cell must be occupied, and every destination outside the source range must be vacant. Overlap uses the original source order. Cells vacated by the move become empty. Empty ranges at valid positions succeed. An identity move still requires occupied source cells. Success preserves every resident, the resident count, capacity and allocation. Refusal preserves all cells and the allocation. A live resident loan excludes this operation. [Executable example](examples/storage-sparse-move.vive)

`slots.rotate cells first cut stop` exchanges the adjacent occupied runs `[first, cut)` and `[cut, stop)` in their original internal order. It requires exclusive sparse storage and `first ≤ cut ≤ stop ≤ capacity`. Every position in the combined range must be occupied, including when one run is empty. A vacant cell or invalid bound takes the ordinary refusal edge before any write. Success preserves occupancy, capacity, all original residents and every position outside the range. The Reference operation preserves allocator memory on both exits. A valid empty interval succeeds. [Runnable rotation and refusal](examples/storage-sparse-rotate.vive) · [Reference frame and permutation](../bench/deque-contiguous/Rotate.lean)

`owner.grow storage count` extends an initialized word owner and zeroes the added words. `slots.reserve storage count` extends sparse capacity, retaining every occupied index and value and leaving new slots vacant; resident count is unchanged. A count within the old length or capacity succeeds without allocation. A refused growth preserves the original storage. Both operations are rejected while a read span or reference borrows that storage, even for a potential no-op. Native allocation may move the backing; it checks size representability before allocation. `IndexedBuffer.extend_old` and `extend_new` prove preservation and added-cell values for the array extension used by the reference interpreter, not native realloc correctness. The [growth replay](../bench/storage-growth/README.md) checks forced relocation, overlapping occupancy flags and allocation refusal.

The ordinary library procedure `reserve_gap<T> cells count cut`, imported from `std/sparse_gap.vive`, checks `cut` against the old capacity before a no-growth return. It reserves storage, then moves the suffix backward into added or already vacated cells; an empty source continues the loop. Growth preserves the residents' order and count. Invalid cuts or refused allocation preserve the original storage and residents. Live loans prevent mutation. The former `slots.reserve_gap` opcode is not accepted. Native code lowers this body through the ordinary instruction emitter, without a separate C gap implementation. `OwnedSlots.shiftRight_openGap` relates the individual descending moves to the gap model under its premises, without proving native allocation or C-emitter correctness. The [deque-gap replay](../bench/deque-gap/README.md) checks sparse occupancy, wrapped resource order, relocation, refusal and partial effects of a different early-stop loop.

After successful `slots.init cells N ?` with literal `N`, a checker certificate can establish that every cell in the fresh suffix is vacant. A `slots.put cells I item ?` with a literal index in that suffix then has only a successful checked outcome; subsequent certified puts may use strictly higher indices. Allocation refusal still returns the original owners. Every incoming path must preserve the fact. This admits ordinary resource constructors without inserting cleanup or a special constructor opcode. Both reference and native execution retain the individual init/put instructions. [Maintained source and refusal cases](../bench/resource/fresh-suffix.vive)

The [frame analysis](../Vive/Core/CallFrame.lean) considers success and refusal separately. A call preserves a known vacant suffix or cursor hole count if the slot is unpassed, or if every formal receiving it retains the same value on that exit. The analysis follows forwarded arguments and joined worker captures. A shared address read creates a separate descriptor. A refused `slots.put`, `slots.take` or `slots.move` preserves the table. If a callee writes and subsequently refuses, the earlier write still counts. The analysis intersects facts at joins and checks every surviving claim after propagation. Opaque and replaceable bodies supply no new guarantee. An unavailable fact leaves the ordinary refusal edge or native check in place.

#### Compacting a buffer

A `compact<T>` cursor owns the kept prefix and unread suffix of its original buffer. `compact.next cur item` moves the first unread element into a vacant slot and opens one hole for a later keep. `compact.next_back cur item` moves the last unread element into a vacant slot and shortens the live tail. It preserves the kept prefix, any existing holes and the capacity. Either step refuses on an empty unread interval, including after the other end exhausted it. `compact.keep cur item` moves the caller’s item into the first hole. Exhaustion or lack of a hole takes the corresponding refusal edge and preserves both operands. A live loan from `compact.last` excludes advancing, keeping, closing or destroying that cursor.

`compact.open cur vec start` reads a word register or unsigned literal and requires `start <= vec.len`. Success transfers the buffer to the cursor, keeping the earlier initialized prefix and beginning the unread interval at `start`. It preserves the original allocation and capacity and introduces no hole. Refusal preserves the complete incoming frame and allocator memory: `vec` remains live and `cur` vacant. Omitting `start` retains literal-zero opening. An exact literal zero is infallible; other literals and register starts require ordinary checked outcome edges, even when a runtime register happens to be zero.

`Compaction.startAt` supplies separate abstract prefix, content, survivor-order and extent results; `Reference.compactOpen_at` states the exact successful/refused slots and unchanged allocator memory under its live-buffer and readable-start premises. The existing zero-based cursor-bounds certificate applies only to exact literal-zero opening. Other starts retain their checks unless a separate certificate establishes them. The [positioned fixture](../bench/positioned-compaction/README.md) covers owning elements, both ends, invalid positions and retained backing; these model/source facts do not prove the C renderer or allocator.

`compact.len n cur` writes the number of unread elements to the word slot `n`. Both `compact.len` and `compact.last` read a live `compact<T>` or a shared `ref<compact<T>>`. For example, `compact.last item row.items ?` borrows the last kept element of a readable cursor field. A loan returned through a shared cursor keeps its origin. An empty prefix refuses the loan. The count excludes the kept prefix and holes. It decreases after a successful step from either end and equals zero when the cursor is exhausted. Reading it preserves the cursor, its backing and allocator state. The native implementation reads the two bounds in constant time. The Reference model carries one count per cursor and proves that count equals the length of its unread sequence. The [executable example](examples/compact-unread-slice.vive) uses the owned and shared forms to select a one-element view and an empty view at the upper bound.

A borrowed slice of a compaction cursor uses coordinates relative to the unread suffix under [VC-005](#vc-005). The native implementation takes constant time and allocates nothing. A nonempty result points into the retained backing. The current native empty descriptor has a null data pointer. The Reference evaluator materializes the unread sequence before projecting the requested interval. [Slice model and bounds proofs](../bench/vector-cursor-slice/View.lean)

`compact.close vec cur` requires a live cursor and a vacant buffer output. It moves the original buffer to `vec` when the prefix meets the suffix or the suffix is empty. Element order and capacity are preserved. If a hole separates the prefix from an unread element, close refuses and leaves `cur` live and `vec` vacant.

To migrate from `compact.finish`, import the [compaction library](../std/compaction.vive) and call `compact_finish<T> cur vec` with checked outcome edges. It first tries to close. On refusal, its loop carries the unread owners forward with `next` and `keep` and then closes the exhausted cursor. The procedure works for non-disposable elements and makes no allocation. The [model theorem](../Vive/Core/Compaction.lean) establishes that one iteration per unread element suffices to return the kept prefix followed by the unread suffix in order. The [migration example](examples/compaction-finish.vive) exercises a refused close and recovers the original capacity. The interpreter charges fuel for the individual instructions. Native descriptor handling and C rendering have separate [executable checks](../bench/vector-compact/README.md).

The ordinary `vector_remove` procedure opens at the checked selected position, transfers that element through `compact.next`, and finishes with `compact_finish`. The returned owner remains the caller's responsibility. This is library source, not a compiler replacement for a container algorithm; nested owner order and backing behavior retain their [separate component qualification](../../docs/spec/results/core-positioned-placement.json).

The checked optimizer can omit a compaction keep’s vacancy check when every incoming path establishes a hole. A helper can preserve the cursor on one or both ordinary exits. A known write footprint outside the cursor preserves its vacancy count. An instruction without a write summary can preserve the count when its operands exclude the cursor. The transfer applies to every element type. [Vacancy analysis](../Vive/Core/Optimize/Compaction/Vacancy.lean) · [Reference proof](../Vive/Core/CursorVacancy.lean)

#### Removing adjacent duplicates

A shared vector reference can query emptiness or lend a slice of its entire initialized prefix. The slice sees the original residents and keeps its loan from the vector. A mutable vector can deduplicate consecutive residents using either their projected keys or a predicate on the residents themselves. The callback receives the later resident first and the last kept resident second. Mutations made before a refusal remain visible. A successful comparison consumes each duplicate through its settlement policy and preserves the order of survivors. If a callback refuses, the vector receives the still-owned residents in order. Duplicates already consumed stay consumed, and the policy settles any projected keys it still owns. [Vector operations and refusal histories](../bench/vector-dedup-by/README.md#direct-callbacks)

A shared adjacent predicate receives the later resident and the last survivor by reference. Its policy settles each duplicate with `settle_vector_dedup_value`. Comparing a distinct prefix leaves the residents in place. A refused comparison restores the current pair ahead of the unread suffix. A refused settlement has already consumed the duplicate. [Shared vector qualification](../bench/vector-dedup-by/README.md#direct-callbacks)

The concrete Surface word facade selects `vector_dedup<word>`, whose
comparison is word equality, not a user-selected callback. It preserves
the first resident of each adjacent equal run and compacts on the
original backing. `vector_resize_words` and `deque_resize_words` reserve
before filling a larger live extent. Shrinking removes the suffix;
the deque computes the new writes in logical order across any wrap.
The [Core word replay](../bench/sequence-resize/README.md#component-cost)
checks these resize providers separately from the Surface adapters.

#### Disposal and fault cleanup

When a callee faults, it settles the owners transferred to it. The suspended
callers then unwind from nearest to oldest. An `unwind first second` row
immediately before a call or `fault` gives the named places priority, in
the written order. Only live owners retained by that frame participate.

For the remaining owners, read the original checked frame from last to first.
The frame lists expanded signature slots followed by locals in declaration
order. A partitioned record keeps its original position and releases live
fields in reverse field order. For an explicit opening, `unwind first { pair = right left }`
gives `first` priority and releases `right` then `left` at the original
position of `pair`. This position is fixed before optimization. Forwarding,
slot renumbering, shared native storage and helper extraction must preserve
the observed order.

In `unwind { right left } other`, the two retained
fields share the floating-point controls of a single drop. If either
disposer can change the controls and the caller needs deterministic controls,
the caller recovers them before dropping `other`. If a place occurs more
than once in the resolved order, its first occurrence determines which
drop it belongs to. For example, `unwind pair.right pair one` releases
`pair.right`, the remaining live fields of `pair`, then `one`. A field
path can cause the checker to partition a record, as it does for other
field operands. A grouped input such as `a.item` names one slot.
In `unwind a.item.left` only `left` selects a field of that slot.
If field lookup fails during preparation, the error
identifies the procedure declaration. The order row has no opcode and leaves both ordinary
continuations unchanged.

`drop` requires an implicit disposer. Ordinary disposable records release fields in reverse declaration order, and buffers release initialized elements from the end. A resource, or a record/container recursively containing one, has no implicit disposer. An opaque host value gains its disposer only through the matching host grant. A defining module can expose checked transitions that unpack and settle its resource. Disposal requirements propagate through generic calls and all reachable fault-unwind sites, including owned values retained in suspended callers.

After an enabled disposal check and its restriction inference succeed, the declared type at a selected reachable drop, or at a caller slot retained in the recorded unwind inventory outside the transfer list, has a defined `dropParams` summary. Lean proves that no finite path from that slot’s declared type through owned record fields, buffer elements, slots or compact storage ends at a declared resource. The path may revisit the same record with the same type arguments. The checker substitutes the actual arguments into the field types.

A recursive `Node<Ticket>` that stores a ticket has no implicit disposer. A `Phantom<Ticket>` whose only field is a word has an empty disposal requirement. An open type parameter can still contribute a dependency. Grounding that dependency and executing provider cleanup are separate steps. An admitted explicit fault disposes the applicable live values and stops; a scalar native export returns false without publishing its result. This is not cleanup or protocol-completion assurance for arbitrary foreign traps.

At a reachable generic call, successful disposal inference gives a defined summary for each actual type bound to a required callee parameter. Each dependency that names a caller parameter appears in the caller’s inferred row. This holds when the call narrows a byte view. A resource in a specialized type either was already present in its owned structure or entered through an owned parameter. If each actual bound to a required name in the caller’s row has no finite owned path to a declared resource, Lean proves the same for the callee argument after the caller’s simultaneous substitution. A phantom type argument can therefore be a resource without imposing a disposal requirement.

For a finite chain of ordinary calls from a monomorphic entry, this condition follows through every edge. Lean checks the reachable call, its bindings and the selected instance. With distinct scoped procedure names, each instantiated drop and each caller slot retained at a fault in that chain has no finite owned path to a declared resource. This proof covers ordinary calls whose selected instance is the declared callee.

#### Proofs about disposal after method selection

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

Traversal starts at monomorphic source entries and the concrete calls
needed to verify scalar reads in generic bodies. Lean proves that a
successful traversal returns exactly the instances reachable from
those roots through selected callees. Each instance appears once,
even when paths share a callee or form a cycle. Each selected default
receives its concrete slot types and disposal check without a separate
assumption that the tuple was visited.
[Concrete source paths](../Vive/Core/Disposal/InstanceReach.lean) ·
[Cycles and first refusal](../bench/static-methods/Reach.lean)
[Name allocation and lookup proof](../Vive/Core/Disposal/Issued.lean) ·
[Name collision exercise](../bench/static-methods/Aliases.lean)

#### Keys and ordering

Words, fixed-width integers, integer intervals, owned word arrays and ordinary records composed of key types satisfy the built-in key contract. Resources, opaque host values, borrowed views/references and buffers/sparse storage do not. `value.cmp` returns 0, 1 or 2 for less, equal or greater. Integer order follows the declared sign and width. Owned word sequences compare lexicographically and records compare fields in declaration order. Equality, hashing and ordering observe contents even for key-admitted private ordinary records. Privacy controls representation access, not confidentiality against these key operations. The deterministic hash is not a keyed hostile-input hashing guarantee; there is no user-defined equality/comparator hook.

A field marked `order` participates in shared lexicographic comparison in declaration order. A record or resource with marked fields admits `ref.cmp` when each selected field admits borrowed ordering. Unselected fields can contain an unsettled resource. For example, `record Job<K,V> value:V order rank:K` compares only `rank`. A structural key satisfies `T:ord`. Explicit ordering alone does not grant hashing, structural equality, owned `value.cmp`, a disposer, or public access to a private field. The derived comparison must pass the existing non-faulting check. [Priority and custody example](../bench/borrowed-order/priority.vive)

Before interpretation or native emission, the compiler derives checked integer, owner and record workers. Record traversal follows the concrete field layout. A scalar integer contributes one 64-bit word to the hash, sign-extended for a negative value. For an integer or a reference to one, a single worker folds the word into the seed and applies the finalizer. For a reference to an owner or a record, the hash worker calls the fold for its concrete type. Each requested operation and type produces one worker. Comparing a slot with itself takes one instruction and requests no worker. On words, `value.eq` and `value.cmp` are also single instructions, including in generic procedures specialized at `word`. The equality guard reads both inputs and preserves them on either exit. Normal returns restore owned fields, including both equality outcomes; an explicit fault follows disposal instead. `ref.hash`, `ref.eq` and `ref.cmp` read referenced keys without moving them, and their derived expansions must be non-faulting. Referenced hashing uses the same owner-length, word and record-field stream, seed and finalizer as owning hashing. A library can project and compare the key of an entry with an unsettled payload without making that payload a key or disposable. The interpreter charges the derived instructions, including traversal. Every generated instruction has a location in its worker. No generated worker contains an explicit fault row. This guarantee does not establish native correctness.

The [structural key reader](../../proofs/lean/ViveProofs/Libraries/StructuralKeys.lean) verifies each requested worker retained by specialization. Its contract assumes the declared Reference input shape and word-sized lengths for the owners it reads. Each checked worker terminates, restores its operands and preserves memory. For a structural key, a three-way comparison ties exactly when equality succeeds and the two operands emit the same sequence of hash inputs. This sequence includes each owner’s length before its contents. Owning and borrowed hashing return the same seeded fold and final mix. Borrowed comparison of a resource visits its marked fields in declaration order. [Checked clients](../../proofs/lean/checks/StructuralKeys.lean)

At an original key instruction, the [local effect theorem](../../proofs/lean/ViveProofs/Libraries/StructuralKeys/Sites/Model.lean) identifies the chosen edge and the contents of every authored slot. This covers both immediate self-comparisons and the generated worker calls. Hashing a word into the slot containing that word saves the input in a temporary after the original frame. Its hash uses the old value. The selected worker reaches the aligned continuation with precisely the modeled values and memory. [Source position and remaining execution](../../proofs/lean/ViveProofs/Libraries/StructuralKeys/Sites.lean)

#### Searching and sorting slices

A shared slice exposes its emptiness and borrows its original first or last resident. Both endpoint queries refuse on an empty slice. A projected-key binary search compares borrowed keys and advances the pending probe for the same slice. [Slice endpoints](../std/slice.vive) · [Search protocol](../std/slice_search_by.vive)

The [shared slice library](../std/slice_match.vive) supplies membership, prefix and suffix tests, prefix and suffix stripping, and a nondecreasing-order check. The first five use the element’s checked key equality. The order check uses borrowed comparison. A successful strip returns a shared remainder anchored to the data slice, including an empty remainder. A mismatch refuses before opening the result. [Loan rules](#vc-005)

A lexical mutable child can use its element type’s declared order. `slice_sort` is stable. `slice_sort_unstable` sorts in place. `slice_select_nth_unstable` places the element of the requested zero-based rank in its sorted position and partitions the child around it. An out-of-range rank refuses before moving any resident. Each move carries the complete resident, including owned fields outside the ordering projection. The sibling retains its original order. [Library](../std/slice_natural_order.vive) · [Executable example](../bench/slice-bound-sort/natural-order.vive)

The [resident worker proof](../../proofs/lean/ViveProofs/Libraries/Resident.lean) covers `slice_sort_unstable` and `slice_select_nth_unstable` at their selected Reference call frames. The window lies within the initialized buffer and has representable element indices. Natural ordering requires typed elements and word-sized lengths of owners in the ordering projection. A supplied read-only comparator can refuse after exchanges. In both outcomes the complete residents form a permutation inside the selected window. The exterior, capacity and memory are preserved.

For `slice`, `slice_match` and `slice_search`, the [public inventory](../../proofs/lean/ViveProofs/Libraries/Slices.lean) links each original declaration to its selected Reference worker. Valid views have representable bounds and initialized backing in the selected interval. Structural comparison uses the declared key and its typed fields. Membership, prefix and suffix tests compare the selected keys, including overlapping intervals. Stripping returns the exact anchored remainder on a match. Ordered search on a sorted view returns the first qualifying position, including the insertion position when a key is absent.

For `slice_sort` the natural worker terminates successfully for every allocation policy, given a valid typed window and representable lengths in its projected keys. It produces a sorted permutation of whole residents with ties in source order. `slice_sort_by` uses a terminating read-only comparator with the exact three-way code or a permitted refusal. On refusal the buffer remains a permutation with ties in their original order. If a large sort has both scratch grants, a comparison refusal preserves the entire original array. Short mixed runs and denied scratch requests select an in-place merge. All paths restore held capacity and account for the precise scratch owner identities. [Stable sort](../../proofs/lean/ViveProofs/Libraries/Resident/Stable/Contract.lean)

For a borrowed `mutview<T>` with a declared order, `view_sort_unstable(rows)` sorts in place. Each exchange reads and validates both elements before writing either value. Ranges of up to 16 elements use insertion. For a longer range, the shared routine recognizes nondecreasing input, reverses nonincreasing input, and tries a bounded insertion pass on mixed input. At index `i` it allows up to `8 + floor(i/16)` exchanges in that pass. If the next exchange exceeds the credit, the routine partitions around the median of the first, middle and last elements. It recurses on the shorter side, continues on the longer side and uses a heap once a path exhausts its initial budget of `2 * floor(log2(n))` partitions. It uses the view’s existing storage. A refused read may leave earlier successful swaps visible. [View sort](../std/view_sort.vive) · [Shared routines](../std/indexed_sort.vive) · [Typed record client](../tests/integration/object_views/access.vive)

The [sort reader](../../proofs/lean/ViveProofs/Libraries/IndexedSort.lean) derives the declared key fields from the selected nominal type and checks their generated comparators. For a backed view of representable length and a certified comparator, sorting succeeds exactly when the view has at most one element or all its elements can be decoded. Both outcomes preserve a permutation of the complete decoded values and the positions of malformed elements. The result is ordered on success. For `order_rows` the key is the pair `(page, line)`, and the restricted `stamp` travels with its record. The byte-view caller first checks capacity and alignment. These guarantees apply to the expanded source and callable Reference execution. [Record client](../tests/integration/object_views/access.vive)

The [cached-key slice helpers](../std/slice_stable_by.vive) bind `cache_key<P,T,K:ord>`. Projection runs at most once per resident; a child of length zero or one requires none. `slice_sort_by_cached_key` uses normally disposable keys. `slice_sort_by_cached_key_with_settlement` instead binds `settle_cached_key<P,K:ord>` to a procedure that consumes its key on both ordinary exits. It settles every acquired key even if one settlement refuses. Both variants finish key disposal or settlement before the first resident moves. Projection, scratch-allocation and settlement refusal preserve the original child and encounter order. These are ordinary library calls under the existing static binding, borrow and outcome rules. The key needs borrowed ordering, without a structural-key requirement. [Independent Rust, ownership and allocation checks](../bench/slice-bound-sort/README.md)

The generic planner’s Reference theorem starts with a valid typed window, a checked ordering of its keys and a terminating projection method that preserves the policy and borrowed resident. The projection may change memory. The result records one call for each visited resident, stopping on refusal. With settlement, a terminating method consumes every acquired key in reverse order, including after an earlier decline. Successful sorting uses the keys in that history and preserves tie order. A relation identifying a fixed key order on residents transfers the result to that order. [Generic planner and settlement](../../proofs/lean/ViveProofs/Libraries/Resident/Cached.lean)

A `word` key selects the specialized planner. A monotone sequence needs an empty owner. For a mixed sequence, the worker measures two maximal runs, reversing only strictly descending runs. If they cover the entire input, it merges them with a single request for `n` indices. Otherwise it requests `2*n+256` words, refusing if the size is unrepresentable or allocation declines. The two index regions alternate as source and destination. Each byte pass visits the indices in their previous order, from the least to the most significant byte, and skips a byte exactly when it is constant across the keys. The result is a permutation sorted by the full unsigned word, with ties in original order. The public `slice_sort_by_cached_word_key` forwards to the selected worker. [Word-key planner](../../proofs/lean/ViveProofs/Libraries/Resident/Cached/WordPlanner/Worker.lean) · [Radix passes](../../proofs/lean/ViveProofs/Libraries/Resident/Cached/Radix/Worker/Passes.lean)

#### Vectors, deques, lists and heaps

The source libraries provide `Vector<T>`, `Deque<T>`, `HashMap<K,V>` and `HashSet<K>`. A map/deque open operation moves an item out while a private ticket owns the temporarily inaccessible container state. Close restores it without a raw borrowed reference. Failed growth preserves custody. The [vector](../std/owned-vector.md) and [collection](../std/owned-collections.md) APIs define their concrete signatures and outcome policies. The owned-storage/slots Lean models prove ownership properties separately; checker/native refinement is not proved by those models.

Deque and linked-list membership compare a shared key with residents under structural equality. Deque lookups, searches and runs keep the parent view read-only. Advancing a shared iterator edits the cursor. Reading its length preserves both inputs. Projected binary search returns a matching position or an insertion position. Its policy can keep state across probes. Keys with an explicit disposal duty use `deque_binary_search_by_key_with_settlement`, which consumes each projected key before the next probe. Both ordinary exits return the policy. [Deque search](../std/deque_search.vive)

The ordinary [deque iterator library](../std/deque_into_iter.vive) moves a `Deque<T>` into `DequeIntoIter<T>` and preserves its original backing and remaining interval. `deque_into_next` and `deque_into_next_back` remove from opposite ends; an empty removal retains the iterator. `deque_into_remaining` returns the remaining deque, and `deque_into_release_empty` consumes only an empty iterator, returning it unchanged on refusal. Element disposal and explicit-resource duties still follow the checked type; this library adds no primitive iterator opcode.

The separate [borrowed iterator libraries](../std/borrowed-iteration.md) retain an exact shared collection view under VC-005. Vector and deque iterators support both ends of one remaining interval and report its length. Hash-map and hash-set iterators report the remaining occupied entries and return resident references in physical table order, without a stable iteration-order promise. Iterator advancement does not move the collection's keys or payloads. Outstanding item loans retain their collection view independently of the iterator. A shared HashMap cursor can yield pairs, keys or values in the same physical traversal order. The projection’s type determines which field it yields. Cloning copies its current position and remaining count. Both cursors and their yielded references retain the same map origin.

[`LinkedList<T>`](../std/linked-list.md) supplies an anchored `ListIter<T>` whose front and back follow logical node links and share one exact remaining count, including after arena-slot reuse. Its resident references retain the list view independently of the iterator. The ordinary [`ListIntoIter<T>`](../std/list_into_iter.vive) instead owns the list: each successful front/back step transfers one element, and an exhausted step retains the iterator. `list_into_remaining` returns the original arena and remaining nodes; `list_into_release_empty` consumes only an empty iterator and preserves a nonempty one on refusal. Disposable elements may be dropped; unsettled resources still require explicit settlement or transfer. These are checked source libraries, not new iterator instructions or a Surface collection connector. The map reader separately uses `slots.find`; the hash-set reader retains its existing scan.

[`vector_push_reserved`](../std/owned-vector.md#choose-an-edit)
appends one item without allocating. On refusal the prefix is
unchanged and the caller receives its item back.

For [reserved writes](../std/owned-vector.md#append-or-overwrite-a-range),
the start must lie within the live prefix or at its end. The source
length must fit in the remaining capacity from that start. On success
the length becomes `max(old_length, start + count)`. Existing elements
outside the write remain live. Either failed bound leaves the vector
unchanged. The library uses the ordinary checked buffer operations.

Ordered vector insertion and removal are library algorithms over checked element transfers. `vector_insert` checks its index before growth; `vector_insert_reserved` refuses a full buffer without allocating. `vector_remove` preserves the remaining order and returns the original resident. Refusal preserves the vector and the incoming/vacant item slot. The former `buffer.insert` and `buffer.remove` primitive spellings are not accepted; import `std/owned_vector.vive` and call these procedures instead. The library has no C insertion/removal helper. The transferred item requires its own slot even when it holds the same word as the index.

The library also provides word-span search, checked vector reversal/rotation, a full-key maximum heap and `vector_stable_sort_by_key<K:key,V>` over `KeyValue<K,V>`. Stable sorting compares only `K`, preserves the input order of equal keys and moves complete entries without requiring a key or disposer for `V`. Empty, singleton and already sorted vectors allocate no scratch. Otherwise both scratch allocations precede payload rearrangement; refusal of either preserves original order and ownership. A private index permutation is applied with checked resident swaps. This is not recovery from arbitrary corrupted internal state.

The heap stores residents in a dense buffer and ends read loans before swaps or backing growth. Editing its root transfers the item and a `HeapRootEdit<T>` ticket to the caller. Closing the edit fills the vacancy with a replacement and repairs heap order. Popping the edit repairs the heap without the removed root. Failed growth retains the heap and incoming item; equal-key extraction order is unspecified. Its full-key and fault/disposal requirements remain, so it does not admit arbitrary nondisposable payloads merely because stable sorting does. These APIs retain separate source, runtime and performance evidence.

#### Ordered maps and sets

The ordinary B-tree map and set libraries use `K:ord` for ordering. A record or resource may select only its order fields while other fields retain their ownership duties; equal order fields identify the same entry. On a duplicate, `btree_try_insert` and `btree_set_try_insert` preserve the resident and return the incoming key. An occupied `btree_entry` disposes of its incoming candidate and therefore also requires an implicit disposer.

On a hit, `btree_entry_recover_key` returns the incoming key and resident value while the occupied ticket keeps the resident key. On a miss, its vacant ticket owns the incoming key. A caller can use this entry with a key that requires explicit settlement. A borrowed query of the resident key type can remove the original pair (`btree_remove_entry`), or return its value and dispose of the resident key (`btree_remove`). Value-only removal requires an implicit key disposer. Ordering grants neither hashing nor disposal. The valid-tree and lawful, stable-order premises still apply. [API contract](../std/btree.md) · [Projected-key workload](../bench/btree-order/README.md)

The selected `btree_entry_recover_key` searches the original nodes and slots of a valid tree. A hit moves the resident payload out, leaving its original key and the cleared slot in the occupied ticket. A miss identifies the leaf insertion point at the query’s lower-bound rank, or the unallocated root of a fresh empty tree. Closing the occupied ticket restores the original key with the supplied value in its own slot. The tree has the same balanced shape and order, with exactly that payload replaced. Closing a vacant ticket returns the original tree and its candidate. [Ticket proof](../../proofs/lean/ViveProofs/Libraries/BTree/Entry/Ticket/Recover.lean) · [Replacement](../../proofs/lean/ViveProofs/Libraries/BTree/Entry/Replace/Shape.lean)

`BTreeMap` provides borrowed bounds, double-ended ranges and a one-path directional reader; `BTreeSet` projects borrowed bound keys. Bounds select inclusive or exclusive endpoints under the collection's lawful, stable key order and valid balanced-tree invariants. Range ends share stable resident handles: alternating ends yield the final member once, then remain exhausted. Nonempty trees refuse reversed bounds and equal bounds excluded at both ends; empty trees admit those bounds as an empty range. Construction refusal releases acquired scratch while retaining the map. An empty range may retain its allocated traversal stacks until it is dropped; closing a reader releases scratch, not the resident payloads or map. The [bound](../bench/btree-bounds/Bounds.lean) and [range](../bench/btree-bounds/Range.lean) models have separate ordering and stable-handle premises. They do not prove the source traversal or C renderer. The current reader can treat an internal traversal refusal as exhaustion; it supplies no corrupt-tree diagnosis or repair guarantee.

The selected Reference lookup, bound and extremum workers terminate on a valid balanced degree-five representation. Its separator ranks describe strictly ordered key-value pairs in distinct live slots. Lookup borrows the unique tied key, its payload or its whole pair. A bound borrows the closest eligible resident in the requested direction, using any nonzero flag for exclusive or reverse. The extrema borrow the first or last rank from a single spine. All these readers preserve the map and memory and refuse with a vacant result for absence. The representation is a premise at the start of each query. [Source-linked readers](../../proofs/lean/ViveProofs/Libraries/BTree.lean)

The selected shared range starts at the two cuts determined by the caller’s key bounds. The interval contains exactly the residents satisfying both bounds, with nonzero flags selecting exclusion. Reversed bounds or doubly excluded equal bounds are accepted for an empty tree and refused for a nonempty tree. Each end of a nonempty tree requests two words per level. Refusal of the second allocation retires the first path. Any sequence of front and back reads borrows the selected pairs once in the requested order and leaves exactly the intervening ranks. Further reads of an exhausted range refuse and preserve its state. Cloning copies both active paths, with the original preserved on both exits. These statements use the same initial representation and key-order premises as lookup. [Range history](../../proofs/lean/ViveProofs/Libraries/BTree/Range/History.lean) · [Bound admission](../../proofs/lean/ViveProofs/Libraries/BTree/Range/Both/Worker.lean)

The consuming iterator transfers the original sparse residents in key order. After any mixture of front and back reads, the occupied slots contain exactly the unread rank interval. A projected key or value iterator drops the other component on each successful read. Closing retires each remaining key and then its value in ascending rank order before releasing the backing allocations. Reuse retains the allocations and initializes an empty tree, with space for a 40-word node when allocated. These proofs assume a valid degree-five tree and its ordered slot representation on entry. The authored catalogue selects the certified public map and set operations from their declarations at concrete type arguments and checks their selected bodies. [Transfer history](../../proofs/lean/ViveProofs/Libraries/BTree/Into/History.lean) · [Projected reads](../../proofs/lean/ViveProofs/Libraries/BTree/Into/Projection/History.lean) · [Catalogue](../../proofs/lean/ViveProofs/Libraries/Authored/Catalog/Ordered.lean)

Shared set ranges use the same two key cuts as map ranges. A set, pair, key or value iterator borrows the designated field from its original resident, visiting the unread interval from either end. A sized iterator’s count equals the interval length, including after mixed reads and cloning. Given two valid balanced sets with the same structural key order, `btree_set_is_subset`, `btree_set_is_superset` and `btree_set_is_disjoint` terminate and preserve both inputs. Sizes or endpoint comparisons can settle the relation directly. An unresolved pair uses one smaller-set traversal and repeated lookups if its size is at most one sixteenth of the larger one. Otherwise two cursors merge the ordered streams. A denied path grant refuses, retiring previously acquired paths in reverse order. On success the Boolean result is `true` exactly when the relation holds under order equality. [Iteration history](../../proofs/lean/ViveProofs/Libraries/BTree/Shared/Method.lean) · [Selected query](../../proofs/lean/ViveProofs/Libraries/BTree/Relations/Query.lean)

`btree_read_try_clone` copies a reader's remaining position on the same map view. An active reader keeps its direction. `btree_set_algebra_try_clone` copies an algebra cursor on the same ordered pair of set views. The original and its copy advance independently. If a stack allocation fails, the original remains usable and the call returns no copy. A fully exhausted position needs no new stack. [Cursor APIs](../std/btree.md)

`BTreeSet` also provides `btree_set_range_all`, `btree_set_range_from`, `btree_set_range_to` and `btree_set_range`. Its private range wraps the map range through the set's fixed `map` field under VC-005. `btree_set_range_next` and `btree_set_range_next_back` share one unvisited interval and stay exhausted after meeting. A returned key remains tied to the shared set view and may outlive the range while that view stays live. Opening can refuse allocation while retaining the set; advancing reuses the two traversal stacks. The same endpoint and valid-tree premises apply. The typed hash-map iterator instead scans occupancy groups with `slots.mask` and `ctz`, retaining an exact remaining count and obtaining residents through ordinary checked borrows. These library changes establish no later-source timing result. [Set range API](../std/btree.md#shared-set-ranges) · [Mask study](../bench/slot-search/MASK.md)

The ordinary `btree_set_union`, `btree_set_intersection`, `btree_set_difference` and `btree_set_symmetric_difference` procedures borrow two sets and open a `BTreeSetAlgebra<K>@a&b` position. Opening may refuse, preserving both source views and leaving the position vacant. Under the same valid-tree and stable-order premises, `btree_set_algebra_next` visits the selected keys in ascending order, returning a reference to an original member with possible origins `@a|b`. Keys equivalent under `K:ord` form one set element, even when their unselected payloads differ. Exhaustion preserves the position and remains exhausted. Dropping the position releases its traversal state without consuming either set; a returned member may remain live while both root views remain live. [Source and independent sequence checks](../bench/btree-set-algebra/README.md)

The selected set-algebra readers have a finite Reference history for every valid input position. Its list of original resident keys is strictly increasing and contains exactly one representative of each selected order class. The lower and upper hints bound its length, with representable word results when the original sizes together fit a word. Cloning creates a position with the same remaining classes and bounds, including a fully exhausted position. The allocation proof follows both path requests and retires a granted first path on a second denial. [History](../../proofs/lean/ViveProofs/Libraries/BTree/Algebra/History.lean) · [Clone](../../proofs/lean/ViveProofs/Libraries/BTree/Algebra/Clone/Worker.lean) · [Bounds](../../proofs/lean/ViveProofs/Libraries/BTree/Algebra/Hint/Worker.lean)

The [consuming ordered iterators](../std/btree.md#consuming-iteration) move a `BTreeMap<K,V>` or `BTreeSet<K>` into an opaque `BTreeIntoIter<K,V>` or `BTreeSetIntoIter<K>` resource, reusing its backing storage. Under the valid-tree and stable-order premises, `*_into_next` and `*_into_next_back` transfer each original entry or key once from either end; `*_into_len` reports the exact unvisited count, and both ends remain empty after meeting. Conversion and advancement allocate no new storage.

A plain `drop iter` is rejected. The named `*_into_drop` disposes of the remainder in ascending order, dropping each map key before its value, and requires ordinary disposers for those types. Values with explicit settlement duties must instead be transferred out with those duties; the caller or next owner remains responsible for them. `*_into_release_empty` requires only that no entries remain in the iterator, independent of when transferred values are settled or passed onward. A nonempty release refuses and retains the iterator.

HashMap and BTreeMap consuming projections transfer the original selected key or value and dispose of its partner on each step. The discarded field must admit implicit disposal. An ordered projection shares one remaining sequence between front and back. Either collection can recover the unread pair iterator, including after an empty-only release refuses.

The [shape and rank model](../bench/btree-into/Shape.lean) bounds both stacks under the degree-five minimum-occupancy and reserved-capacity assumptions. Its transfer result additionally requires unique resident slots and a nonempty remaining interval. These results do not prove the source tree implementation or native renderer; the retained functional and timing evidence has its own source and toolchain scope.

#### Packed byte keys

`map_put_bytes` packs a borrowed byte key and transfers the value according to `map_put`. Refusal preserves the offered value and releases any packed key. `map_copy_bytes` duplicates the resident value from a borrowed byte query, with no loan on the map in its result. A miss leaves the result vacant. The `std.map` module exposes these operations as `put_bytes` and `copy_bytes`. Its `get_bytes` returns a reference tied to the map.

`map_get_key_value_bytes`, `map_get_bytes` and `set_get_bytes` query stored `PackedBytes` keys using a borrowed byte view or a checked interior call window. The returned references depend on the collection, not the temporary query, so the query can be reused after the call. These ordinary library procedures allocate no query key; exact byte equality resolves matching full hashes. An invalid window takes the normal refusal edge before the callee runs. This is a concrete library API, not a general heterogeneous-key trait or a new Surface connector.

A mutable map or set can also remove an entry using an independently borrowed key or byte window. On a hit, `map_remove_entry` and `map_remove_entry_bytes` transfer the original key and value. The value-only forms dispose of the resident key. Set take transfers the resident, and set erase disposes of it. A miss preserves the collection. A query still borrowed from that collection cannot supply the exclusive removal call.

`packed_write key out offset` copies a valid borrowed `PackedBytes` value into a mutable byte view in byte order, including only initialized bytes from its final partial word. It checks the complete destination range before writing; an insufficient destination or invalid offset refuses without changing it. Later admitted writes retain the ordinary visible-prefix rules if an internal operation fails. This ordinary source procedure adds no byte opcode, owning transfer or automatic Surface codec. The [reference replay](../bench/packed-bytes/WriteReference.lean) and [native controls](../bench/packed-bytes/check_write.py) retain their own execution scope.

## Scoped work and observations

<a id="vc-008"></a>
### VC-008 - Scopes own child work

A fallible `parallel` names five continuations. Four describe the possible pairs of worker outcomes. The fifth handles a launch refusal before either worker starts. A total `fork` has no ordinary unstarted outcome. The Reference interpreter enters both workers for a total `fork` even when its launch policy refuses fallible `parallel`. Each started worker can publish distinct owners on success and refusal. Grouping continuations requires valid custody on every incoming path. Workers may recurse. Writes before launch happen before a worker runs, and worker writes happen before the parent resumes after join.

A graph supplied through `Compiler.fromFiles` with a program transformation must satisfy the slot conditions at the physical unstarted successor as well as the start successor. The unstarted edge carries the incoming state, including vacant results. An authored total fork directs both edges to the first worker. A transformed gate that jumps directly to a return requiring the workers’ results fails definite-initialization checking. [Refusal edges](../Vive/Core/Check/Refusals.lean) · [Typed dispatch](../../proofs/lean/ViveProofs/Execution/Image.lean)

Surface [matches both exits](../../surface/spec/SPEC.md#join-two-procedures) by mapping each tag pair to one of these continuations. A pattern binds the result slots directly, including a taken input returned in its original slot.

In the [two-worker example](examples/storage-parallel.vive), each worker adds one to its input. Starting the workers with 7 and 11 gives 8 and 12, so the joined branch returns 20. If the launch is refused, the parent receives its original inputs and returns `7 + 11 = 18`. The other three continuations share a label because the parent returns `err` when either worker refuses.

| Continuation of `parallel` | Left frame available to parent | Right frame available to parent |
| --- | --- | --- |
| `both` | `ok` | `ok` |
| `left_only` | `ok` | `err` |
| `right_only` | `err` | `ok` |
| `neither` | `err` | `err` |
| `unstarted` | Input frame | Input frame |

#### Joined workers in typed storage

A storage procedure can write `parallel left args | right args -> both left_only right_only neither unstarted`. Each arm names a procedure. A worker may be defined in Vive or supplied by a foreign declaration with the concurrent-call contract in VC-013. The checker applies each procedure’s existing argument types, ownership rules and two exit summaries.

An explicit `parallel` arm names its slots directly. In `parallel inc with result | idle -> ...`, `with` and `result` are slot names. An omitted operand list uses the worker’s leading formals. An explicit `-` supplies zero slots. Grants may accompany it on either side. A grant-only arm also supplies zero slots. An empty list after `with` in a fork or dispatch supplies zero slots. An indexed call can select a qualified target and pass literals, fields or windows in its ordered list. A `fork` has one `with` after its two targets and assigns its written slots to the two partitions, including names such as `with` and `else`. [Binding proof](../../proofs/lean/ViveProofs/CoreSyntax/Ebnf/StorageCall/Parallel/Binding.lean)

A grant written in either arm of `parallel` asserts part of the cut derived from the worker signatures. Write `@tx` or `@rx` on the arm that receives that endpoint. For publication or transaction, write one selector such as `@txn:left` on either arm to assert the allocation for the whole gate. The corresponding library must be imported. The checker rejects unknown grants, duplicates and assertions that disagree with the actual cut. Every class omitted from both arms keeps its inferred allocation. `fork` uses its complete authored cut. [Admission theorem](../../proofs/lean/ViveProofs/CoreSyntax/Protocol/Parallel/Admission.lean)

Worker arguments occupy distinct physical slots within and across arms. Surface snapshots each repeated scalar read, including repeated word literals, even when the worker is certified read-only. For a repeated immutable view input, Core gives each additional reader a descriptor of the same storage. Surface lends [local views, references and whole arrays](examples/worker-tail-readers.vive) before the gate, including lexical captures. Each additional reader gets a separate slot. Surface also reserves an independent vacant result slot for each `_` before launch. Edits and transfers require disjoint storage.

For an explicit Surface join, the caller acquires both workers’ windows
together before dispatch. For nested fields, the caller projects each
shared writable array once and grants the child windows from its
descriptor. Private inputs requiring disposal get a checked
`drop` on each edge where they remain live. A refused launch leaves all
inputs live. A named transfer follows the worker’s declared exit mask.

Each of the first four labels receives the precise combination of successful and refused worker outcomes. The fifth label receives the incoming state if dispatch cannot start. [Runnable example](examples/storage-parallel.vive) · [Overlapping captures are rejected](examples/storage-parallel-overlap.vive) · [Native worker observations](../../docs/spec/results/core-joined-workers.json)

A worker may take either ordinary exit. A worker that can reach a fault or a foreign leaf lacking the concurrent-call contract is rejected. The reference machine can follow each worker in order or select the untouched launch-refusal edge with its dispatch policy. Native emission starts the right worker on a pthread, runs the left in the caller, joins the child and then selects the continuation. There is no author-visible job handle that can outlive this operation. [Worker outcomes and nested dispatch](../bench/concurrency/owned-channel/Reference.lean)

#### Moving and sharing worker inputs

A generic launch requires that its selected worker cannot fault or reach a foreign provider without a concurrent-call contract. A declaration query can expose `workerSafe` and the procedure's type arguments, or an opaque `selectedCall` for a private selection. Each concrete instance discharges the duty. An unrelated method implementation cannot disqualify a safe selection. Shared reference and slice elements require `sharedElement`. Core scalars include booleans, octets, words, fixed or refined integers, `f32` and `f64`. Captured places undergo the same checks as explicit worker arguments. A closure environment can move to a worker when each capture is mobile.

Sharing and transfer have separate requirements. Core follows the reachable fields and elements of ordinary records, variants, arrays, cells, buffers and sparse slots. Each must support the requested permission. A private type or resource can opt in with `derive share` for immutable access or `mobile` for transfer. The checker still examines its fields. Opaque host storage, custom allocators, untyped owners and anchored positions do not qualify for shared reads. A parameter that contributes no resident field imposes no duty.

Two distinct local references may borrow the same shareable record. Neither worker may edit or take the borrowed place. Both loans last through the join and can end on the unstarted edge. [Executable example](../../core/std/tests/sync/results.vive)

At dispatch, a mobile value’s full custody belongs to its worker. Words, floating scalars and primitive owners can move, as can buffers and indexed storage of mobile elements. A public structural record can move when its actual fields can move. A mandatory resource, opaque record, or opaque or sealed variant also requires an explicit `mobile` declaration. All payload types of all cases must permit transfer, even if the active case has no fields. Those custody transfers exclude opaque host owners, borrowed or anchored views, paired fields and nonmobile runtime fields. A phantom argument with no runtime field contributes no transfer obligation. Generic workers and private transports propagate only the type arguments they require, including through mutually recursive calls. A thread-affine value may be created, used and settled entirely within one worker. [Mobile and affine controls](../bench/concurrency/mobile-buffer/admission.py)

A worker may borrow a live view parameter of the enclosing procedure until both workers join. This includes `span`, `bytes`, `mutbytes`, and a shared `ref<T>` or `slice<T>` when `T` permits sharing. A worker call may repeat an immutable input within one arm or across both arms. This applies to `span`, `bytes`, packed byte views and `view<T>`. A worker can also borrow a local range of any of these views until the join. The extra captures preserve the input’s descriptor and element type. An owned value or a writable view needs an exclusive slot. [Shared read example](examples/worker-shared-bytes.vive) · [Rejected shared write](examples/worker-shared-write.vive)

A word span is read-only. Two readers may overlap, including two word spans over one owner. Every mutable byte range must be disjoint from the other arm’s accesses. The host entry checks word spans in bytes when comparing their extents. The enclosing frame keeps the backing alive until the join. An ordinary call can check byte windows before dispatch or lend a mutable input to a read-only byte formal. It can also lend overlapping views of a local vector to a helper whose inputs remain live through the join. An ordinary byte-view formal retains its descriptor on both exits. A worker may therefore borrow a live local byte view through the join. Its parent remains borrowed, including while the sibling runs. Eligible local references and slices can also enter a worker directly. [Joined byte and word views](../bench/concurrency/joined-bytes/fill.vive) · [A vector slice and a reference to the same element](../bench/concurrency/joined-scalar-views/vector.vive)

Each copyable capture gets an independent snapshot of its active value. A Surface task can share the same incoming readonly Bytes with its peers. For a Words input, Core opens a loan for each reader and retires the loans after the join. An ordinary edit binding cannot gain shared task authority by being passed as a readonly formal. The host must keep shared backing valid and unmodified during execution. [Word frame evidence](../../surface/tests/concurrency/word-frames/STATUS.md) · [Word captures](../../surface/tests/concurrency/word-captures/README.md) · [Exact-root checks](../../surface/tests/concurrency/readonly-byte-workers/STATUS.md#readonly-root-admission-replay-2026-11-24)

Disjoint windows of byte or typed views separate access to their underlying bytes. Repeated uses of one descriptor still share its auxiliary stack of saved words. Every receiving formal and its selected callees must leave that stack untouched. This includes saving, restoring, moving and bulk cleanup. A generic call can leave a `sharedBank` requirement for each shared argument. Core checks the selected implementation at instantiation. A separately compiled worker publishes the argument positions whose stacks may change. A worker can still use its own private stack while sharing a caller's view descriptor.

The sharing requirement propagates through ordinary and mutually recursive calls. For example, `T:key` supplies value equality for a vector, while a parallel read independently requires `sharedElement` on `T`.

Core uses a worklist to propagate worker and other generic requirements through the call graph. Lean proves that a successful result contains exactly the facts reachable from its seeds. It also proves that a finite closed set of successful transfers suffices for the worklist to finish. Each call substitutes actual types and checks the resulting predicate. The [shared-element predicate](../Vive/Core/Requirements/Predicate.lean) checks the concrete type’s permission for shared access. [Worklist proofs](../Vive/Analysis/Reachable.lean) · [Requirement closure](../Vive/Core/Requirements/Closure.lean) · [Generic vector readers](../bench/concurrency/joined-scalar-views/vector.vive)

#### Isolated calls and permitted effects

Write `call.isolated f actuals -> success refusal` to require isolation. Native total `fork` can use a serial fallback only when both workers are isolated. Otherwise a failed launch terminates before either worker starts. Fallible `parallel` always has a separate unstarted continuation.

An isolated call requires a worker-safe callee with no protocol interaction, choice, external call, native assembly, ambient operation or opaque host storage. Core follows the selected implementations transitively, including recursion. Unsupported native storage includes custom allocators. An open call can publish an `isolated` requirement for a procedure and type tuple. The client that supplies the implementation must discharge it. Packages carry the result for opaque workers. A thread-safe provider can block, so its concurrent-call permission alone cannot discharge isolation.

Check storage on the selected worker frames. A dispatch key erased by
an exact binding does not count as storage. For a generic worker,
substitute its arguments in the slots of the worker and its reachable
callees. A type used only for selection does not introduce a native
provider. A slot that owns values with a native disposer does.
For `pair<Grain,T>`, this rule applies to `Grain` even while `T`
remains open. If a binding replaces the body for one `T`, check
that body for that application, not the unused default.

A permission on a generic package member must hold for every
admitted choice. Suppose `relay<T>` calls `pair<Grain,T>`. The default
stores `Grain` and `pair<Grain,word>` selects a worker that does not.
The package cannot promise `workerSafe`, `isolated` or an empty effect
bound for `relay` on the strength of that binding. Check `relay<word>`
and `relay<u8>` separately. Apply the same selection when inspecting a
call or checking a written permission in an unreachable block.
Inspection distinguishes a known refusal from an unresolved selection.
A selected fault reports `mayFault: true`, `workerSafe: false` and
`isolated: false`. An unavailable binding leaves the answers that
depend on it unknown. A fault on another path remains decisive in
either branch order. Adding a second caller of the same concrete
worker does not settle a missing binding or change a known answer.

A helper can introduce a native argument even if the caller supplies
only a plain receiver. For example, `pick<R,Grain>` can select
`reserve<Grain>` for one `R` and a worker that stores no `Grain`
for another. Follow the argument that reaches storage. If only `Y`
reaches a slot in `query<X,Y>`, changing `X` matters only when it
selects a different implementation.
Check the whole tuple at each selection. For example, if a helper
can call `wide<A,B>` with either order of two different types,
an override for one order does not displace the other order's
default. An override requiring two copies of the same type cannot
apply on either path.

If the default calls a second generic worker, check that selection
only on tuples that reach the default. For example, an external
implementation of `idle<A,B>` cannot affect `wide<A,B>` when an
exact binding for that same tuple bypasses the call. Reversing
the key of `idle` can expose the external call on another path.
Check independent calls separately. A receiver is fixed through a
helper only when all incoming calls agree.

The callback of `shared_with` must also be isolated. Both ordinary exits release the lock and preserve edits. To synchronize with a host while holding a lock, use an explicit guard. A separate opt-in checks lock order.

A restricted call sets an upper bound on interactions. Framed Surface uses `permit[write@store.file,sync@store.file] invoke log.execute(store,view,req,response,n)`. Core uses `call.permit[write@0.file,sync@0.file]` before the callee and actuals. Each entry names an effect, an input and optionally a field path. A path covers its descendants. The checker follows selected methods, callbacks and both exits. Unknown resources or effects do not meet a bound. The callee must also be worker-safe. See the [store guard](../../examples/durable-kv/service/server.vive).

Permission positions count physical slots. If `%Pair` has two fields,
`permit[sync@target] invoke flush(%Pair, target)?` selects input 2.
A hidden member of an imported frame can share the name `target`
with the caller's visible place. An explicit input named `target`
takes precedence over a member supplied by `%Pair`.
When input paths overlap, use the longest matching input path as the root.
[Grouped permissions and scalar writebacks](../tests/integration/source_forms/logical_calls/places.py)

A Surface field supplied as a whole input keeps its own position. For `permit[sync@ctx.fd] invoke sync(ctx.fd)?`, the Core limit is `call.permit[sync@0]`, even if a private slot holds the field’s value.

A scalar actual with a forwarded result, `x => result`, occupies one input position. `result` names the output destination. In `call.permit[read@gate] adjust x => result gate spare bad ?`, `gate` is input 1 and `bad` is input 3. A callee reading `bad` requires `read@bad` or `read@3`. The named and numbered bounds select the same input. [Binding rule](../../proofs/lean/ViveProofs/CoreSyntax/Call/Forwarding.lean)

A Surface call lending an exclusive subrange specializes its worker with the child’s element type. The checked grant still uses the selected bounds.

With leading exclusive children, permit selectors use the authored input order. For inputs `left:mutslice<word> right:mutslice<word> fd:word`, `read@2` and `read@fd` both select `fd`. Lowering stores the two children using a backing owner and four coordinates, moving `fd` to slot 5. `read@right` names the right child alone. Each hidden coordinate and the backing owner have distinct identities. The bound `read@right,read@fd` permits a provider to read `fd`. [Selector projection](../../proofs/lean/ViveProofs/CoreSyntax/Policy/Children/Lowering.lean)

A framed `fn run [deadlock_free](...)` or Core `proc run deadlock_free in ...` promises that the checked lock, join and channel interactions cannot deadlock. Implementations inherit the promise from their method or shared module declaration. The checker considers refusal, a failed launch and cancellation. It declines unresolved waits, potentially circular lock orders and blocked channel cycles. Ordinary calls do not pay to explore schedules. [Provider contracts and proof assumptions](../../core/std/sync.md#resource-scoped-calls) apply. The result says nothing about termination, starvation, unchecked peers or arbitrary OS waits.

A worker can reach a scoped provider with the combined `threadsafe noescape` contract. Without `threadsafe` the restriction on concurrent use applies transitively. See [VC-013](#vc-013) for separate descriptor transfers.

For a resolved call graph, `Checked.callPolicy_closed` proves that each permitted procedure passes the local policy and each of its callees remains permitted. The proof takes the checked call sites and local effect rules as given. It can rely on a linked worker's declared effect summary. It does not establish termination, fairness or native race freedom.

#### Worker launch authority

Append `!{spawn}` after the `err` clause of a public physical procedure that launches workers or calls a procedure requiring launch authority. It applies even when a total fork can fall back to serial execution. A public declaration without this bound forbids launch. An unannotated private procedure infers its requirement. Write `!{}` to forbid launch in a private body too. The bound adds no argument slots, protocol grants or exit duties.

Core retains the requested callable’s bound when a fixed implementation is selected. The checker follows ordinary calls, callbacks and method bindings. Missing authority reports `S_EFFECT` at the caller. [Surface syntax](../../surface/spec/SPEC.md#s-effect-001)

For the checked graph, [`Spawn.required_iff` and `check_spawn`](../Vive/Core/Check/Spawn/Closure.lean) show that the inferred names form the least set containing launch sites and declared requirements and closed under those dependencies. Every member admitted by Core has the required permission. A native provider’s own behavior remains part of its trusted contract.

#### Task groups and result slots

The [task library](../std/sync.md) consumes two jobs on launch and returns their independently typed `TaskResult<Value,Error>` outcomes after join. A worker returning an error requests cooperative cancellation. Its sibling can already have completed. Launch refusal retains both jobs.

`task_group` runs a buffer of mobile jobs implementing `IndependentTask`. Jobs consume their inputs and return typed success or error payloads. The run callback must be isolated. A worker reserves the job’s original index under the queue lock and fills that slot outside the lock. A failed job requests cancellation. Cancellation prevents further claims once observed. A claim racing with the request can still run. At return all started jobs have joined. Construction refusal preserves the whole input. Successful construction returns the unstarted prefix in the original buffer and sparse results for the claimed suffix. Thread creation failure can reduce the number of workers.

`slots.prepare pool n ?` allocates an empty, fixed `destinations<T>` with n positions. Failure leaves the output vacant. Given `out:ref<destinations<T>>`, `slots.claim ticket out i ?` reserves one vacant position and returns `ticket:destination<T>@out`. An occupied, reserved or out-of-range index refuses without changing the arena. The ticket records the index value at the claim. Surface infers a fresh ticket’s origin from the physical slot of the view in scope. Its exact view must agree on every move, call and return, even when two views refer to the same allocation.

`slots.fill out ticket item` moves the live `T` to the reserved slot. `slots.cancel out ticket` returns the slot to vacancy. Both consume the ticket without a refusal edge. Neither ticket nor arena permits implicit disposal, duplication or forgetting. A live ticket keeps its view and backing immovable. Once all loans end, `slots.finish results pool` consumes the arena and returns its filled positions as `slots<T>`. Only this owner can inspect or remove residents. Disjoint tickets or separate views can cross joined worker boundaries when `T` permits transfer. Claim and settlement synchronize through the arena and are excluded from isolated calls.

[Destination](../Vive/Core/Destination.lean) and [DestinationProof](../Vive/Core/DestinationProof.lean) prove properties of the checked transfers and Reference cell transitions, including exclusion of a second claim, commutation of distinct settlements and refusal of premature finish. They do not prove C emission or native scheduling. In the [task group](../std/tasks.vive), each worker reserves its result index under the job lock and fills it outside the lock. Construction refusal and unstarted cancellation preserve the original jobs.

#### Lowering scoped work from Surface

Surface [S-TASK-001](../../surface/spec/SPEC.md#s-task-001) prepares the typed arguments of a group, then calls a private dispatcher. [S-TASK-002](../../surface/spec/SPEC.md#s-task-002) checks the worker ranges together before entering the dispatcher. Larger partitions use the same prefix grants as ordinary calls. Readers at one cut retain their individual lengths and positions. The caller can grant overlapping leading readers from one shared prefix bounded by its first writer. An empty window can precede a reader at the same cut. If the first interval starts inside the parent, a dispatcher checks its captured offset and length within the prefix ending at the next cut. These splits keep the original worker roles and launch order. Repeated readers of a span or typed slice receive separate loans.

Each binary gate runs its child in the right arm. The left arm starts the remaining children and finally runs the optional foreground. On success the dispatcher returns the result places. Without a foreground, the innermost left arm only returns success. A lone child can therefore return a mandatory result. On refusal the dispatcher drops any completed peer results. A scope with an `else` arm carries a private word to distinguish launch denial from worker refusal. A worker refusal overrides a nested denial. Without `else`, both outcomes follow the ordinary failure route. The five continuations, thread safety and custody checks apply to each gate. All started workers have joined before either parent continuation runs.

The success continuation packs an empty private record for each observation. An `await` unpacks that record and exposes the already joined result places. The record permits disposal on fault, but cannot be copied or forgotten. Core requires the local to be [vacant at each ordinary return](../Vive/Core/Check/ReturnAdmission.lean) and consistent across incoming edges. A second unpack requires a live record. The observation grants no access to an executing worker.

[TaskDuty.Settled.once](../Vive/Compiler/Correspondence/Framed/TaskDuty.lean) matches each issuance to a successful dispatcher reply and exactly one unpack on every ordinary returning Reference history of a certified parent. Each result slot read agrees at all three events, including a vacancy error. With the declared frame width, `Settled.origin` traces the ordered results through the [nested dispatchers](../Vive/Compiler/Correspondence/Framed/TaskDuty/Dispatch.lean) to one worker's declared fresh success outputs. Each intervening call receives the arguments prepared from its dispatcher's entry frame. This guarantee covers slot contents. [Coverage](../design/checked-declarations.md#check-proof-coverage) counts the checked bindings in `sourceTaskObservations`.

The earlier finite fixtures cover [one child](../../surface/tests/concurrency/scalar-pair/QUALIFIED.json), [typed results](../../surface/tests/concurrency/result-workers/QUALIFIED.json), [joined propagation](../../surface/tests/concurrency/joined-propagation/QUALIFIED.json), [two writable windows](../../surface/tests/concurrency/disjoint-byte-workers/QUALIFIED.md) and [post-join reads](../../surface/tests/concurrency/disjoint-byte-modules/QUALIFIED.md). The [group tests](../../surface/tests/component/test_scoped_tasks.py) exercise multi-child dispatch separately.

The common graph language implements structured binary forks with checked partitions and join. It does not expose Surface's proposed general observation collections or capture inference. The task/callback models distinguish job custody, observation and terminal results; their named APIs and policies remain separate unless connected to the common machine.

A frontend must not lower a linear result into an abandonable word merely because both have a compact representation. Unsupported escape, unobserved-result recovery or task mobility needs an agreed rule before emission.

## Cancellation, devices and external completion

<a id="vc-009"></a>
### VC-009 - Cancellation is a protocol

**Cooperative cancellation and sharing.** Clones of a mandatory `Cancellation` token share a monotonic request. A check can take the ordinary failure path and its cleanup. A request alone neither interrupts blocked I/O nor proves completion.

`SharedRoot<T>` owns recovery of a mobile value. A `Shared<T>` handle exchanges for a nonmobile mandatory guard and the exclusive payload until unlock. Close refuses with the root intact while a handle or guard remains live. Unlock synchronizes with the next lock on the same cell. `shared_with` restores the handle on both ordinary callback exits, preserving earlier edits. `AtomicWord` loads, stores, exchange, strong compare-and-exchange and fetch operations use sequential consistency, as do cancellation requests and checks. Word arithmetic wraps modulo 2⁶⁴. The [C11 and pthread provider](../std/sync.md) is trusted and has no Reference implementation.

A native entry reaching joined work or a concurrent foreign provider disables pthread cancellation before entering that graph. A started child disables cancellation before calling its worker. The entry restores the caller’s prior cancellation state after the join, resource settlement and publication of successful scalar results. Pending cancellation can then take effect according to the host’s cancellation policy. [Parent, child and previously disabled cases](../bench/concurrency/owned-channel/cancel.py)

Copied-owner and Rust borrowed exports apply the cancellation mask across acquisition, invocation, retirement and result staging. The wrapper restores the caller’s original cancellation state on either ordinary exit. Pending cancellation can be delivered after the protected region. [Host cancellation cases](../bench/concurrency/owned-channel/mask_host.c)

#### Completion in the device and reactor models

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

#### Publishing or discarding a partially constructed value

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
[Stream constructor](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/avformat/context/context.vive)

#### Frame states and protocol obligations

Ordinary named-frame state labels describe live physical fields. The source elaborator rejects two explicitly declared states of one frame with the same live-field membership, even when the fields are written in a different order or the declarations are unused. `Frame.checkLayouts_ok_iff` proves that this declaration check accepts exactly when the normalized explicit layouts have no duplicates. It does not make a frame state a nominal protocol phase. The implicit full `%Frame` and empty `%Frame.empty` layouts are not additional declarations, so one explicit alias of either remains legal.

In a call, a named frame expands only in the operand region. The operand names the complete frame, such as `%State` or `%lib.State`, and passes every physical slot. A state suffix is valid only in entry and exit declarations. The callable name and the continuation labels are literal targets. This also applies to the operand lists of restricted calls, forks, dispatch and parallel calls. [Operand regions](../../proofs/lean/ViveProofs/CoreSyntax/Layouts/Cuts.lean)

The [published obligation study](../design/protocol-obligations/README.md) retains the earlier two-state counterexample; its library is now rejected before execution. A single-state structural library still permits raw cleanup and an implicit-full finalizer without a transition. Allocation receipts alone do not establish protocol completion. Built-in transaction phases are real checked context facts. Separate Lean custody/two-instance experiments model stronger obligations for statically identified instances, but their generic source/frontend/native integration remains pending.

A specific ordinary library can require an opaque sealed receipt issued by its checked transition. That library contract and typed nominal resources remain separate from structural frame layouts; neither the declaration check nor allocation cleanup proves that a terminal protocol action occurred.

#### Socket and buffered writer studies

The socket model distinguishes descriptor ownership, duplex streams, write-half shutdown and final close. The host-resource plan model tracks acquisitions/releases and pins backing through pending work. These models are not shipped SSH/HTTP/GPU adapters or automatic source coverage for every resource profile. The [shared resource catalogue](../../surface/spec/SPEC.md#resource-coverage-appendix) defines the broader integration obligation and retains SSH.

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
source, operation or ABI is changed.

The separate known-prefix experiment keeps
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

A file publishes a logical procedure with `pub fn` and a physical procedure with `pub proc`. An unmarked declaration is private to its file. A declaration in a module interface is also visible to that module’s implementations.

A public declaration tells a caller what to supply and which places it will recover. A type appearing in that declaration retains its defining identity even when clients cannot select it by name. The defining module controls access to private fields, while the linked checker resolves the implementations used by the call. Read [package contracts](#package-contracts) to pin a public promise and [declaration queries](#declaration-queries) to inspect the resolved slots, origins and requirements.

#### Package contracts

Name a local manifest module directly. Name a dependency by its manifest
key and append the module name for a named unit. Multiple keys for
one provider preserve its declaration identities. If a qualified dependency
path denotes two different module origins, importing it MUST fail.
A dotted `std.` import MUST select the [installed standard
module](../design/packages.md#select-standard-modules) named in `std.modules`.
A quoted path can select a local file with the same relative name.
An import can select only public members. Two imports that bind different
providers to the same qualifier in one file MUST be rejected. Re-exported
types preserve the defining provider’s public inherent methods. A packed
template MUST retain the bindings of its defining file, including private
nested templates. These bindings grant no additional names to the caller.
[Surface module lookup](../../surface/spec/SPEC.md#s-module-023)

A [package provider](../design/packages.md) replaces a file in the module
that lists it. The selected file keeps that module's interface or source
role. Relative imports and native grant origins use the selected file.
Two entries in the manifest's source and interface lists MUST NOT select
the same physical file.

A package can set `contract = "api.json"` under `[package]` to pin selected public promises. A pinned `signature` MUST preserve the reviewed input group and its defaults. A pinned `template` MUST preserve the reviewed public fragment or declaration family, including its ordered parameters and their binding modes, defaults, declared control effects and referenced layouts. A pinned `type` MUST preserve the exported type, including resolved aliases, visible field names and order, constructor defaults, case payloads and reachable layouts. Pinned `referencedTypes` MUST preserve the unnamed types of procedure slots even if those types gain public names. A replacement MUST preserve public labels and defaults, the declared frame, exact loan origins and exit duties. It may require less of its callers or provide more guarantees. [Package contracts](../../core/design/packages.md#pin-a-public-promise) cover generic requirements, permitted effects and the authority needed from providers. The editor enforces the same commitments on proposed edits.

A reviewed type includes public parameterized alias applications in readable
fields and reachable aliases. The declared supplier and the resolved type
are both part of the public interface.
A saved `type` MUST preserve the `derive zero` grant and its readable
overrides in `emptyValue`. An empty list still grants typed `..0`.
Overrides of unreadable fields are private.
A public declaration has the same promises whether authored directly
or issued by a family. For a public worker, `definition` identifies
the declaring supplier and worker through reexports. The `providers`
set MUST include reached native authorities, their issuers, transfers,
storage hooks and associated public operations. Generic applications
retain the types that select a native frame. A saved `providers`
promise is exact. Before effects, the compiler MUST check all reachable
grants even when the buyer saves no promise. These rules apply to
source and packaged libraries.

Declarations can expose a policy as public data. A declaration
promise does not specify a private implementation's result, control
flow or order of operations. To rely on that implementation, review
and pin the trusted artifact or Git revision.

A receiver or parameterized interface binding that forwards type
arguments to a worker MUST select the same implementation as an
ordinary call with those arguments. Resolve the worker in the scope
that defines the binding. An exact binding for the outer tuple still
takes priority. A compiled supplier MUST retain the choices it relies
on at both steps. Check those choices against the final bindings when
combining suppliers.

A pinned `requires` list covers recursive binding substitutions.
For example, changing `rotate<P,A,B>` to call `rotate<P,B,A>` can
require a second implementation of `pick`. Retaining the initial
`pick<P,A,B>` is not enough. This applies through helpers and
reexports, whether the supplier is source or a compiled package.
A binding needed only under additional selections is covered by the
same unconditional binding. Recursive rules describe the calls of
each selected worker, not the paths to it. `worker#0`, `worker#1`
and so on refer to its local type parameters by position, not to
names in client source. Removing a path leaves the rules for the
remaining calls in the same coordinates. A helper can impose a
binding even if its recursive call has entirely fixed arguments.
For each parameter with a common argument at entry, `when` can
also show that argument. Each application of the local binder
replaces one position. Together they describe the same call.
Compare these arguments at each constructor and field, not by
requiring a particular combination of equivalent spellings.
Keep parameters unrelated to the binding or its conditions local.
A saved binding on the same operands covers the rule even if the
caller moves the call into a helper or adds a default condition.

A receiver can become fixed in the caller rather than the helper.
Check each argument on every route, under that route's equations.
For example, passing `A` where `A=B` and passing `B` elsewhere
still supplies `B` throughout. It need not establish `A=B` elsewhere.
Two routes can also supply `C[2]` via different equations without
either writing `C[2]` directly. Prefer a written argument. If
constructing a new one would require more type nodes than the
entry arguments and equations being combined, keep that position
local instead. Approval does not require expanding a shared type
graph into an unbounded tree.
A registration for `Plain` can fix `R` to `Plain` on one route.
The caller still passes `R` when comparing that route with another
call on the same parameter. All occurrences of the receiver and
associated arguments must agree under one substitution. An exact
selection displaces the default and its requirements.
Check that displacement before combining different visits to a
worker. Two visits can select different exact implementations
without ever reaching the default, including after a recursive call.

For each export the preview keeps up to 256 distinct applications
of each worker separate. It also limits a propagated spelling to
1024 type nodes, counting repeated arguments at each occurrence.
For example, `Pair<T,T>` counts as three nodes before substitution.
A substitution that grows past the limit loses that spelling, not
the other arguments. On a growing revisit or a 257th application,
the checker continues with the facts common to the applications.
This can retain an extra requirement. Neither limit grants permission
to omit a call or assume a binding exists.

For `Cell<T,K>`, if an associated argument fixes `T` to `word`,
the exact selection for `T` still applies when `K` is unknown.
If selection requires `T` to agree with the caller's `A` and `B`,
a saved call on either argument covers the same call on `T`.
This alone does not establish a binding for `K`.

A later selection can use an equality between two parameters even
when neither has a name in the caller. For example, matching the
same argument against `Box<T>` and `Box<K>` establishes `T=K`.
Two independent arguments do not establish that equality.
Private names are not operands in the published contract. If a caller
supplies `A` and selection establishes `A=K[2]`, a later selection
can use `A` for the entire array without giving a name to `K`.
It cannot use `A` for `K` itself or for `K[2][2]`.
The same rule applies if the worker uses `K[2]` directly in a
binding or its conditions. In `when`, `worker#same` relates such
a local expression to a caller operand. This is an equation under
the `worker` binder, not another default selection.

Each saved condition and equation must still hold for the replacement.
Compare both the default selections and the binding's operands using
the replacement's equations, including those inside constructors.
Approval checks MUST NOT assign an open argument to obtain a match.

A declaration or reexport MUST promise `faultFree`, `workerSafe` or
`isolated` only when every worker the application can select supports
that guarantee. An open method or policy can acquire a binding in a client. A default
and the currently known bindings alone cannot justify these guarantees,
an empty `effects` list or extra `readOnly` and `ownerReads` permissions.
Inputs declared `read` retain their protection. `bankWrites` MUST include
each forwarded view whose bank an unresolved selection may use.

A fixed application keeps the facts of its selected worker through
forwarding, even if unrelated type arguments remain open. An open
argument that can select an exact override still affects the choice.
After a binding or implementation changes, an incremental build MUST
publish the same promises as fresh admission. See the
[open and fixed applications](../../core/design/packages.md#what-the-compiler-reuses)
and the [approval procedure](../../core/design/packages.md#pin-a-public-promise).

Suppliers of the same declaration MUST agree on the entire set
of bindings it owns, including their worker targets and associated
types. An ordinary generic owns its specializations even when the
first type argument is nominal. For a method or policy, the nominal
receiver’s declaration owns the binding. With a primitive receiver
the method or policy itself owns the binding. Registrations from
different owners combine, even when they select the same worker.

Compare resolved declarations regardless of import names or
supplier order. Check every copy, including two compiled dependencies.
A copy with no bindings must agree with the others too. An added,
missing or redirected exact tuple, receiver binding or implementation
family conflicts even if no requested entry uses it. The checks
on compiled applications, assumptions, native grants, inlined bodies
and definitions still apply.

For a shared worker, each supplier MUST keep the issued call
summary with the worker. All copies MUST agree on the summary.
For example, a compiled caller may have used a guarantee about
the returned index to omit a bounds check. Repacking an object
MUST preserve the evidence for that check.

A linked program MUST use one implementation of each worker.
Before admission, repacking or discarding duplicate definitions,
compare every shared checked body in its normalized Core form.
A native call by symbol MUST select the same implementation
regardless of which other entries the client exports.

Native objects for the same symbol MUST agree on the target and
object bytes, embedded definitions, outgoing calls, foreign function
signatures and runtime requirements. Their locations inside the
archives are immaterial.

A supplier MUST record the definitions embedded in each native
object, including initializers and workers grouped in the same unit.
When a build uses a checked definition of the same worker or
another issuer also embeds it, each embedding issuer MUST provide
the matching checked body. Apply the same rule when repacking.
A later repack cannot make another issuer’s body evidence for
the original object. Equal summaries or identical native objects
do not establish this agreement. Refuse ambiguous overlaps,
including distinct opaque issuers that embed the same worker.

For a public name, `vive package contract DIR --entry NAME` reports
the corresponding entry in the complete contract. For an exclusive
slice, the public name’s `bindings` describe the bounded worker’s
registered implementations. If the caller reaches a native authority
through this worker, the authority’s `operations` identifies the
public callee and its type arguments. A type that the supplier names in
its public binding descriptions keeps that name in the operation.
This includes methods of exported types. A reexport can publish a
registration only if that registration is in its dependency graph.
Public binding lists omit generated closure receivers.

A pinned `bindings` MUST preserve the selected generic’s default,
exact tuples, receivers, families, associated types and reachable layouts.
It includes public target identities and declared bounds. It excludes
private worker names, bodies and bindings of unselected methods.
Omitting this field leaves dispatch choices open.
A worker’s `frame.logical.slotTypes` preserves applications of
parameterized aliases in its inputs and results, including indirect uses.
The worker’s `referencedTypes` includes the aliases and argument types
needed to interpret those slots. A pinned `frame` MUST also detect
the first such application in a previously plain slot.

A pinned `type` MUST preserve whether disposal can change floating-point
controls. `dropClobbersFP` is absent for no such effect, empty for an
effect independent of type arguments, or lists the parameters through
which owned storage can contribute the effect.

For a public frame layout, a pinned `type` MUST preserve slot types
and order, exposed labels and each named state’s live slot positions.
Private field names are outside this promise.

A public type’s `methods` maps each available receiver label to its
worker’s promises, including for a reexport or a transparent alias.
A pinned `methods` MUST preserve every saved label and its selected
worker promises. An additional method is permitted. Pinning only
`type` leaves the method promises unselected.

A pinned `codes` MUST preserve the supplier and original declaration
in `catalog`, the ordered member names and assignments, and the
ordered attribute names, storage types and materialized `cells`.
A private helper or default that supplies the same cells may change.

When a type, code family and table share a
name, the pin lists their promises independently of declaration order.
For `bytefields`, `type` MUST preserve the
extent, field names, offsets and byte formats. For a `packed` declaration
reachable through the pin, `packet` records each field’s format and
any fixed offset.

For a nominal type, byte layout or alias, `type.name` MUST identify
the original public supplier and label. Aliases retain the resolved
target and the types required to interpret it.

A pinned `table` MUST preserve its original declaration name and ordered
data. Numeric tables and columns report `type`, `length` and `cells` as
stored words, with each word written as an unsigned decimal string.
The pin also preserves any offsets table, its type and each endpoint.
Scalar names and `Table::column` labels select separate promises.
A code family’s attributes belong to its `codes` promise even when a
numeric table shares the family name. For a static table the pin MUST
preserve the row and column counts and the ordered `rows` after
the supplier resolves qualified catalog operands. If `Order::First`
is 3, the row `items[Order::First] Order::First` supplies the cells
`["items[3]","3"]`. Bare labels keep their spelling.

A template's definition MUST preserve its declared roles, defaults,
effects and referenced types. Types or values that depend on an open
input retain that input. By default a template promise is exact.
An explicit `"partial":true` in the saved template may omit names inside
the `referencedTypes` and `referencedFrames` maps. Every named dependency
and the rest of the header MUST still match in full.

The `requires` list records integer requirements for each generic type. A literal operand constrains the representation. A stored literal also constrains both endpoints of the caller’s interval. A replacement MAY weaken these requirements or remove a width requirement. For each permitted representation, the old requirements MUST imply the new ones. A conditional type requirement applies when every default in its `when` array is selected. An integer or floating type admits copying and forgetting under the same conditions. Integers are also keys, and every key supports ordering. [Preservation proof](../../proofs/lean/ViveProofs/Packages/Promises/Types.lean)

Linking checks the complete union of record declarations in their published order before installing worker bodies. The declarations must form valid layouts in that union. In particular, inline fields must be acyclic across the selected package editions. [Final record catalogue](../../proofs/lean/ViveProofs/Packages/NativeLayout/Validated.lean)

A worker may publish that an index fits a particular view and width on success or refusal. Its caller can reuse the fact only on the matching edge while the index and extent remain valid. The [optimizer](../../core/design/loop-optimizer.md#when-a-check-can-disappear) checks proposed removals against the transformed access. Without applicable evidence and a valid proof, the caller keeps the ordinary check. Such summaries give no typing authority.

Surface reads scalar operands in source order. Surface can infer a specialized input slot's type from a later expression. A numeric literal, a `.(...)` constructor or an array of such literals uses that slot's type. When a `u16` result and a literal add with `+%` in that domain, an inferred local receives the `u16` sum. A declared `word` local receives the widened sum. A later edit or move cannot change an earlier operand, including a call argument or a store index. An ordinary Surface expression passes refusal to the active handler or the procedure’s refusal exit. A trailing `?` on the expression is invalid. A physical call can omit its refusal edge only if every possible implementation permits it. A replaceable default alone cannot justify the omission.

A [Surface call](../../surface/spec/SPEC.md#pass-arguments-and-receive-results)
reads each value input in operand order, including an aggregate or
a field. Saving a value across a conflicting edit or transfer requires
copy permission. In a result call to a physical procedure, a bare
input can supply a private copy to a slot that the procedure overwrites
or consumes. A complete physical `invoke` can use the original places.

The caller holds each temporary through preparation. On either ordinary
exit, the frame's live slots determine which copies remain with the
caller. Surface emits a checked `drop` for those that require disposal.
A returned loan keeps its lender alive.

Header inference unfolds local and imported aliases with the same substitution rules as final type checking. A generic result can therefore name a public alias such as `Index<T>` for a map of records. Inference preserves the underlying nominal identities and origins. The caller of a lookup can release a temporary text query while the returned field still borrows the collection.

Local type declarations and explicit specializations in physical procedures use the same defining identities as logical procedures, including across imports. In a value-compatible frame with input `x` and fresh word output `y`, the exits `ok(x,y) err(x)` retain `x` just as `ok(=,y) err(=)` does.

#### Named frames and private representations

Named frames are elaboration-time storage descriptions. Source and packed imports preserve group positions, field names and state names at entry and on both exits, even when a field shares the worker’s name. `frame Name fields...` declares a layout private to this file. Use `pub frame` to publish the name. A layout and a named type cannot share a name in one file. A module cannot publish both under the same name. After `import meter (State as Reading)`, `%Reading` names that same layout. With `import meter`, write `%meter.State`. Resolve the complete label first, then try the last component as a state. A procedure import alone does not select its layout's name. Indent any clauses under the layout. `expose` permits selected word fields as arguments. `state Name fields...` identifies a live subset. Two explicit state declarations of one frame MUST select different field memberships. Use `%Name` for all fields, `%Name.state` for a declared live subset or `%Name.empty` for none. An explicit full or empty state is permitted when its layout is unique among the explicit declarations. The physical frame still contains every slot.

When a Surface call combines a bound frame with an indexed place,
the generated editor MUST use the individual slot roles and types
selected for that invocation. The marker keeps the frame’s original
places, including vacant destinations and stored fields that lend a
reference. A local with the same name cannot replace a captured
member. An index outside the marker uses its ordinary lexical
binding. Both exit masks and loan origins refer to the selected
places. See the [indexed calls](../tests/integration/source_forms/frame_places/inputs.py).

For an issued layout key, a lexical marker can pass `FrameSyntax.resolve` only if the supplied name table resolves its label. The [frame binding proof](../../proofs/lean/ViveProofs/CoreSyntax/Frame/Groups/Scope.lean) covers lexical selections with or without a state.

The header requires a name and at least one field. Each field needs its own type annotation. In a generated frame, each type name resolves where it was supplied. Publishing the layout preserves those bindings. A live state can list fields with a declared storage type. For example, in `frame Counter value:word count:u8`, both slots keep their types in every state. Only fields declared with `:word` are eligible for `expose`. A `:vacant` field keeps its physical position in every layout and cannot be listed as live in a named state. A raw worker in the declaring file can fill the slot and name it on an explicit exit. For example, `frame Buffer pending:vacant` followed by `state filled pending` rejects at the state clause. Declare the intended live type for `pending` if `filled` holds a value. Each explicit state emits its live mask over the same physical fields, and two distinct explicit states must have distinct masks. [Frame schema proof](../../proofs/lean/ViveProofs/CoreSyntax/Frame/Mask.lean)

The file defining a frame can pass its members as ordinary places
or supply individual places for its own frame in another file’s
procedure. At each argument position the requested procedure
and selected worker MUST agree on the field identity, including
its absence for an ordinary parameter. An argument with the
same field identity can cross files. If the identities differ,
the original caller’s file MUST define every frame involved at
that position. An implicit reference, slice or element view
keeps the original member’s field identity for this check.
A generated editor, reexport or specialization
cannot confer this authority. Type, occupancy, access, loans
and both exit masks still apply.
[Cross-file calls](../tests/integration/packages/import_templates.py)

Other files cannot directly name hidden members, manufacture a differently branded result layout or call private procedures. Only word fields can be exposed as ordinary arguments. A whole signature binds its defining file’s masks and loan roots to the physical slots of the named frame. Different imported frames may have hidden members with the same name. A caller can use that name for its own formal. An individual exit token written by the caller selects the visible formal regardless of input order. In a handwritten Core call, a marker for a layout absent from the caller’s entry supplies ordinary places in that layout’s field order. A Surface marker requires a bound frame. This does not give the places a frame identity. Grouped calls and exits retain each frame’s own storage and ownership checks.

`Vive.Compiler.check` admits parsed modules, including their source origins, frame identities and private visibility. `Vive.Compiler.fromSource` admits one in-memory source module. For an in-memory root and its sibling files, call `Vive.Source.Files.embedded` and then `Vive.Compiler.fromFiles`. Both paths read the same comments and preserve the same character positions as the file loader. Surface must preserve its nominal and private boundaries when it lowers source. The numeric control’s API fingerprint applies to that control.

An opaque record or resource reserves its representation for the defining module. An opaque record can grant one sibling file access to its layout. For example, `pub opaque record Row open in edit-row.vive value:word` permits procedures and anchored declarations authored in `edit-row.vive` to use the fields when `Row` is in the compilation scope. The grant imports neither file. The stem must be a `NAME`, and the full path must match a sibling of the declaring file in the same package. The owner can be imported alone. Both the record and the sibling declaration must originate in the named files. This excludes headers generated by imported declaration families, including ones supplied under a local filename. Private procedures, resource layouts, native allocation and disposal, and foreign region providers retain their own module boundaries. [Package example](../tests/integration/packages/import_files.py)

To share a private procedure with one sibling, add `open in` after
the procedure name and any type parameters. For example, `row.vive`
can declare `fn adjust open in edit-row.vive (x:word):word => x +% 1`.
To call `adjust(x)`, the sibling must import `row.vive` directly
or transitively. The two headers must originate in the named files.
An ordinary local or public binding takes precedence. If the lookup
needs a grant and two imported helpers grant the same name, the
call is ambiguous.

The named `read` field grant in VC-005 permits only a scoped immutable projection; unmarked fields remain hidden and composite fields retain their own visibility. An ordinary private record admitted as a key still exposes derived content operations under VC-007; resources and opaque host values are excluded from that key contract.

An opaque host declaration has no packable or projectable source representation, even in its defining file. `pack`, `unpack` and `ref.field` reject it. Only a host grant naming its exact canonical declaring module may attach its nominal Rust binding; importing the declaration does not grant authority to rebind it.

#### Interfaces and dynamic dispatch

An interface declares methods and associated types. The first input is `Self` or `ref<Self>`. An implementation supplies each member exactly once. The receiver's defining module owns its implementation. For a primitive receiver the interface's module owns it. A receiver fixes one tuple of associated types in declaration order. Target and method agree on substituted types, by-value copying, both exit masks and loan origins. The target cannot upgrade read access to edit. Specialization discharges the selected static requirements. A concrete receiver determines associated output types even when no input carries them.

A generic implementation such as `impl<T> Read<T> for Cell<T>` applies its receiver constructor to all implementation parameters in order. Associated types may depend on those parameters. Targets correspond by parameter position. Generic and concrete implementations cannot overlap. Sibling methods must agree on the receiver and associated-type domain after alias resolution. An interface query reports ordered members and method families.

A bodyless implementation such as `impl Read<word> for Choice` delegates to the declared cases of a nominal variant. Each case must carry one payload that satisfies the same associated-type tuple. Dispatch is an exhaustive checked match. A shared receiver lends the selected payload. A consuming receiver restores its case on the exits that retain it. Module aliases and compiled packages preserve defining identities, static bindings and required generic bodies. [Interface and dispatch examples](../std/accumulate.md)

An open declaration such as `pub dynamic Decoder = Decode<word>` fixes the associated types for a host-selected implementation. Each method has a shared `ref<Self>` receiver. A `ref<Decoder>` borrows a descriptor that pairs an opaque state pointer with a pointer to a table of typed function pointers. The declaration order fixes the table slots, exposed as `openMethods` by the declaration query. Vive cannot own or construct this descriptor. Borrowed inputs, including `bytes[]`, follow the scoped C ABI. Besides `edit b:mutbytes`, a method may
declare `edit value:T` for a `repr C` product or `edit rows:mutview<T>`
for a contiguous range. Every scalar leaf of an editable object
must admit all bit patterns. A record is passed by mutable pointer.
A range passes a mutable element pointer and count, with a null pointer
for an empty range. Writes completed before refusal persist.
Direct typed access by a host requires a live object of the declared
type at each address. These promises also apply to calls through
a table from an inline export.

An open method can return a shared reference or slice on success.
The exact lender must be the receiver, for example
`fn samples(self:ref<Self>) -> data:slice<u32>@self`.
For a public C object, the host writes a pointer through `const T **`
and, for a slice, an element count through `size_t *`. It must supply
valid storage and keep the data immutable for the full borrow, including during other
calls through the table. An ordinary C object must admit all bit
patterns. A `slice<bytes>` can lend a table of `vv_bytes` descriptors.
The same lifetime applies to the bytes each one names.
A reference to a private mobile owner uses the
[read-only descriptor](#vc-013) for that type.

A shared `ref<I>` or `slice<I>` can borrow open interface descriptors,
including the receiver type itself. This applies to host inputs,
scoped foreign calls and open method results. The callee can invoke
a method through `&items[i]` without copying the descriptor. The host
keeps the descriptor, its table and its context valid through the last
derived loan. A captured address cannot bypass a live Vive loan.
Pass any edits to such places explicitly. See the [callable list
example](../../core/tests/integration/open_interface/README.md#call-a-list-of-workers).

A `ref<slots<T>>` or `ref<buffer<T>>` result uses a pointer to the
original read-only host handle. Its residents must be disposable.
Refusal must leave all outputs vacant. A null, faulted or differently
bound handle refuses before any result is published. Only a host
table can return a handle. See the [provider obligations](../../core/tests/integration/open_interface/README.md#borrow-from-the-receiver).

The generated C header defines `VV_METHODS_<descriptor>(visitor, context)`
for each open table. Use the descriptor's C type name in the macro name.
It expands to comma-separated calls of `visitor(context, method)` in
table order. The [binding example](../../core/tests/integration/open_interface/README.md#bind-methods-by-name)
uses the list to select the host methods. The host still supplies
their implementations and the state pointer.

With `VIVE_CPP_SPANS` in C++20, `vive::returns<Descriptor>::call_name`
names the success payload of method `name`. It is `void` for no
outputs, the output type for one, a pair for two and a tuple for more,
in declaration order. These [C++ aliases](../../core/tests/integration/open_interface/README.md#name-the-result-of-a-host-method)
preserve the existing status, borrowing and transfer rules.

For a typed host, `vive::borrowed::callback<Descriptor>(host)` can
select methods by name. A host can grant `vive::methods<Descriptor>`
access to private members. Explicit member pointers take precedence.
For a single method, an unambiguous `operator()` takes precedence over
lookup by name. This adapter requires a non-throwing receiver.

A method with no fresh results can bind a `vive::bound_call` field of
the host. The generated C++ interface checks each method's logical
inputs before splitting ranges into pointers and counts. A singleton
window can supply one object of the same type and mutability.
[Mixed receiver example](../../core/tests/integration/open_interface/README.md#borrow-several-workers-through-one-receiver)

With C++ exceptions enabled, [`vive::borrowed::invoke<Request>`](../../core/tests/integration/open_interface/README.md#preserve-host-exceptions)
borrows the host for one synchronous call. The entry's first input
selects the interface. A host exception returns a refusal to Vive.
Only after the entry returns false does the adapter rethrow the first
exception from that invocation. A successful recovery returns true.
An explicit `host_calls` scope can bind several interfaces and preserve
the first exception until `rethrow()` consumes it. The scope and host
must outlive all calls through those bindings.

An interface binding can use [`vive::borrowed::on_loan`](../design/packages.md#reenter-a-store-from-a-host-method)
to select a stationary slot or buffer store from the receiver. The
adapter binds one leading edit loan, optionally preceded by the exact
context types the host elects to omit. A store mismatch refuses before
dispatch. Later operands keep their order and any other loans remain
explicit. Leaving the callback restores the previous loan.

A host method may edit existing storage with disposable elements.

| Parameter | Callback argument | Bind to the original owner |
| --- | --- | --- |
| `edit state:slots<T>` | `vv_slot_loan *` | `vv_slot_loan_bind(loan, owner)` |
| `edit data:buffer<T>` | `vv_buffer_loan *` | `vv_buffer_loan_bind(loan, owner)` |

Binding returns a handle only for the exact store lent by the caller. A local
store has no matching host handle. Use the returned handle for nested
calls. The host must keep it in place, avoid other aliases and stop
using the loan on return. It cannot reset or transfer the owner.
Edits survive either ordinary exit. If a nested call faults and disables
a bound handle, the fault propagates before the callback can publish
results, even if it returns true. The caller
settles its remaining editable stores. A host must supply this method
itself because `export-vtable` cannot name the original handle.
[Store and host example](../tests/integration/open_interface/README.md#reenter-a-package-with-a-store)

An open method can read a mobile record through a parameter such
as `job:&Print`. The host receives the address and disposer domain
of the borrowed value. It may pass that reader to a nested call
in the same package and must release all such borrows before
the callback returns. The lender keeps the value on both exits.
[Shared reader example](../design/packages.md#borrow-a-mobile-record-from-a-host-method)

An open method can also edit a mobile record held by a move-only host
owner. Its fields must admit inline storage and disposal. Each edited record
has its own typed loan. A host may bind the exact live carrier or open a
scoped temporary for a projected field. End dependent borrows before the
visit ends. Closing the temporary restores the edited record even on
ordinary refusal. A nested fault retires the edited owners, prevents further
use of the failed loan and propagates before any output is published.
The method cannot enter a context that excludes such faults. See the
[C and C++ borrowing example](../design/packages.md#edit-a-mobile-record-from-a-host-method).

A host method can take a disposable buffer, slot store or mobile owner.
Write `take data:buffer<T>`, `take items:slots<T>` or `take job:Print`.
A mobile owner can hold a private record, variant or fixed array.
Pass a named owner with `move`, or supply a fresh result.

Until the method starts, the caller owns the value. Delivery transfers
ownership on **both** success and refusal. A nested fault retires any
edited owners under the loan rule above. The host keeps custody of
the transferred value. Only a host-supplied table can take an owner.
A scalar or other ordinary C value retains its by-value ABI when taken.
A borrowed view must remain live on both exits.

C passes a transfer by value. For example, `vv_buffer_take_u32` and
`vv_take_Print` each carry a `store` pointer and the package's `drop`
function. Before returning, dispose of the value or move it and its
disposer into a fresh owner. The address expires on return. For `Print`,
the C owner is `vv_owned_Print`. The C++ adapter moves the value into
a by-value `vv_val_Print`. Keep the library loaded until the last owner
is disposed. The package's other exports use the same element visibility
and disposer.

A host method can also return an owner of any of these types. Use the
type itself as a success-only result. A returned `ref<T>@self` still
borrows from the receiver. An owner result has no lender.

A method returning an owner can refuse only with all its outputs vacant.
It receives vacant staging slots in C. On either return the host hands
over every initialized carrier. Before publishing any result, the
caller checks that each owner is live, has the package disposer and
that every handle loan is valid. An invalid result causes refusal.
A nested fault takes precedence. Refusal and fault release staged
owners in reverse order using their own disposers. A host must provide
a valid value and matching disposer for every initialized carrier.
An ordinary refusal keeps edits to existing inputs.

[Store example](../design/packages.md#transfer-a-store-to-a-host-method)
· [Mobile owner example](../design/packages.md#transfer-a-mobile-value-to-a-host-method)
· [Return an owner](../design/packages.md#return-an-owner-from-a-host-method)
· [Checked custody](../../proofs/lean/ViveProofs/Cost/NativeLayout/Slots.lean)

`nativeC export-vtable FILE VIEW RECEIVER SYMBOL OUT_DIR` specializes the implementation and emits a C header and constant table. It requires C-representable state and fresh results only on success. Refusal or fault returns false without publishing results. Reachable indirect dispatch requires the declaring module's foreign grant. The host supplies matching state and table, keeps the library and memory live and honors the synchronous, non-escaping, non-unwinding contract. Reference cannot call a host table. [Plugin and host](../tests/integration/open_interface/README.md)

A slot representing an open method table requires a borrowed receiver. This rule also applies to fields made into separate slots during body elaboration. If opening a product materializes an open table by value, the declaration fails at that generated slot. Keep the descriptor behind the borrowed interface and pass the receiver by reference. [Declaration rules](../Vive/Core/Check/SlotDeclarations.lean)

#### Lexical functions and captures

A local function binds free places at its lexical declaration. Read and edit captures refer to their original places, even under shadowing. Consuming use transfers a capture at declaration and consumes it on invocation. A moving function transfers every capture at declaration. The compiler lifts the body to a private worker with ordinary call and loan checks.

When a returned reference or slice names a captured value as its lender,
the lexical worker receives a reference to that value. Each declared
alternative is a read capture. An existing reference or slice can serve
as the lender directly. Surface traces a loan returned by an earlier
local function to its written inputs and captured places.

A closure annotated with a single-method interface constructs a private nominal environment. Associated types and captured fields can use the enclosing type parameters. A concrete specialization supplies their actual types. A read capture duplicates its value. Edit and take captures move into the environment. A moving closure also transfers read captures. Editing a capture requires a writable receiver. Consuming one requires a taking receiver. The environment and its uses undergo ordinary ownership and mobility checks. [Lexical and stored closures](../tests/integration/callable/closure.vive)

When a shared method lends a stored field, its worker receives the environment
by reference. The result names that receiver as a lender. The caller keeps
the environment live for the duration of the loan.
[Borrowing a captured record field](../tests/integration/callable/implement.vive)

For a direct frame call in that method, a group marker supplies the
captured members in frame order. Each such operand denotes a field of
the shared receiver. The same field can supply a value or a loan.

Creating a nested stored function counts as a read of each place it copies.
If the place belongs to an outer shared receiver, the inner environment
stores the field value.

#### Declaration queries

Use `./dev coverage FILE PROCEDURE` or `./dev coverage PROJECT MODULE.MEMBER` for per-entry [proofs and assumptions](../../core/design/checked-declarations.md#check-proof-coverage). For a resolved graph and the selected input-preservation plan, the [Core typing decision](../../core/design/explicit-typing.md) succeeds exactly when the rules admit a derivation. The [retained frame reader](../../proofs/lean/ViveProofs/Parser/Layout/Retained/Replay.lean) traces the selected body to its source declaration. Separate certificates relate expanded source, selected bodies and Reference execution. Lexical expansion, external replies and native rendering have separate trust boundaries. The editor can report an unfinished expression's type and exit duties with [typed holes](../../editors/vive/README.md#typed-holes). Executable builds require the completed program.

[Inspect a call](../design/checked-declarations.md#inspect-a-call) to see live places, loan origins, granted effects, and the admission decision for a proposed line. `./dev coverage` reports a separate result for each proof with its hypotheses or the first unsupported instruction. The ordinary Reference frame certificate covers occupancy and the origin of references across calls. The [deque read theorem](../bench/resource/README.md) also establishes the exact element selected by a passed lookup shape. Neither certificate establishes the behavior of optimized native code.

The typed-storage [checked declaration query](../design/checked-declarations.md) uses the compiler's source loader, checker and procedure-name scope. `Vive.Core.Declarations.fromFile` selects the public view; `withinFile` selects the entry file's lexical view, including its local private procedures and ordinary shadowing. `ofProgram` accepts a parsed program and optional caller origin. A source error anywhere in the linked program, including an imported private body, prevents an interface result. The file loader visits the entry module first, then imports depth first in source order; shared or cyclic imports appear once at their first visit. Procedures and nominals retain textual order within each module.

The compiled `declarations` command and its interpreted entry point also accept `--snapshot FILE...` and `--sources FILE...`. Core loads the selected files together. Their version-1 JSON replies include the canonical path of the first file as `entry` and an ordered list of canonical path and exact text pairs as `sources`. With several input files, `roots` lists their canonical paths in command order. Each dependency appears once, including lexical Surface imports linked into a single Core module. A snapshot checks those same texts and includes the public `interface`. A sources-only query reports the loaded texts even if a procedure body fails type checking. When an import resolves to a different path, both queries include `aliases`, an ordered list of requested and selected path pairs. Compare the roots, sources and aliases with the original snapshot before reusing its interface. For typed modules in namespace directories, `moduleRoots` gives the base paths needed to preserve dotted imports when moving the files.

A declaration query reports a generic procedure once, with formals in
terms of its ordered `params`. For each parameter restricted to
floating point, `finiteDomains` maps its name to `["f32", "f64"]`.
The public query includes exported procedures. The lexical query also
includes private declarations in the defining file. Native entries
have concrete signatures.

Each procedure reports its source name, type parameters and key/order bounds, and its formals in declaration order. A formal supplies its resolved type, `entry`, `ok` and `err` occupancy bits, and any single returned-loan or anchored-record view source in `loanFrom`. Type aliases resolve to their denoted types; private procedure freshening does not replace the reported source spelling.

The nominal list retains linked record identities and projects their type parameters, declared resource/host-owned flags, nullable declared `anchor`, the required slot type in `anchorView` for a single anchor, pack/unpack permission and readable fields for the selected origin. A reference-root anchor projects as `anchorView: ref<Root>`. A direct slice anchor projects as `anchorView: slice<T>`. An anchor preserves the nominal's declared type parameters; each formal's resolved type and `loanFrom` identify the required concrete view association. The anchor type alone does not identify a caller's live view. Host-owned types expose no source representation; an explicit readable field grants no construction or mutation.

#### Interpreting the declaration metadata

For a `val` formal, the checked declaration includes `valueInput: true` and reports the source name and live occupancy on entry and both exits. Generic specialization preserves that name and the concrete formal types. [Checked declaration example](../bench/scalar-inputs/ValueBindings.lean)

For a result with several declared origins, the JSON query reports their source names in `loanFromAny` and sets `loanFrom` to null. A single-origin result retains its `loanFrom` string. Alternative-origin results omit `pairedFrom`. These are static possible dependencies, not the origin selected at runtime. A frontend must preserve all listed dependencies; the query does not relax exact-view or single-receiver owning-host limits.

A paired formal instead reports its ordered source-name pair in `pairedFrom`, with `loanFrom` null and `loanFromAny` omitted. Its nominal reports the ordered root types in `pairedRoots`; the role field names in `pairedFields` are visible only to an origin allowed to pack or unpack that nominal. The role order is independent of physical field order. A null `anchor` alone therefore does not mean a nominal has no scoped dependency. Query metadata neither grants construction access nor replaces the caller's actual live-view obligations.

For a projected scoped wrapper, the nominal's nullable `anchorField` reports its fixed source field only to an origin allowed to pack or unpack that wrapper. Other callers receive no field name, while the outer `anchor` remains visible. Readable fields of the outer record do not grant access to the wrapper's nested representation or substitute for the exact projection checked at a transfer.

A checked nominal projection MUST include `hostView: true` for an actual
borrowed `host` declaration, including an unused or empty schema. Ordinary
records, resources and opaque host-owned records omit this optional property.
This classification comes from the checked declaration, not its fields or
occurrence in a procedure signature. Queries preserve their existing nominal
order, field visibility and `constructible` facts. The marker grants no host
execution or field-access authority; `constructible: true` does not permit
packing or storing a borrowed host value. An older reply without the marker
cannot authorize a new host connector. [Checked query contract](../design/checked-declarations.md)

Exit occupancy is conditional on taking that ordinary exit. It supplies no mask for a trapping path and selects no cleanup or protocol-completion policy. The nominal `resource` flag describes a declaration: an ordinary record with `resource: false` may still contain a resource and require cleanup. Read the [generic requirements](#generic-requirements) to identify disposal duties, including those conditional on a selected callee faulting. A frontend must choose the library's finalizer explicitly and check its complete lowered client with Core. Querying a foreign declaration grants no authority to execute it; the declaring-module host grant remains required. The Lean/JSON projection supplies no native layout or C/Rust refinement theorem.

Surface exposes this existing projection through its query-only `core-api` tool; see [VC-012](../../surface/spec/SPEC.md#vc-012) and its [independent adapter evidence](../../docs/spec/results/surface-query.json). The wrapper adds no Core instruction, custody rule, native operation or immutable-source guarantee. Complete lowered clients and foreign execution grants remain separate admission steps.

For Vive callees, literal and repeated scalar-call admission depends on the complete checked bodies, including formals reached through recursive helpers. Public formal types and exit occupancies alone do not certify this preservation. A body change that writes a selected scalar or forwards it to an ineligible receiver can change source admission without changing those declaration fields. The complete linked client must still pass Core checking.

Shared field and word reads and borrowed comparisons can preserve a scalar when their checked writes exclude its slot. If a supported primitive has no write summary, its explicit operands and destinations must exclude the selected slot. The register then keeps its value on either ordinary outcome. A callee that writes `buffer.capacity` into the selected formal cannot receive a literal in its place. A declaration summary alone does not establish this fact. Byte-window descriptor exclusions and the separate direct trusted foreign-leaf boundary remain in force.

#### Earlier Surface module profiles

The [original studies](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/spec/SPEC.md#earlier-surface-module-profiles)
record separate value and resource profiles. For current composition
read [name resolution](../../surface/spec/SPEC.md#s-module-001),
[borrowed inputs](../../surface/spec/SPEC.md#s-module-006) and
[owning results](../../surface/spec/SPEC.md#s-module-012).

## Host leaves and callable exports

<a id="vc-013"></a>
### VC-013 - The selected host path must admit the values

A host export lets an application call a public Core procedure. A foreign leaf
lets a Core procedure call code supplied by the application. Both directions
use the procedure's checked frame. The frame identifies live inputs and the
values available on each ordinary exit. The chosen interface determines how
those values cross the boundary and which obligations the caller accepts.

| Caller or provider needs | Interface | What crosses the boundary |
| --- | --- | --- |
| Call Core from C or C++ | [Native C wrapper](#native-c-wrapper) | Values and synchronous views, with a status and success outputs |
| Read an existing C struct | [C record mapping](#mapped-c-records) | Pointers to the caller's objects and their counted members |
| Lend Rust data | [Rust binding](#borrowing-application-records-from-rust) | Call-scoped borrows and the selected exit's payload |
| Keep Rust values inside Core owners | [Experimental owning host](#experimental-owning-rust-host) | Explicitly granted values, ownership transfers and receiver-bound loans |
| Supply a C function to Core | [Foreign providers](#calling-a-c-provider) | The declared inputs and exit-specific outputs, with an explicit grant for the declaring module |
| Call back into Core from a provider | [Synchronous callbacks](#synchronous-callbacks) | A typed function pointer and a context valid during the provider call |
| Implement a leaf using native math or instructions | [Floating-point environment](#native-floating-point-environment), [assembly](#native-assembly) | The leaf's checked frame and the selected target's execution policy |
| Consume an export in a build | [Export metadata](#native-export-metadata), [embedded exports](#embedded-c-exports) | Generated declarations, C units and provider requirements |
| Bind a Core procedure from Surface | [Surface bindings](#binding-a-core-procedure-from-surface) | Source arguments mapped onto Core formals and both exits |

Run individual `lake exe nativeC` commands from `core/`. For a complete
compile-and-link example, see the [native build guide](../tools/native.md).
The [CPU profiles](../../docs/spec/CPU.md) define target support.

#### Native C wrapper

`nativeC export FILE PROCEDURE C_SYMBOL` emits a C wrapper for the selected
public procedure. The ordinary status interface passes live arguments in
formal order, followed by a writable pointer per success result. For a
logical declaration, pointers follow `->` order, including any returned
take that arrived by value. For a physical frame, select initially vacant
slots live on success in formal order. The generated declaration gives
the precise type of each parameter. Inputs include words, booleans, fixed
scalars, inline arrays and public C products, as well as borrowed host
records, counted slices, strings, word spans and byte views. A word span
crosses as a pointer and an element count. A byte or text view crosses as a
pointer and a byte count. Host record fields follow declaration order and
their names derive from Core field names. The caller supplies live, correctly
typed backing for all nested descriptors throughout the call.
[Entry admission](../Vive/Core/HostEntry.lean) · [Wrapper generation](../Vive/Core/Native/HostABI.lean) · [Mixed host and storage example](../tests/integration/checked_optimizer/hosts.vive)

The wrapper symbol MUST be an ASCII C identifier beginning with `vive_`.
Choose this name independently of the Core procedure name. The frame
runtime, generated workers and their private helpers use `vv_rt_`.
Private worker numbering cannot reserve a public wrapper such as
`vive_init` or a C provider outside that namespace.
Raw C providers must avoid `vv_rt_` and `main`.

For a public `repr C` product or a fixed array with a C object representation,
the parameter mode determines how the caller supplies the object. The status
wrapper and the [struct-returning wrapper](#returning-a-c-struct) use the same
input convention. In the table, `T` denotes the corresponding generated type
in each host language.

| Source formal | C parameter | Rust value-root companion | Access during the call |
| --- | --- | --- | --- |
| `x:T` | `T` | `T` | A copy of the object |
| `x:ref<T>` | `const T *` | `&T` | Shared access to the caller’s object |
| `edit x:T` | `T *` | `&mut T` | Exclusive access to the caller’s object |

For an ordinary logical input, the exporter rejects a possible write
to the by-value object, including one in a helper or on the refusal path.
Use `edit x:T` to publish the write or `val x:T` to edit a detached copy.
Explicit physical procedures keep their declared frame contract.

Before entry, the wrapper checks pointer alignment, conflicting address ranges
and field refinements. An edited object must be disjoint from every other
borrowed input and each result pointer. The caller supplies a live object of
the declared type for the duration of the call. [Object checks](../Vive/Core/Native/Object.lean) · [Wrapper generation](../Vive/Core/Native/HostABI.lean)

An `edit` scalar takes a writable pointer of the declared width, even
if the worker only reads it. It has the same admission and write visibility
rules as an edited product. The Rust caller supplies `&mut T`.
Other scalar inputs pass by value.
The mode follows the logical formal to its physical position, including after
a flattened product or a rename and when loading a package archive. [Mixed implementation](../tests/integration/packages/interop_calls.py) · [Source and archive cases](../tests/integration/packages/native_ownership.py)

##### Result publication and visible writes

| Point reached | C status | Result pointers | Edited inputs and mutable views |
| --- | --- | --- | --- |
| Entry checks refuse the call | `false` | Untouched | Untouched |
| Worker returns `ok` | `true` | Written in success result order | All completed writes are visible |
| Worker returns `err` or faults | `false` | Untouched, including slots live on the Core error exit | Completed writes are visible |

In the [packet example](../tests/integration/objects/packets.vive), `mark`
copies `other.serial` into `p.serial` and then reads `p.values[index]`.
An invalid tag or overlapping packets causes refusal before the copy.
With valid, disjoint packets and index 3, the copy completes before the
three-element array refuses the read. The caller sees the new serial and
the original value at the result pointer. [C caller](../tests/integration/objects/client.c)

The worker stages its results until success. Stores through a mutable view
take effect in program order. For example, if a byte store succeeds and the
next store refuses an out-of-bounds index or a value above 255, the first
byte is already visible. A failed window check prevents entry to the window's
callee. The caller still observes any writes made before that check.

An outputless entry returns just `bool`. An empty parameter list is emitted
as `(void)`. The Reference host API reports successful named results in
`RunReport.outputs` and an empty list on refusal or fault. Success can itself
have an empty list, so inspect the status. `RunReport.word` returns
`some w` for exactly one reported word and `none` for an empty list or
multiple results. Before execution, `runWords` requires a declaration
with word formals and exactly one initially vacant result that is live on
success. The positional CLI accepts integer, Boolean and floating payloads
and follows the declared result order on either exit.
[Reference host API](../Vive/Core/Reference/Host.lean) · [Positional CLI](../Vive/Compiler/HostCall/Command.lean)

##### Borrowed memory

The caller supplies initialized, suitably aligned storage for the duration
of the call. Read-only views can overlap. Each nonempty writable view must
be disjoint from the other active views. Result storage must be disjoint
from other results and nonempty views. An empty view needs no backing and
may have a null data pointer or share a result address.

For a view or multiple results, the wrapper checks ranges and conflicting
overlaps before execution. Word spans also require a representable byte
extent and alignment for nonempty storage. The single-result interface
without views relies on the caller to provide valid result storage. Entry
checks cover the full borrowed extent even when the body later selects a
smaller window. `ByteRanges.export_results_iff` relates the interval checks
to compatible loans in the model. On wide signatures the wrapper can
sort opened writers by their inclusive last byte and search this index
for each reader. [The interval theorem](../Vive/Core/ByteRanges/Sorted.lean)
equates that test to the pairwise checks. For word results alone,
[`word_result_apart`](../Vive/Core/ByteRanges/Overlap.lean) shows
that an aligned nonzero start fits and that only equal aligned starts
conflict. They always select the same bucket. The C indexing, sorting,
search and address arithmetic remain trusted. Allocation provenance, lifetime and
suitable storage remain the caller's responsibility.
[Word-span host fixture](../bench/read-span/README.md#public-word-span-entries)

##### Returning a C struct

Select `--value-root SYMBOL` in the current source group, or include
the symbol in the package's `native.value_roots`, to return
`struct SYMBOL_result` by value. The first member is `bool ok`. An entry
with refusal fields also has `bool refused`. Next come success results
in order, then refusal results that do not reuse those slots. A word
or boolean result uses `uint64_t`. Other admitted value types use their
generated C representations. The member name is `out_NAME` for a source name
matching `[A-Za-z_][A-Za-z0-9_]*`, or `outN` using the zero-based position
of its first occurrence in the success list followed by the refusal list.
Both exits use the same member for a shared slot. When an implementation
renames a slot, use the public declaration's name for the struct member
and for an edit reported by the positional CLI.

Success sets `ok`. Ordinary refusal with output fields sets `refused`.
Each publishes the fields live on that exit and zeros the rest. A fault,
entry failure or refusal without a payload returns a zero-initialized struct.
Edited inputs and mutable views follow the publication table above.
An admitted loan is a `const T *`, `vv_bytes`, `vv_mutbytes` or `vv_slice`
field. Keep each lender live and respect its read or edit permission
through the last use of the corresponding field. The
[lookup example](../tests/integration/checked_optimizer/host_driver.c)
borrows bytes on success and a field of a different input on refusal.
An exposed, copyable product, variant or array with a private layout
can be a fresh result on either exit. Its field has the same
`vv_snapshot_T` type as an ordinary status result. A selected snapshot
is ready to pass to a worker. The other snapshots are vacant. Every
constituent needs public fields or readable cases.
A snapshot input also needs constructible fields and cases. It uses
the status ABI's carrier pointer. A take that returns in its original
slot restores the input's readiness in place and needs no result field.
Owning handles require their own interfaces. `export-many` writes a matching header
and removes its generated value header when the symbol returns to pointer
mode. `export-local` embeds the type in its generated unit.
[Host result fixture](../bench/host-results/README.md) · [Object declarations](../Vive/Core/Native/Object.lean)

Given a worker status and slots matching a checked Reference outcome,
[`ABI.callable_exit`](../../proofs/lean/ViveProofs/ABI/Publication.lean)
establishes which live slots the issued wrapper plan reads. A fault reads
none. The C compiler, worker correspondence and caller storage have separate
obligations.

With `nativeC export-many --rust-bindings`, each value root also emits
`SYMBOL.rs`. Its `call` returns a `#[repr(C)] Output` with the same status
and payload fields as the C result. The [parameter modes](#native-c-wrapper)
determine whether it takes each inline object by value, by `&T` or by `&mut T`.
The companion lends read-only bytes as `&[u8]`, writable bytes as
`&mut [u8]`, word spans as `&[u64]` and text as `&str`. Typed references
and views use Rust references and slices of the generated type.
Returned loans are raw pointers or `RawSlice` descriptors. The
`data` pointer addresses the first element and `len` counts elements.
The safe [`bind-rust` interface](#borrowing-application-records-from-rust)
ties each result to its lender's lifetime.
Use `Snapshot::new(value)` to supply a snapshot. A read or a copy
borrows `&Snapshot<T>`. An edit or a take borrows `&mut Snapshot<T>`.
`get()` returns `Some(&T)` while the carrier is ready and `None`
for a vacant carrier, including a result on the inactive exit.
The companion's `values` module uses the same source names as
`bind-rust`, including when the file reexports only a procedure.

Two conditions make `call` unsafe. For a reachable foreign provider, the
caller upholds its preconditions and emission requires a grant for its
declaring module. For raw host records or host slices, the caller supplies
live objects matching the generated C header for the duration of the call.
A raw record crosses as an opaque pointer and a raw slice includes its
length. For lifetime-bound record accessors, select
[`bind-rust`](#borrowing-application-records-from-rust). Only value roots
emit a Rust companion in a mixed batch. Regenerating a symbol without Rust
bindings removes its recognized generated companion.
[Rust companion generator](../Vive/Core/Native/RustBindings.lean)

##### Copying a buffer or keeping a slot store

The copied-buffer interface admits an owner input and one word result. It
applies the initial bank0/epoch0 allocation policy before copying input,
including when the worker needs no bank frame. Checked code operates on the
private copy. The caller retains the original allocation.
[Copied-buffer example](../tools/native.md)

A copied word input can select `--workspace-root SYMBOL`. Its first C argument is an exclusive `vv_word_workspace *` from `vive_frame.h`. Zero-initialize it, or supply disjoint caller-owned word storage with a capacity and a null release callback. Growth uses the export’s allocator. Call `vv_word_workspace_dispose` when the caller is finished. Every invocation copies the input into private storage. A warmed workspace can satisfy the copy without a fresh heap allocation. A denied admission or failed growth preserves the workspace and result. The compiler admits this ABI when the checked procedure preserves the input owner header and has ordinary exits. The input, result and workspace storage must be disjoint.

A C status export can retain several owners across calls. Both
`slots<T>` and `buffer<T>` can hold private values. A buffer exposes
its initialized elements to the host only for C objects whose scalar
leaves admit every bit pattern. For other residents the host holds an
opaque handle and can call Vive to borrow a public field or an active
payload. Each owner must remain live on both
ordinary exits. Residents must support disposal and contain no
call-scoped loans, even in nested storage.

Zero-initialize a `vv_slot_state` or `vv_buffer_state` and pass its
address in the formal position. A shared `ref` takes a const handle.
Before binding any editable handle, the wrapper checks handle addresses
and rejects failed handles or a disposer from a different storage type
or package. A shared handle is never bound. The caller must keep
editable allocations separate from other inputs and results. A fault
unwinds live owners and disables the editable handles. Shared handles
survive. Use `vv_slot_state_dispose` or `vv_buffer_state_dispose` to
release remaining storage and reset the handle before unloading the
module. Each invocation uses fresh auxiliary banks.
[Store lifecycle](../design/packages.md#keep-private-state-between-c-or-c-calls)

For `slice<T>@source` or `ref<T>@source`, the status ABI publishes a
`vv_slice` or a `const T *` in the caller's result slot on success.
The named lenders must be retained caller storage. References, slices
and persistent handles can lend a C object. A local copy of a value
parameter cannot. C and C++ callers must keep the original backing
storage alive and unchanged through the last use of every result.
Refusal leaves earlier results in the caller's output slots untouched.
[Typed projection](../design/packages.md#grow-a-buffer-and-lend-its-contents)

A `view<T>` or `mutview<T>` result publishes `vv_bytes` or `vv_mutbytes`
with a length in elements. When each named lender is a view over the
same `T`, the result can include restricted fields such as booleans.
With any other lender, `T` must admit every bit pattern.
The [cells example](../../surface/spec/examples/observations.vive)
lends a mutable subrange of the caller's records.

A fresh result may be a private product, variant or fixed array of
copyable, forgettable values. The status ABI stores the snapshot in caller
storage, with a lifetime independent of the original store. It cannot
contain a resource, loan or open interface. Before entry,
the wrapper validates readiness, the active case and its scalar domains.
A logical read or `val` passes a copy to the worker. A shared reference
lends the stored value. An edit retains writes on either ordinary exit
and invalidates the snapshot on fault. A take clears readiness on entry
and restores it only when the worker returns the same slot live.
[Snapshot example](../design/packages.md#keep-a-value-after-its-store-changes)

A private product, variant or fixed array that requires disposal can
also live inline in host storage. Its layout must be closed, mobile,
disposable and free of call-scoped loans. The defining package owns
the disposer. Only a fresh success result can fill a vacant carrier.
A retained edit requires a live carrier of the same type and package.
Ordinary refusal retains earlier edits. On a fault
the worker settles editable owners and the wrapper marks them vacant.

A status entry may take such an owner. The caller must end all loans
and supply the original carrier for exclusive access. All entry checks,
including the disposer and range checks, precede transfer. A failed
check or failure to disable cancellation leaves ownership unchanged.
The wrapper clears the disposer before invoking the worker. On success
or refusal it restores the disposer exactly when the original input slot
is live on that exit. This slot is never a fresh result. On a worker
fault, the worker unwinds outstanding owners and the carrier stays vacant.

The [owner proof](../../proofs/lean/ViveProofs/ABI/Publication.lean)
relates these disposer updates to checked slot occupancy given an accurate
worker status. The [cancellation proof](../../proofs/lean/ViveProofs/Protocols/Native/Emission.lean)
orders the protected steps. Native checks and valid host addresses remain
trusted.

A shared reference can select the whole owner or a private field.
For a private owner type `X`, a C status entry accepts `vv_read_X` by
value. Use `vv_borrow_X(&owner)` on a live `vv_owned_X`. A projected
result and an open method's `ref<X>@self` result both use `vv_read_X *`.
The Rust callback slot for this C result stays opaque.

For C++20 with `VIVE_CPP_SPANS`, `vive::borrowed::get_if` can
collect the fresh public values and loans of a status export.
It returns a single public reference as a nullable pointer, another
single result as an optional, and several results as an optional tuple
in declaration order. The caller still supplies every live input.
Refusal leaves the result empty and preserves the worker’s edits.
Pass `vive::borrowed::values` as the first argument to collect the
complete result with native floating scalars. Each `f32` input takes
a `float` and each `f64` input takes a `double`. The conversion
preserves the bits in both directions. Loans, record fields and
integer slots keep their ABI representations. Without the tag, the
floating scalars use unsigned words.
The inline form owns the destination slots. It validates the inputs,
including their mutual disjointness where required. The C entry
additionally validates disjointness with caller-supplied result slots.
[Collecting public results](../design/packages.md#collect-results-in-c20)

The status entry checks the descriptor and the type's package disposer.
An open method's caller checks both before publishing any result.
Copying the descriptor grants read access only. The host must keep the original
owner live and stationary until the last derived loan ends. It must not
edit, move or reset the owner during that time, even through a callback.
The checks cannot establish the lifetime of external storage.
[Owner and loan examples](../design/packages.md#own-a-private-record-in-the-caller)

In a C++20 host, [`vive::local_shared<T>`](../design/packages.md#keep-a-version-alive-across-a-callback)
holds a mobile owner at a fixed address on one thread. Handle copies
lend read access. Only the sole handle can open an edit. That edit
vacates the handle and restores it on scope exit if it is still vacant.
A nonempty replacement survives. The host must keep the slot alive
through the edit and retain a handle through the last use of each
borrow.

`update(make, apply)` uses that in-place edit for a sole handle.
Otherwise it retains the previous version, if any, before calling
`make()`. It passes `apply` the editable target, the handle count at
entry and a read-only handle to the previous version when shared.
A true result publishes the fresh target over any nested replacement.
A false result or exception leaves any nested replacement in place.
An in-place edit does not roll back. The C ABI and checked loan rules
are unchanged.

For a reserved sparse slot, `state_put(edit entries, index, move item)`
refuses an occupied or out-of-range index and returns the item to
the caller. `state_insert` disposes of a refused item.

The `slot_state` library supplies `state_install(edit state, item)` for one resident. It reserves space for slot zero and transfers the item into that slot if vacant. Allocation failure or an occupied slot disposes of the incoming item and preserves the prior resident. A caller may retry initialization after refusal. [Library source](../std/slot_state.vive) · [Queue client](../tests/integration/packages/queue/)

For a single-resident handle, `expand EnsureState state (make())`
evaluates `make()` and installs the result only when the handle is
empty. An occupied handle skips the expression, including its effects
and possible refusal.

The generated C++ header provides a move-only `vive::slot_state` owner. Pass `get()` to the package exports. Destruction or `reset()` disposes of the handle. Moving transfers the handle and leaves the source reusable, and move assignment disposes of the previous destination. Keep the library loaded through the last disposal. [C++ lifecycle](../design/packages.md#keep-private-state-between-c-or-c-calls)

With `VIVE_CPP_SPANS` in C++20, an ordinary flat export is available
under its public name in `vive::borrowed`. When no parameter needs an
adapter, that name denotes the C function itself. Choosing a local inline
entry with `vive::entry` works with either spelling.
`vive::borrowed::bytes(range)` lends the object representation of a
sized, contiguous borrowed range of trivially copyable elements.
The byte span preserves the elements' constness. After an edit, the
caller must ensure that each object still has a valid representation.
An input window or slice that backs a returned loan rejects temporary
owning containers. Its backing storage must remain live and stable through
the last use of the result.
[Calling an export](../design/packages.md#pass-borrowed-ranges-from-c20)

Both typed and opaque buffer owners report `empty()` when their initialized
length is zero. On a typed lvalue, `buffer[i]` borrows the element with
the same bounds and lifetime requirements as `buffer.span()[i]`. A const
lender gives a const reference. Temporary owners cannot lend an element.
[Buffer example](../design/packages.md#grow-a-buffer-and-lend-its-contents)

Under `[native]`, `call_sites = ["vive_append_pair"]` requests a C++17 `vive::call_site<&vive_append_pair>` alongside the ordinary C entry. The object caches numeric addresses and extents. Each invocation validates the current inputs, handle types, minimum lengths and faults. New addresses or growing extents require fresh range checks. The caller supplies live storage on each invocation and a separate call site for each concurrent invocation. [C++ calls](../design/packages.md)

A [bound call](../design/packages.md#bind-stable-storage-once) checks a status export's ranges once. By default the frame retains the input addresses, range descriptors and output locations. Keep that storage live and fixed until reset. Each invocation supplies the current by-value inputs and checks refinements, handle state and faults. A failed bind, a reset or relocation invalidates the frame. The worker, cancellation scope and publication rules are shared with the ordinary entry.

For a taken private owner, binding records the address without taking
ownership. Each invocation must supply a live carrier at that address.
This applies even when the input is absent from `native.reborrow`.

An entry in [`native.reborrow`](../design/packages.md#pass-a-fresh-loan-to-a-bound-worker) enables a bound call and names its flat borrowed inputs by their public names. For these the frame stores only numeric addresses and element counts. Invocation supplies these loans together with by-value inputs in declaration order. A different address or count refuses without running the worker or changing the binding. A match permits reusing the range checks. All accesses use the current loan. This also applies when a single-method callback invokes the bound entry directly.

A method range can supply one reborrowed object of the same element
type and access mode. The C++ adapter requires exactly one element
and forwards its address. All other logical inputs must still match.
A pointer and an independent integer do not form a range.

An inline entry may pass a fresh store from a compiled worker to a
taking method or release the local store after its loans end. The
library supplies the disposer for ordinary exits and faults.
Allocation and changes to the store descriptor remain in the library.

With `VIVE_CPP_SPANS`, the C++20 [`vive::borrowed::call_bound` adapter](../design/packages.md#watch-the-arguments-that-can-change) accepts all inputs and outputs in their original order. Mark retained storage that can change with `vive::borrowed::watch`. A change to a watched or reborrowed address or count binds the current arguments. A failed bind invalidates the frame and skips the worker. An unchanged watched input uses its saved pointer. Reset before its loan expires. The typed adapters reject temporary owning containers for retained ranges.

A first bind or a change to a writable range checks separation anew.
If the writers stay fixed, a flat binding can reuse the checks for
unchanged readers. Each new read range must be valid and disjoint
from every writer, including the frame and results. The
[range theorem](../../proofs/lean/ViveProofs/Renderer/Views/Runtime.lean)
establishes equivalence to full admission given a previously admitted
frame and matching intervals. Native address comparisons and host
storage lifetimes remain trusted.

A `slice<bytes>` parameter borrows an array of immutable byte views. `slice.get block entries index ?` supplies the descriptor at that index, including an empty view. The selected descriptor retains its parent loan. A vacant
`block?:bytes@entries` result can receive the selected row directly.
An incoming descriptor cannot be rebound. The result preserves the
selected address and length. An out-of-range index refuses.

The C entry takes a `const vv_bytes *` and an element count. Keep the descriptor array and every nonempty region live for the call and until any returned loan ends. The wrapper checks their extents and separation from every writable argument and output. Read-only regions may overlap. A zero-length region can have a null pointer. A bound call checks every row at bind time. Keep every row's address, length and backing storage valid until reset. Payload bytes can change between calls. Watching the table compares only its address and row count. Reset before editing any descriptor in place. A call site cannot cache a descriptor table. An explicitly granted assembly leaf can consume the descriptor pointer and count. [Segmented inputs](../tests/integration/native_assembly/segments.vive) · [Native and inline clients](../tests/integration/packages/native_exports.py)

A returned `slice<bytes>` borrows the table itself. A C status result
uses `vv_slice` with `vv_bytes` elements. The C++20 result is
`vive::borrowed::slice<vv_bytes>`. Keep the descriptor storage and
the byte regions it names alive and unchanged until the last use of
the result.

#### Reading a host record

Declare a borrowed record with `host Record field:Type ...` or indent its
typed field groups below `host Record`. Use `Row[]` for a borrowed
sequence of host records and `str[]` for a sequence of strings.
Their physical slot types are `slice<Row>` and `slice<str>`. Type aliases preserve
the field type and its borrow. Bind a read-only input
with `val` and declare scratch with `locals`. A procedure can project
a field, call a scalar helper and write to an owned buffer in the same
checked graph. The following procedure reads one word from an application
record.

```vive
pub host Point value:word

pub fn read_point(point:Point) -> result:word ! result
  return point.value
```

An indexed host path resolves every segment against the selected public schema. It can traverse multiple host-record slices before a scalar read, text comparison or leading capture. Evaluate each index after its receiver. Failure closes acquired handles in reverse order and settles only duties still live after the failing step. See [host selections](../../surface/spec/SPEC.md#s-library-008).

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
C and Rust projection files resolve record names in the exporting file's
scope. Here `import member_fields (Payload as Detail, Row, Group, checked_amount)`
makes `Detail.ready` and `member_fields.Payload.ready` name the same field.
Rust's generated trait and value types prefer an unqualified name.
If a reexport exposes only a qualified spelling, Rust keeps the
issuer’s short name when it still identifies the same type. A projection
that uses the qualified spelling keeps that name. Within one scope,
ties between aliases are resolved in lexical order.
For a reexport, the exporting file's imported and public names take
precedence. Both adapters follow the intermediate public reexports
toward the file that declares the procedure. Workers from one file
share the intermediate scopes common to their public routes.
If the exporting file declares a private `Row`, `Row` still
selects the imported procedure's type. A projection can use `::Row` for
that type, reserving `Row` for the exporting file's private type.
This also works when the imported procedure’s module publishes `Row`.
Nested types outside both scopes use their declared
module name when unambiguous, otherwise the defining file's
[import qualifiers](../../surface/BUILDING.md#inspect-a-call).
If an imported or public name binds that spelling to a different type, prepend
`::` to select the defining file's type. Both projection files accept
these names as written. Rust escapes them for its generated trait.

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
member_fields.Payload.ready ready
```

| Mapping | Meaning |
| --- | --- |
| `include members.h` | Makes the C types visible to the worker and its header. A translation unit may also define them before the generated code. |
| `type Group struct batch` | Binds a logical record to the application's C type. |
| `Row.visits hits` | Reads a member path relative to its object. Integer members use C conversion to `uint64_t` or `bool`. Use `self` for the object itself, including a scalar typedef. |
| `Row.detail values address` | Takes the address of an embedded record. A pointer member supplies its pointee directly. |
| `Group.rows active.data count active.size` | Borrows a counted array with the extent given by another member. |
| `Row.label name array` | Derives the extent from a fixed C array. Text lengths count bytes, including embedded zeros. A `slice<str>` contains `vv_bytes` descriptors. |

The C compiler checks member and element types and determines offsets and
strides from the application's declarations.
[Binding](../tests/integration/checked_optimizer/members.c-host) · [C types](../tests/integration/checked_optimizer/members.h)

`borrow Group active` limits the borrowed part of a direct `Group` argument to its `active` subobject. The default is the whole object. A `borrow` line can name several addressable subobjects. They must cover each mapped member path and its count. The wrapper checks the root pointer, the ranges of those subobjects and the storage of immediate counted members against writable views and outputs. This permits a writable output in a disjoint sibling field. A negative count, an overflowing byte extent or a null pointer for a nonempty immediate counted member refuses before entry. These checks stop at immediate descriptors. The caller supplies live, initialized, correctly typed pointees with valid extents and disjoint writable storage throughout the borrow. [C caller](../tests/integration/checked_optimizer/host_driver.c)

The root arguments stay valid for the synchronous call. A record, text or slice obtained by `field` or `get` is a derived borrow. An external provider, assembly leaf or opaque linked worker may invalidate it. Before optimization, Core checks each use through copies, control-flow joins and helper calls, distinguishing success and refusal. When a use may follow invalidation, export fails at that use. Project again from the root after the call, including a fresh index check when selecting an element. Previously read scalars remain usable. A provider that updates a descriptor must restore valid backing and extents before either return. A `preserves C_SYMBOL` line promises that the named external provider preserves the lifetimes and contents of mapped storage on both exits. The provider may edit disjoint storage. Its declaring module still needs the ordinary foreign grant. [Callback examples](../tests/integration/checked_optimizer/host_callbacks.vive) · [Host integration](../tests/integration/host_views.py)

#### Borrowing application records from Rust

A Rust binding selects a public monomorphic entry through `nativeC bind-rust FILE OUT_DIR PROCEDURE SYMBOL`. The exporter writes the native C worker and a thin Rust interface. Words and booleans cross the ABI as scalars. Byte and word slices borrow the original allocation. Mutable bytes take an exclusive borrow. Rust can lend `&[u64]` as a word `owner`. Every worker that receives this owner must retain it on both exits. It may read the length or elements and forward the owner to another worker under the same rules. A [worker](../tests/integration/host_text/owners.vive) may edit and drop other owners it creates. A Rust host can bind arbitrary record types through lifetime-bound accessors. C receives opaque references, element strides and accessors for the duration of the call. Nested strings and slices remain borrowed.

For the `Point` example, run the following command from `core/`.

```sh
out=$(mktemp -d)
lake exe nativeC bind-rust spec/examples/host.vive "$out" read_point vive_read_point
```

For a logical function, each payload follows its declared order and includes
any by-value input taken and returned in its original slot. For a physical frame,
each payload selects the initially vacant formals live on that exit in
declaration order. The Rust return type depends on the two ordered lists.

| Result slots | Rust return |
| --- | --- |
| Refusal has no result | `Option<Success>`, including `Option<()>` when both lists are empty |
| Refusal has results | `Result<Success, Refusal>`, even when the same slots supply both payloads |

An inline result can be a scalar, fixed array, record or variant. Every nested
type must admit copying and forgetting. Record fields must be open to the
caller. A variant can be sealed if callers may match its cases. The Rust
binding names concrete records and variants in its `values` module.
Record fields keep their source names. Fixed arrays use the binding's
`Array<T, N>` type with a public `data: [T; N]` field. An empty variant case
has no fields. Other cases have positional fields in declaration order.
Only the selected alternative carries a payload.

An inline input uses the same Rust representation. Every nested type
must be constructible by the caller and admit copying and forgetting.
An ordinary, `val` or `take` input passes by value. A shared reference
uses `&T` and an edit uses `&mut T`. A typed slice or view uses `&[T]`
or `&mut [T]` according to its access mode. Before the worker runs,
the binding checks integer domains in inline values, shared references
and every slice element. It reads only the active arm of each variant.
The worker checks a view element when it reads that element.
An ordinary refusal preserves edits that preceded it.
[Input examples](../tests/integration/host_text/inputs.vive)

A loan result borrows storage from its named, retained inputs. An
ordinary reference returns `&T`, a slice or shared view returns `&[T]`
and an exclusive view returns `&mut [T]`. Each possible lender must
outlive that result. Independent results can have different lifetimes.
A byte window can borrow a retained reference or octet slice, including
[either of two inputs](../tests/integration/host_text/choose.rs).
A `bytes[]` input or result borrows a slice of `Bytes` descriptors.
Each `Bytes::new` borrows the input octets. For `Bytes<'a>`, `as_slice`
returns `&'a [u8]`. [Row example](../tests/integration/host_text/rows.rs)
If all possible lenders are views over the same element type, a
returned view can borrow their Rust elements directly. Otherwise
elements must be unrestricted. A mutable result in that case must
also have no padding because assigning a Rust value can leave
padding uninitialized in the backing bytes. An empty window
returns an empty Rust slice. [Loan example](../tests/integration/host_text/detail.rs)

For example, the [lookup worker](../tests/integration/host_text/results.vive)
returns `Result<values::Reply, values::Missing>`. Its
[Rust caller](../tests/integration/host_text/results.rs) distinguishes
`Ok(Reply::Empty)` from `Err(Missing::Denied)`. Rust uses the same name
resolution and escaping rules for these values as for host records.
If several instances share a name, each uses its full type label with
the same source spellings for its arguments. The C and Rust declarations
agree on record alignment and on the discriminant preceding a variant’s
payload union. Compile the two files together.

A nonzero error payload or a partially computed position reaches the caller
when its slot is live on refusal. Internal calls, including checked recursion
and byte windows, follow the declared exits. A host accessor's projection
cannot escape the call.

An out-of-domain integer argument can prevent entry. When the worker
declares refusal results or requires floating-point admission,
`evaluate` panics on entry rejection. Otherwise it gives `None`.
No worker edits or payload are available in either case.

`bind-rust` rejects an entry whose worker requires scheduler banks or
can fault. It also rejects a native layout with a provider allocator or a
reachable leaf that requires host authority. This includes external and
indirect providers and ambient operations, even with an explicit module
grant. For a granted C provider, the [Rust value-root companion](#returning-a-c-struct)
exposes an unsafe call.
[Binding admission and results](../Vive/Core/Native/BorrowedABI.lean) · [Host authority](../Vive/Core/HostEntry.lean) · [Host example](examples/host.vive)

Host types are `word`, `bool`, `str`, a declared record name, `slice<Record>` or `slice<str>`. The latter renders a borrowed slice of Rust `String`; it is not an assumed layout-compatible slice of arbitrary foreign strings. Supported operations are `field dst src Record.member`, `len`, checked `get`, `str-eq`, `bool-eq`, `bool-xor`, `bool-word`, `bool-set`, admitted scalar operations and local control flow.

A reachable host record produces a `Host` trait with lifetime-bound accessors. A provider supplies the declared projections and Rust checks the borrow lifetimes. The independent scheduler theorem applies to its represented operations. Native layout, host accessors and native compilers have separate trust assumptions.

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

Use an ordinary Rust name or a raw identifier such as `r#type` for a keyword.
The identifiers `_`, `crate`, `self`, `Self`, `super`, names beginning
with `ViveEsc_` and names outside ASCII identifier syntax use `ViveEsc_`
followed by decimal character values separated by underscores.
In a `--members` mapping, spell each field or variant without `r#`.

Generated Rust bindings reserve the associated name `INLINE_TEXT`. A canonical host record with that name therefore uses `ViveEsc_73_78_76_73_78_69_95_84_69_88_84` as its associated type, including exports without string comparisons. Its Core name and ordinary lowercase field-accessor names remain unchanged. Regenerate and update a Rust host implementation that used the former associated-type spelling. [Independent policy and naming checks](../tests/integration/host_text/README.md) Both Rust text settings use the same native comparison, selected by the observed byte length.

#### Calling a C provider

Bind a physical frame with `extern c proc name = symbol in ... ok ... err ...`. Use `extern c fn name(inputs) -> result:word = symbol` for a logical signature. In the logical header, the final `=` binds the native symbol. Earlier `=` markers assign parameter defaults. A [logical binding with grouped inputs](examples/grouped-provider.vive) uses their qualified labels for the function address, end view, callback prefix and protocol operands. Both forms are private by default. Prefix either with `pub` to export the binding. Every provider must return without unwinding. The host must grant the module that declares each reachable provider. The ordinary leaf must be nongeneric, with no body, locals, labels, tabulation or byte-map declaration. Its formals may be words or whole owned `buffer<word>` values. The C function returns a `bool` selecting the declared exit and receives arguments in declaration order. A live word is passed by value. A vacant word uses a call-local `uint64_t *` output. The provider initializes every output made live on its selected exit and must not retain the address of a staged output. In pointer mode, the public C export continues to publish its own result pointers only on success.

For public word functions with multiple fresh results, `renderedExport` checks the complete C wrapper and all of its reached workers against the selected Core graph. It covers ordered stores to disjoint writable destinations, range checks before the call, and preservation of caller storage on refusal. The same proof reader accepts the struct-return form under `--value-root SYMBOL`. A paired multiplication implements the high and low words of a full product in one C block. With this mode a budget of *n* worker blocks agrees with between *n* and *2n* instructions of the typed worker. The optimizer link compares finite outcomes of that worker and the original graph. [Export reader](../Vive/Compiler/ValueABI/Rendered/Artifact.lean) · [Tuple report](../Vive/Compiler/Coverage/Tuple.lean) · [Worker and public stores](../../proofs/lean/ViveProofs/ABI/Tuple/Call.lean)

**Foreign inputs.** A granted C provider can receive fixed scalars, inline arrays and public C products by value. Fresh outputs use staging pointers. Each exit publishes only its declared live values. A `noescape` provider can borrow initialized `ref<T>` and `slice<T>` inputs with C object representations as a const pointer or pointer and element count. A shared `bytes[]` input lends a `const struct vv_bytes *` and a `size_t` row count. Each descriptor points to read-only bytes and gives their length. The provider must keep the table and every row within the call. An `edit rows:mutview<T>` input lends a writable element pointer and a `size_t` element count. An empty view passes a null pointer. Each scalar field of the C element type must admit every bit pattern. The provider may change only member bytes in the granted range, preserving padding and the descriptor on either exit. Byte descriptors retain their pointer and byte count. The provider must respect the layout, refinements, writable extent, lifetime and non-unwinding contract. Concurrent calls additionally require `threadsafe`. A borrowed input remains live on both exits. [Object providers](../tests/integration/object_providers/README.md)

The [rule for word literals and repeated scalars](#literal-and-repeated-scalar-arguments)
preserves formal order, argument representation, result publication and
physical alias rules. It does not authorize a foreign call or establish
provider purity. Host value profiles and descriptor transfers have
separate requirements.

Native emission requires a host grant for each reachable foreign leaf's own declaring module after specialization. `nativeC export FILE PROCEDURE C_SYMBOL --trust-foreign-module MODULE` accepts repeated module options and resolves their canonical paths; no modules are granted by default. Trust in an importing entry, intermediary module or C symbol does not authorize another declaring module. The pure emission API accepts host-authenticated origin identities and does not authenticate caller-supplied source-path strings. The host controls the selected files and their provenance. Shape-check acceptance alone grants no foreign execution authority.

For native C executables and exports, `--use-module FROM TO` selects the implementation of the entry file or any imported file with the canonical path FROM. The loader applies one substitution per resolved file reference. It resolves the selected file's imports relative to TO and attributes its declarations to their actual source files. The ordinary checker admits the resulting graph. Each `export-local --from` group supplies its own choices and foreign grants. A grant for FROM does not authorize a foreign leaf declared in TO or in its imports. Surface's existing portable Core interface uses the default source graph.

When emitting Core from Surface, the frontend resolves a relative provider
argument against the loading working directory before writing the import.
Core resolves that relative import from the emitted file. This preserves
the requested catalog identity and the provider's symlink spelling.

The signature and C identifier are checked; the provider's ABI, exit occupancy and absence of unwinding are trusted. A module can wrap raw handle words in an ordinary private resource representation, including an ordinary error outcome that either consumes or retains the resource, but the foreign declaration does not prove the provider obeys that policy. Reference execution and eager table evaluation reject reachable foreign leaves instead of executing them.

Foreign C symbols and granted host destructor symbols MUST be ASCII C identifiers and MUST NOT be C11 keywords. Native emission reserves the exact foreign provider names `vv_slots_find`, `vv_slots_mask`, `vv_byte_mismatch`, `vv_byte_word_mismatch`, `vv_fill_uniform` and `vv_fill_ends` for searches, masks and fills. It rejects a collision before emitting C. Other `vv_` names remain subject to the normal declaration, module grant and ABI checks.

`checkForeignOrigins_iff` characterizes the actual grant selector over a checked program. `emitExport_foreign_origin` connects that selector to native export: given the successful `lowerKeys` result and successful export, every foreign leaf in that specialization has its declared origin in the supplied host list. This theorem neither authenticates those origin labels nor proves the generated C or provider behavior.

##### Native return conventions

A direct C leaf may append `abi SCHEMA` after its effect clause and before
`in`. `ABI-SCHEMA` is a result name with an optional angle-bracketed list of
argument hints. For example, `abi nonnull<cptr<char>>` passes a borrowed byte
view as a const character pointer and length. Inputs stay in order. Each
hint except `outptr<T>` and `outmember<T,field>` consumes one live input.
`arg` and omitted trailing hints preserve the usual C argument types. `fnptr<T>` casts a word through
`uintptr_t` to the function pointer typedef `T` supplied by the header.

With `noescape`, the combination `= callback via PROC abi void<ptr<T>>`
defines a stateless callback getter. The getter has one fresh word result.
`PROC` is concrete, receives one retained word and has no outputs or
protocol grants. The native worker returns the address of a private
`void (T *)` entry. When invoked, that entry calls `PROC` with the pointer
as a word and discards the status. The declaring host supplies the `T`
definition, keeps the code loaded and meets the worker’s requirements
each time C calls the returned pointer. [Example](../design/packages.md#give-c-a-stateless-callback)

Live inputs are scalars, public C products, call-scoped byte views or object loans. `ptr<T>` and
`cptr<T>` cast a word through `uintptr_t` to a mutable or const pointer.
`T` is one identifier or a single C base type. For byte views the cast
changes only the data pointer, `T` must be `char`, `uint8_t` or `void`, and `bytes`
requires `cptr`. Under `noescape`, a shared reference or an edited
C object passes its original address. A cast of a shared reference
requires `cptr`. Callbacks, descriptor transfers and vtable calls use
their own ABI.

With `abi thread_local` or `abi global`, the declared C name identifies
a generated word initialized to zero. The cell belongs to the linked image,
declaring module, storage mode and name. It is shared among the module’s
workers, including workers in separate translation units. With no inputs
the provider reads the cell. With one word by value it exchanges that word for the
current value. Both forms take no hints and publish a fresh word on success.
A thread-local cell belongs to the calling thread. A global read has acquire
ordering and a global exchange has acquire-release ordering. These providers
require the ordinary grant for their declaring module.

A [header read](../design/packages.md#read-a-member-or-constant-from-a-c-header)
joins an operation prefix and a single C identifier in one physical target.
`= .member` requires `noescape`, one retained word input and a single
`ptr<T>` or `cptr<T>` hint naming the C record type. A null receiver
refuses. The host must supply a valid object at every other address.
`= const:NAME` reads the named value. Both forms use `value` for a scalar
or `nullable` or `nonnull` for a pointer. `= address:NAME` takes the address
and requires a pointer result. `= defined:NAME` tests macro presence.
`= sizeof:Type` and `= alignof:Type` obtain the size and alignment in bytes.
All three use `value` with a word, or a boolean for macro presence. Only the member form takes an input.
These operations require the same declaring-module grant as a call and
publish one fresh result on success. The native compiler resolves the name
in the included header. The prefixed target is never a linker symbol.

For either byte view, `lenptr<T>` passes a pointer to a separate
native count initialized to the view's length. The C compiler checks
that `T` has the unsigned range of `size_t`. The provider can report a larger required
capacity without changing the descriptor or its access bounds.

`outptr<T>` passes the address of a fresh local and consumes no
frame input. `inoutptr<T>` takes a scalar input by value and copies
it into the local first. In either case `T` can name a scalar,
`ptr<Base>` or `cptr<Base>`. The scalar crosses as in `value`
mode. A pointer crosses as a word, with zero for null.
A `lenptr<T>` output is also a word.

`outmember<T,field>` passes the address of a fresh local of the complete
header-defined type `T`. On success, it publishes the pointer in `field`
as a word, including zero for null.

List these fresh results after any direct result, in hint order.
The provider must initialize each fresh local on success and may
not retain its address. Refusal publishes none of the results,
even if the provider wrote through the pointers.

The [return convention](../design/packages.md#call-a-function-or-macro-from-an-existing-c-header)
selects the exit and up to one fresh result from the C return. `value` publishes
a boolean, an unrestricted integer, a floating-point scalar or a public C
product. A product uses its declared C type for both inputs and results. A native
`float` or `double` crosses as the bits of `f32` or `f64` in either direction.
The remaining modes use words for results. `nonnull` refuses on a null
pointer, while `nullable` publishes it as zero. `zero` succeeds on integer zero
and `nonzero` on any other integer. Neither returns a value. `nonnegative`
refuses on a negative signed integer and optionally publishes the other
values. `void` succeeds without a return value. The compiler emits a single
invocation using the host's declaration or macro. The grant covers the C
types, conversions and any lifetime represented by a raw address. Reference
provider contracts describe the resulting logical exit and payload.

An initial `fn` hint in `abi SCHEMA` binds a runtime C function. The
name after `c` MUST name the first argument, a live word. This word is
the call target, and the remaining hints start with the next live input.
Zero refuses before invocation or output publication. Otherwise the
worker casts the address through `uintptr_t` and calls it once. There
is no linker symbol for that name. The declaring origin still requires
host trust.

With `value<fn>`, the native result type comes from the scalar or product output.
Use `value<fn<size_t>>` to specify a C scalar type. For `nonnull` or
`nullable`, specify the pointer type inside `fn`, as in
`nonnull<fn<cptr<Key>>,cptr<char>>`. The `zero`, `nonzero` and `nonnegative`
modes use C `int`. The `void` mode uses C `void`. The host must keep
the function and any referents live and supply the exact native
signature. [Example](../design/packages.md#call-a-c-function-supplied-at-runtime)

`data<ptr<T>>` and `data<cptr<T>>` pass the pointer of a byte view
without its count. The same constness and type rules apply as for the
counted view. In `end<view,hints…>`, the first name designates a
live byte view. An addressed function returns the same pointer type
as this argument. Success requires a pointer to the end of that
view, or to its start when empty. No pointer is published. Both
forms also work with named providers. The host must respect the
original bounds even on refusal. [Example](../design/packages.md#pass-a-byte-address-without-its-count)

##### Publishing provider outputs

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

The checker and native wrapper share the declared-exit occupancy predicate. `Foreign.mem_exitWrites` proves that each selected write names an originally vacant formal made live on that exit; `writeIndices_sublist` and `writeIndices_nodup` establish declaration order and at most one occurrence per formal index. The emitter uses that selected list. These facts do not prove provider initialization, foreign behavior or the absence of physical pointer aliasing. The [mixed-output fixture](../bench/foreign/writebacks.vive) exercises both provider outcomes while retaining their different outputs.

##### Borrowing a native allocation

The target `extern region proc layout_of = layout -` retains a `ref<buffer<E>>` on both
exits and publishes the size and alignment of the emitted native
element type as two fresh words on success.

An `extern region proc borrow = ADDRESS 1` target lends a single initialized object as
`ref<E>` from a retained shared owner. `ADDRESS` names a word field
under the same ownership rules as a range. `extern region proc locate = location -`
either returns the object address of a shared reference or the data
pointer of a shared byte view, or accepts a retained shared anchor
and an address word to lend a fresh reference rooted at the anchor.

`extern region proc init = initialize -` takes an address word and a mobile value with
an implicit disposer. Success moves the value into vacant native
storage and returns a `void (*)(void *)` disposer address. Refusal
preserves the value. An object read or initialization refuses a null,
misaligned or wrapping address. The [region grant](../design/packages.md#keep-one-value-at-a-stable-address)
covers the allocation, type, access and lifetime. The provider must
call the disposer once before releasing the storage. Raw addresses
have no lifetime tracking.

`extern region proc make = construct - via WORKER` initializes vacant storage from a
shared seed. The worker borrows that seed on both exits and has one
fresh success result. The result must be mobile and have an implicit
disposer. The adapter validates the address before calling the worker
and uses it as the result slot, including when the worker opens individual
fields. Only success creates a resident and
returns its disposer. The grant must keep the location exclusively
available and disjoint from the seed for the entire call.

`extern region proc update = edit - via WORKER` edits initialized storage. Both worker forms
run synchronously and cannot bind a capture prefix.
One or more live address words supply mobile, nonscalar edits at the same
positions. Those edits remain live on both ordinary exits. All other
positions retain their types, permissions, loan origins and exit masks.
The [grant](../design/packages.md#edit-a-live-resident) supplies aligned,
initialized and mutually exclusive addresses. A negative worker reply
means the worker has unwound. Before propagating it, the adapter restores
a structural empty value at each addressed position.

An `extern region proc borrow = ADDRESS EXTENT` target names two distinct `word` fields of
a private noncopyable record defined in the same module. It cannot
use a variant, anchored or paired record. The frame retains the
owner on both exits and lends a fresh range on success only.

| Owner | Result | Extent |
| --- | --- | --- |
| Edited record | `mutbytes` | Bytes |
| Edited record | `mutview<E>` | Elements |
| Shared `ref<T>` | `slice<E>` | Elements |

Each result has the owner as its exact root. A physical signature
infers the access mode from the resolved owner type. A logical
signature must specify the edit for a writable loan. Editable rows
require a plain C object accepting all bit patterns. A shared slice
can also hold `vv_bytes` descriptors exposed as `bytes`.

No host call or allocation occurs. Empty ranges are valid. A nonempty
range refuses if its address is null or the last byte would wrap.
The host grants the declaring module with `--trust-region-module FILE`
or a package `region:` grant. A typed range refuses a count that overflows
its byte extent or a nonempty misaligned range. The host guarantees
live initialized storage throughout the loan. It must grant exclusive
write access for `mutbytes` and `mutview<E>` or keep storage immutable for
`slice<E>`. A descriptor table also requires valid immutable backing
for each row. Opening the table checks only the outer range. The
[checked declaration and grant](../../proofs/lean/ViveProofs/Packages/Grants/Region.lean)
do not establish pointer validity. Allocators and disposers retain
their own grants.

An exclusive window excludes access to the owner, including through
overlapping fields exposed by an in-place partition. Disjoint fields
remain accessible. See the [package example](../design/packages.md#borrow-a-native-allocation).

A worker can [return views through an edited owner](../design/packages.md#return-views-of-an-owned-region)
without another native grant. The caller retains the named owner
until the last derived window expires. A status export can return
windows of retained input views or mobile owners. Its C descriptors
count bytes for byte windows and elements for typed windows. A returned
typed window needs a plain C element that accepts every bit pattern. The
C or C++ caller must uphold the same lifetime and access rules.

##### Lending bytes to a provider

<a id="foreign-byte-inputs"></a>
A nongeneric declaration can borrow bytes for one synchronous provider call.

```text
extern c noescape proc read = foreign_read in data:bytes mode:word out?:word ok = out err =
extern c noescape proc fill = foreign_fill in dst:mutbytes mode:word count?:word ok = count err =
```

The declaration has no body. Each `bytes` or `mutbytes` formal must be live on entry, success and refusal. Other formals obey the C object and loan rules in VC-013. Native C passes the selected address in the original storage and its byte length, in declaration order. A reader receives `const uint8_t *`. A writer receives `uint8_t *`. Read-only ranges may overlap. A writable range must be disjoint from every other active range. An empty range may have a null data pointer. Word outputs use the existing exit-specific staging rules. Native emission requires the host's grant for the declaring module.

An explicitly edited live C object or scalar passed to a direct provider requires `noescape` and a writable pointer in the C signature. Both ordinary exits retain the input and its edits. The provider must return valid values and release its references by the end of the call. `mutbytes` uses the pointer and byte count. [Provider ABI](../tests/integration/object_providers/README.md)

The trusted provider must stay within each extent, preserve read-only bytes, return without unwinding and release its access without retaining or publishing a pointer. A provider that needs a terminating byte must receive a range containing that byte. Writes through a mutable view remain visible on either return. For example, a provider may fill a prefix before refusing. A count declared only on success will still be unpublished on that exit. The Reference evaluator requires a model to execute foreign code. The [reader fixture](../bench/foreign/readonly-view/README.md) observes an address retained by a nonconforming C provider. The [writer fixture](../bench/foreign/writable-view/README.md) observes partial writes, scalar publication and disjoint subranges.

##### Transferring buffers to a provider

A live word-buffer input must be absent on success and live on refusal. Native C passes its `vv_buffer` descriptor by value. Its initialized words occupy `[0, len)`. Reserved capacity beyond `len` is uninitialized. On success the provider owns the allocation and the source loses access. On refusal the original descriptor remains with the caller. A vacant buffer must be live only on success. Native C passes `vv_buffer *` to a call-local output and publishes the descriptor only on that exit. A returned buffer must be a valid unique owner compatible with the caller's allocator. Borrowed views, buffers of other element types and arbitrary resources are outside this foreign profile. The provider must preserve a valid extent, initialize every word it includes in the returned length, respect the operation’s identity and end conflicting access before returning ownership. Content changes on a retained input follow the operation's agreement with the provider. [Checked read](../bench/foreign/owned-buffer/read.vive) · [Rejected retained buffer](examples/foreign-buffer-retained.vive)

`Foreign.word_buffer_exits` connects admission to the two exit occupancies. `Foreign.buffer_output_publication` establishes that the wrapper's staging selector includes an initially vacant word buffer exactly on success. These results constrain the checked call. The real pipe fixture separately observes the worker's read address, successful join and returned backing. [Provider and physical controls](../bench/foreign/owned-buffer/README.md)

An `extern c threadsafe` declaration promises that concurrent calls are valid and preserve the calling worker’s cancellation state. An `extern c transfer` declaration makes the same promises and can transport arbitrary mobile elements as whole buffer descriptors. It may declare one element parameter or use a concrete common element type. At least one parameter must be a buffer. All buffer slots must have the same element type, and all remaining slots must be words. Each buffer changes occupancy on success and retains its incoming occupancy on refusal. The provider must move the descriptor as declared without inspecting, mutating or destroying its elements. Live descriptors pass by value. Vacant output descriptors are staged and published only on success. Two specializations can share one C symbol when their ordered ABI shapes agree. [Buffer transfer rules](../Vive/Core/Foreign/Profile.lean) · [Output publication proof](../Vive/Core/Foreign/Publication.lean) · [Two specializations in one export](../bench/concurrency/mobile-buffer/mixed.vive)

A reachable joined procedure currently requires the scalar or borrowed native entry with its protected join. An owning-host export that reaches a join is refused pending an owning-host cancellation-custody contract. Lowering an immutable word to a private by-value parameter does not change either source exit. [Native boundary checks](../bench/concurrency/owned-channel/boundaries.py)

#### Synchronous callbacks

A `via` clause on a scoped foreign declaration binds a checked target. Its first argument is the receiver, a nominal value or shared reference retained on both ordinary exits. The driver must grant any editing authority the callback needs. The C ABI substitutes a typed boolean callback pointer and opaque context pointer for that first argument. The callback receives the same context first. Other arguments obey the scoped C ABI. Returning borrowed slots or transferring owned buffers through the callback is refused.

A driver can bind the leading inputs to the opaque context with `via TARGET bind a,b`.
The names must form a nonempty prefix of the driver’s parameters in declaration order.
The first input may also be a borrowed byte view or typed slice. Each additional input
must be a byte view or typed slice of the corresponding callback parameter type.
The callback retains their descriptors on both ordinary exits. An edit requires the
driver’s permission. C supplies the callback parameters that follow the prefix.

The provider can invoke a callback zero or more times synchronously on the calling thread. It must respect exclusive access and borrowed lifetimes and release the callback and context before returning. A fault prevents further calls on that context and propagates through the driver. The callback edge contributes method selections, provider grants and worker effects. There is no asynchronous lifetime or Reference model of the C provider. [Callback clients](../tests/integration/foreign_callback/README.md)

Write `= SYMBOL via TARGET` before the physical frame. `threadsafe noescape` combines concurrent use with call-scoped borrows. These promises do not extend assembly or host authority.

A driver marked `noescape default_fp` must bind a scoped
callback. The trusted driver must install default floating-point controls
before each invocation and restore the caller’s environment on return.
A requirement for default controls propagates along paths that do not
cross such a callback. All other requirements still cross it. The
callback starts with the driver’s controls. If it requires deterministic
arithmetic, each synchronous provider call restores its controls. Otherwise
successive provider calls may observe each other’s changes. Apply this rule
independently at each nested driver.

A driver marked `noescape saved_fp` starts each callback with
the caller's controls and restores those controls on return, retaining
accrued exception flags. The callback determines protection inside
its scope as for `default_fp`. Its deterministic arithmetic requirement
still propagates to the caller.

A driver marked `noescape ambient` must bind a callback. Each
invocation of that callback uses the provider’s current floating-point
controls. A `threadsafe` driver can also lend those controls. The selected
callback graph can read and write its views and perform ambient arithmetic.
A reachable operation requiring deterministic controls, a provider that
can change the controls, or parallel work prevents lending. Declaration
checking uses the same requirements for source and archived callees and
checks the selected bodies before optimization. The surrounding strict
invocation recovers its controls on success, refusal and fault, retaining
accrued flags. [Example with upward rounding](../tests/integration/foreign_callback/rounding.vive)

After the callback context, `edit x:T` receives a writable pointer to a
live scalar, fixed array or ordinary `repr C` product. `edit xs:mutview<T>`
receives a writable pointer to the first element and a `size_t` element
count. The caller must lend initialized, aligned storage exclusively for
each invocation. Both ordinary exits retain the inputs and their edits.
Fresh outputs are published only on their declared exits.
[Mutable callback example](../tests/integration/foreign_callback/edits.c)

A synchronous callback can borrow an open interface as `ref<I>`. Its
methods can lend views tied to that receiver for the duration of the
callback. The host can keep an address-sensitive native object in place
while Vive operates on its views. The callback cannot return a view to
the provider. [Stack-local example](../tests/integration/foreign_callback/README.md#lend-a-native-object-without-moving-it)

#### Native floating-point environment

An export whose reachable graph performs ordinary Core floating arithmetic or numeric conversion checks the thread's floating controls before any body effect. On supported x86-64/AArch64 targets it requires nearest-even rounding, gradual subnormals and masked exceptions. An unsupported target or incompatible controls cause refusal before writes. The generated code rejects fast-math compilation and disables implicit contraction. `fp.fma` remains explicitly fused. The admitted synchronous call owns those controls. Around a trusted foreign callback it saves and restores controls on both normal returns before continuing. On x86-64, admission must refuse incompatible controls even with a pending unmasked exception, without executing a waiting instruction first. On return from a foreign call, the worker masks a pending x87 exception before restoring the saved control word. The sticky exception flag stays set. Bit-only graphs need no floating-environment admission. Floating status flags and exact arithmetic NaN payloads have no cross-backend equality guarantee. C rendering, compiler flags, platform control access and the foreign provider remain trusted boundaries. See the [ordinary numeric boundary fixture](../bench/ieee/boundary.vive).

The control policy follows an invocation through separately compiled
workers, including imported native objects. Two callbacks within one
helper each return to the controls of the strict invocation. A shared
helper reached from an integer-only entry can still observe changes to
the ambient controls. The [package guide](../design/packages.md#use-the-callers-floating-point-rounding-mode)
explains how compiled calls select this policy.

On x86-64, callback reentry can find an unmasked exception pending in the x87 register. Switching to the saved export controls and restoring the caller’s controls preserves the pending exception and sticky flags. When the controls match, the runtime keeps them in place. [Control sequence](../runtime/ieee_control.h) · [Regression](../bench/ieee/pending-x87.c)

On RISC-V builds with `__riscv_flen >= 64`, the runtime reads the rounding
mode with `frrm` and admits mode zero. It restores the mode with `fsrm` and
uses `frflags` and `fsflags` for accrued flags. The RV64D fixture exercised
all eight mode encodings, both foreign returns and accrued flags under
QEMU 8.2.2 with GCC 13 and Clang 18.
[Environment fixture](../bench/ieee/environment.c)

The floating runtime reserves its math symbols, including precision-suffixed
names such as `hypotf`. A collision with a foreign C provider rejects native
export. Use a separate C symbol and grant the provider's declaring module.

Reachable `fp.sqrt` uses this floating-control admission. On Clang
targets with the strict elementwise square-root builtin, native C can
use it when the checked plan excludes an ordered negative operand
or math `errno` is disabled. When math `errno` is enabled and a
domain error remains possible, the renderer keeps `sqrtf` for binary32
or `sqrt` for binary64. Targets without the builtin also use those
library calls. The selection preserves the required floating behavior;
it does not change the admitted inputs. The renderer reserves both
library names against trusted foreign providers when a standalone or
grouped translation unit includes the floating runtime. The owning
Rust-host profile refuses reachable square-root arithmetic. The borrowed
Rust-values profile does not expose floating formals, but a word-facing
entry can use internal floating arithmetic. Its native entry checks the
environment before executing the body; the Rust binding asserts that
admission succeeded. [Borrowed root32](../bench/ieee/sqrt.vive);
[Owning export control](examples/sqrt-owning.vive)

##### Declaring ambient operations

A private ambient instruction observes the native calling thread’s floating-point environment. Declare it with `ambient fn NAME = OP`, using an `f32.` or `f64.` prefix for the precision. The operations `add`, `sub`, `mul`, `div`, `sqrt` and `rint` produce results in the active rounding mode. `fma` rounds the exact product and sum once. The comparisons `eq`, `ne`, `lt`, `le`, `gt` and `ge` apply the corresponding native comparison and return a word, zero or one. Successful arithmetic may set sticky flags. Enabled native exceptions may trap.

A logical `with ambient` block selects a private leaf for each concrete floating binary arithmetic operator and comparison. The containing file supplies the ambient grant. Nested control flow uses the selected mode, and a callee uses its own declaration’s mode. [Surface operator scope](../../surface/spec/SPEC.md#select-word-arithmetic-and-floating-precision)

A packed ambient loop converts unsigned words to binary64 under the active rounding mode. Zero stays positive and integers through 2⁵³ are exact. When truncating back to an unsigned word, a nonnegative value below 2⁶³ can use a signed cast if its origin rules out subnormal inputs. Otherwise the grouped conversion keeps the unsigned destination to preserve the scalar operation’s floating-point flags. If a lane needs the full unsigned range or could refuse, the group restores floating status and resumes the original loop before publishing writes. Only iterations through the first refusal contribute observable writes and flags. [Conversion ranges](../Vive/Core/Optimize/Loops/Lanes/Proof.lean) · [Host cases](../tests/integration/ambient_f32/wide.c)

Signed and unsigned 32-bit conversions are available for both floating precisions. A masked lane that skips an operation uses neutral inputs before arithmetic, such as `0 / 1` for division and zero for a conversion, so the skipped input contributes no floating exception. Enabled lanes use their original operands. A signed 32-bit truncation includes −2³¹ in its fast range. A value outside the fast range resumes scalar evaluation with the original floating status. [Truncation bounds](../Vive/IEEE/TruncationBounds.lean) · [Loop contract](../design/ieee/README.md)

Core raw declarations and logical-frame headers share the checked
`Vive.Source.Ambient` operation parser and typed signature. After
`ambient fn add = f64.add`, a logical frame may write `x = add(x,y)`
to assign the result on success. The call preserves input occupancy,
module-origin grants and existing floating-policy limits. It grants no new
Surface scalar-0 floating family or resource authority.

For a direct native export, pass `--trust-foreign-module FILE` for each
module that declares a reachable ambient operation. A package grants each
origin in the final host manifest. For example, the rounding package
selects `ambient_f32` from `std` and sets `trust = ["std@1/ambient_f32.vive"]`
under `[native]`. [Package manifest](../tests/integration/packages/ambient/vive.toml)

The reference executor and borrowed native binding reject reachable
ambient instructions. [Binary32 library](../std/ambient_f32.vive) ·
[Binary64 library](../std/ambient_f64.vive) · [Native environment tests](../tests/integration/ambient_f32/check.py)

The package compiler tracks module grants and floating-point control
requirements separately through calls and compiled dependencies. In
the rounding package, `vive_sum` calls `ambient_f32_add` with the
caller’s controls. Under `FE_TOWARDZERO` it rounds `1 + 3 × 2⁻²⁵` to
`1` and sets `FE_INEXACT`, preserving the rounding mode. On x86-64 it
also honors flush-to-zero. The `vive_double_sum` entry
calls the same helper and then doubles its result with `fp.add`, which
requires [deterministic controls](#native-floating-point-environment).
With either incompatible setting, the wrapper refuses before executing
the helper and leaves the destination and the caller’s controls intact.
[Package procedures](../tests/integration/packages/ambient/client.vive) ·
[C caller](../tests/integration/packages/ambient/client.c)

##### Converting and rounding values

The ambient operations `f32.from_f16_bits` and `f32.to_f16_bits` convert between a word holding an IEEE binary16 encoding and a binary32 value. Widening accepts encodings from 0 through 65535. The strict forms follow the calling thread’s floating environment. `f32.native_from_f16_bits` and `f32.native_to_f16_bits` let the C compiler inline the cast under its ordinary floating policy. If the driver lacks binary16 support, the call fails and preserves the output slot. A caller can handle either refusal and continue. The [half-cast example](../tests/integration/ambient_f32/half.vive) inserts a word on refusal and observes the updated length after the helper returns.

`from_u32`, `from_i32`, `from_u64` and `from_i64` convert words. A signed input uses its sign-extended representation. A 32-bit conversion refuses an input outside its integer domain. `f32.from_f64` and `f64.from_f32` cast between floating precisions. `trunc_i32`, `trunc_i64`, `trunc_u32` and `trunc_u64` round toward zero and return a word. Signed results use sign extension. Each unsigned operation accepts every finite operand strictly between −1 and 2^32 or 2^64 for its selected width, including a negative fraction that truncates to zero. A nonfinite operand or an integer part outside the selected range refuses before native conversion, preserving the vacant result and floating exception flags. On success the target native cast determines any accrued flags. [Conversion differential](../tests/integration/ambient_f32/wide.c)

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

##### Writing floating-point expressions

`ambient fn mix = f64.expr x0*x1 + x2*x3` declares a private operation with four binary64 inputs and a fresh binary64 result. The operands `x0`, `x1`, … form a consecutive sequence and may repeat. Expressions support parentheses, unary minus and the four arithmetic operators with ordinary precedence and left associativity. `bits(N)` embeds the exact binary32/64 representation, with `0 <= N < 2^32` or `2^64` respectively; arithmetic retains the existing NaN-payload limitations. `select(left CMP right, yes, no)` accepts the six floating comparisons and evaluates only the selected result arm after the comparison. Positional inputs across the complete expression remain consecutive. The native compiler emits one expression and uses the target compiler’s contraction setting for that expression. `mul_add` names the expression `x0*x1+x2`. Separate arithmetic instructions round separately.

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

A `native_expr` may group several typed results. For example,
`ambient fn phase = f32.native_expr [cos(x0), sin(x0)]` accepts one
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

##### Evaluating native arithmetic in checked loops

<a id="native-loop-arithmetic"></a>

`f32.region_expr` and `f64.region_expr` permit the target C compiler to
optimize a floating expression in the surrounding loop, including contraction
under the selected compiler settings. The formula may combine inputs of
different types through explicit conversions. In
`ambient fn scale = f32.region_expr x0 * from_i32(x1)`, the first input
is binary32 and the second is a Core word carrying a sign-extended 32-bit
integer. The conversion uses the formula's precision. The other conversions
are `from_u32`, `from_i64`, `from_u64`, `from_f32` and `from_f64`.
[Mixed inputs and checked widths](../tests/integration/ambient_region/integers.vive)

`ambient fn energy = f64.region_expr ordered x0 + x1*x1` requests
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
scaling, narrow inputs and progress of each loop. For `samples.u32le[i]`,
it checks that the cell index fits when scaled by four. A failed
multiplication takes the original refusal path before that access.
This pass uses only
geometry and leaves stores and floating evaluation to the subsequent pass.
If preflight declines, the ordinary checked worker runs from entry, so a
later refusal still exposes the writes that precede it. On success the data
pass evaluates the region and publishes the scalar outputs. The caller grants
the declaring module authority to use native arithmetic. The native compiler,
floating environment and library determine the target behavior.
[Region planner](../Vive/Core/Optimize/ArithmeticRegion/Plan.lean)

A single comparison can produce a word during the data pass. For example,
`ambient fn below = f32.region_expr x0 < x1` produces 1 when the first
sample is less than the second and 0 otherwise. Both precisions support
`==`, `!=`, `<`, `<=`, `>` and `>=` at the root of the expression.
Operands can combine inputs, bit constants and explicit input conversions
using unary minus and `+`, `-`, `*` or `/`. The planner treats the result
as one bit of sample data. The loop can store it or use it as an input to
another admitted expression. If a branch, index or loop bound in preflight
depends on the result, the planner selects the ordinary checked worker.
Comparisons with `ordered` or a scalar calling policy and formulas with
short-circuit logic also use the ordinary worker.
[Comparison row](../tests/integration/ambient_region/integers.vive) · [Eligible expressions](../Vive/Core/Optimize/ArithmeticRegion/Leaves.lean)

Floating-point exception flags follow the generated target loop. With
Clang 18 at `-O3` on x86-64, a vectorized less-than on a quiet NaN can
set `FE_INVALID`. A scalar iteration of the same loop can leave the flag
clear. Both produce the word 0. The [row check](../tests/integration/ambient_region/integers.c)
compares result words and flags with a [C loop](../tests/integration/ambient_region/oracle.c)
compiled with the same options. The short-input case checks that the
ordinary worker writes the completed prefix and refuses before reading a
later signaling NaN. To preserve the caller's flags when comparing
binary32 or binary64 encodings or selecting extrema, including with
signaling NaNs, use the [word operations in `ieee_order`](../std/primitives.md#compare-floating-point-encodings).

The [region fixture](../tests/integration/ambient_region/check.py) exercises
nested energy loops, rounding modes, flags, partial writes and overlap
refusal. The historical region run used GCC at `-O3` with default
contraction and with `-ffp-contract=off`. The
[ambient integration supplement](../../docs/research/results/native-expression-integration-linux-20261117.json)
records GCC and Clang checks for separate ambient fixtures. Its
policy-specific cases use binary64 and cover selected exception flags.

#### Native assembly

A private assembly procedure with no parameters or results can serve as a capability probe. Give it target alternatives containing only architecture and feature requirements. Every alternative omits instructions and clobbers. A granted probe succeeds when an alternative qualifies on the caller’s target. Reference execution and a caller defining `VIVE_DISABLE_ASM` take the refusal edge. [Probe example](../tests/integration/native_assembly/lanes.vive)

In the storage grammar, `ASM-NAME` starts with an ASCII letter or underscore and continues with ASCII letters, digits or underscores. A `TARGET-MACRO` is an `ASM-NAME` beginning with `__`. An `X86-FEATURE` is a feature macro, a CPUID test or a compiler CPU query, as defined below. An `ARM-FEATURE` is an `ASM-NAME` or three dot-separated names `MACRO.FLAG.EXTENSION`. `FLAG` starts with `HWCAP_` or `HWCAP2_` followed by a nonempty suffix. Each `ASM-TEXT` token holds the verbatim remainder of a physical instruction row after its `|` marker and leading whitespace. The following LF or CRLF line ending is outside the token.

A Core source module may declare a private instruction leaf with `asm proc`, the ordinary `in ... ok ... err ...` frame, and an `end`. The frame accepts live integers, call-scoped `bytes`, `mutbytes` and read-only slices, and fresh integer results. Each integer operand uses its declared signed or unsigned C representation, which must admit every bit pattern. Both exits retain the loans. Success publishes each fresh result. Refusal preserves every input and publishes nothing. A caller can supply a fitted window and route refusal to its checked implementation.

A typed header derives these exits from the named inputs and fresh results.
For example, `asm fn load src:bytes -> value:word` retains `src`
on both exits and publishes `value` on success. Write `edit dst:mutbytes`
for a writable view. Input groups, `places`, and a named `signature`
follow ordinary `fn` syntax. Parenthesized inputs and fragment arguments
can span lines at any indentation. Template parameters retain their
bindings on each line. The declaration ends with `end` after its target
blocks. Use `asm proc` for an explicit frame.

An `instructions` block spells one or more `|` members. Each
line is indented past the header. Blank lines and whole-line `#` comments
can separate instructions. The block ends at the first content line
whose indentation is at or before the header. Write literal assembly
registers such as `%rax` and masks such as `{%k1}`. The reader quotes
literal percent signs for the GNU template. The most recent `target`
sets the brace convention. On `aarch64` or `__aarch64__`, register lists
such as `{v0.2d}` use literal braces. Other targets use `%{` and `%}`
in the generated template. The reader preserves named operands (`%[name]`), single-letter modifiers (`%k[name]`),
the unique label suffix `%=`, and literal vertical bars. An embedded
`#`, `//` or `/* ... */` belongs to the instruction. The header
starts at the column of `instructions`, even after a block comment.
A source comment at or to the left of the header keeps the block open. A marked `|` or `|>`
line retains its own quoting and interpolation.
In an assembly declaration or an `asm fragment`, a block can use
[static selectors](../tools/native.md#native-instructions-and-module-selection)
to choose or repeat rows before Core reads the selected members. At the
indentation of `target`, the same selectors can choose whole clauses.
Parenthesized conditions, range bounds and constant initializers may span
lines. A continuation line does not close the enclosing block.
The selected clauses must still form complete target sections in order.
An assembly fragment takes an indented block exactly when its selected
rows contain `..body`. It can also supply rows inside an instruction block.
In both cases an embedded `#` leaves subsequent `{name}`
interpolations active. [Segmented input example](../tests/integration/native_assembly/segments.vive)

An instruction header may name a fixed register for the duration of its block.
In `instructions sum:%xmm0 next:%xmm7`, the row `vaddps @next, @sum, @sum`
emits `vaddps %xmm7, %xmm0, %xmm0`. A half-open range binds one name
per register in order, as in `instructions low high:%zmm[2..4]`. The
literal register spelling may start with `%` or `$` and may include a dotted suffix
such as `v0.4s`. Role names are distinct within the block.

Prefix a register spelling with `!` to declare its clobber in the current
target at that header. For example, `instructions low high:!%zmm[2..4]`
also declares `clobber zmm[2..4]`. A single `value:!v1.4s` declares
`v1`. The reader drops an initial `%` and any dotted operand suffix
from the clobber spelling. It includes all marked groups in header order,
even if some roles are unused. An unmarked role only names an operand.
Use a name the host compiler accepts as a clobber. The author accounts
for other spellings of the same hardware register and all implicit writes.

After any labels and the mnemonic, the reader splits operands at commas
outside parentheses, brackets, braces and quoted text. It replaces a whole
`@role` token with its physical spelling, carrying along any attached brace
suffixes and the original whitespace. For example, `@sum{%k1}{z}` gives
`%xmm0{%k1}{z}` when `sum:%xmm0`. In an address or brace suffix, a marked name can occupy a
complete component delimited by parentheses, brackets, braces or commas.
With `index:%rsi mask:%k1`, `(%rax,@index,4)` gives `(%rax,%rsi,4)` and
`@sum{@mask}` gives `%xmm0{%k1}`. This spelling works in both kinds of
header and preserves surrounding whitespace. A physical register, a named
parameter like `%[sum]` and directive arguments keep their literal spellings.
An `instructions .. low high:%zmm[2..4]` header opens its roles. The
whole operands `low` and `@low` both denote `%zmm2`, and `low{%k1}`
denotes `%zmm2{%k1}`. Prefix a row with `|` to use a symbolic operand
whose spelling matches an open role.
Marked rows (`|` and `|>`) retain their own interpretation. A subsequent
`instructions` block declares its own names. [Register role example](../tests/integration/native_assembly/lanes.vive)

An `ASM-CLOBBER` is an `ASM-NAME` with an optional leading `$` and an
optional half-open range of decimal suffixes. The `$` is part of the
register name and remains in the emitted clobber. The lower bound
must be smaller than the upper bound.
For example, `k[1..3]` expands to `k1 k2` in the same position. The
native emitter lists each register once in first-use order. The host
compiler checks register names on the selected target.
[Register family example](../tests/integration/native_assembly/lanes.vive)

For `rows:slice<T>`, `%[rows]` is the base address and `%[rows_len]` counts elements. Each element must be an immutable byte descriptor or a plain C object. Assembly must honor the element layout, extent and read-only loan. A word field interpreted as an address gives no guarantee about the referenced storage. [Typed and segmented inputs](../tests/integration/native_assembly/segments.vive)

```text
asm proc swap_word in x:word y?:word ok = y err =
  target x86_64
  | movq %[x], %[y]
  | bswapq %[y]
  target aarch64
  | rev %[y], %[x]
end
```

Each `target ARCH FEATURE...` starts an alternative. `ARCH` can be `x86_64`,
`aarch64` or a toolchain-defined architecture macro beginning with `__`.
The first alternative in source order whose architecture and **all** feature
requirements match executes. Each alternative uses the leaf's declared
frame. A Rust binding follows its native worker's selection.

| Feature spelling | When the requirement holds |
| --- | --- |
| `MACRO` | The C compiler defines the macro. |
| `MACRO.LEAF.REGISTER.BIT` (x86-64) | If all such macros on the alternative are defined, they satisfy these requirements at compile time. Otherwise the worker checks all listed CPUID bits at subleaf 0 and caches the result. The leaf and bit are decimal. |
| `MACRO.FLAG.EXTENSION` (AArch64) | The compiler defines `MACRO`, or Linux reports `FLAG` in the corresponding ELF hardware capability word. The private instruction worker enables the extension with the native compiler's feature spelling when a runtime test is needed. |
| `cpu.NAME` (x86-64) | The C compiler's `__builtin_cpu_supports("NAME")` reports support at runtime. The test also applies in a target clone. |

For [IEEE CRC-32](../std/native/crc32.vive), `__ARM_FEATURE_CRC32.HWCAP_CRC32.crc`
selects the CRC extension. `__AARCH64EL__` separately requires little-endian data.
The worker tests only the missing macros and caches the decision. An unavailable
capability takes the next alternative. The author is responsible for matching
the feature macro, Linux capability and compiler extension to the instructions.
[Target selection](../tools/native.md#native-instructions-and-module-selection)

For example, the [lane selector](../tests/integration/native_assembly/lanes.vive)
tries `target x86_64 cpu.avx512f cpu.avx512cd` first. It returns
16 when both features are available. If either is missing,
the next alternative, `target x86_64 cpu.avx2`, returns 12 when AVX2
is available. If neither alternative qualifies, the leaf takes its
ordinary refusal exit and the caller returns 1. Reference execution and a
native build with `VIVE_DISABLE_ASM` take that refusal path. Declare every
requirement explicitly. For VEX-encoded FMA, use `cpu.avx cpu.fma` so the
worker checks AVX availability as well as FMA.
[Selector tests](../tests/integration/native_assembly/check.py)

A line beginning with `|` contains a GNU assembler template line. Named operands bind an integer or view pointer as `%[name]` and its length in bytes or slice elements as `%[name_len]`. The target may qualify the register, as in `%w[name]` on Arm. Inputs use read-only register operands by default. Fresh integers occupy distinct early-clobber output registers. A `clobber REGISTER...` line declares additional modified registers. The emitter models condition-code effects and declares memory effects for borrowed views. The author must initialize outputs, respect the borrowed bounds and mutability, preserve the stack and other undeclared state, and fall through without unwinding. These are trusted machine-level obligations.

Each named operand must close with `]` on the same template line. A literal percent is spelled `%%`. An unfinished `%[out` or `%w[out` fails with `unterminated named assembly operand` at the declaring procedure. The checker requires every fresh output to occur in every selected target’s instructions. [Assembly operand proof](../../proofs/lean/ViveProofs/CoreSyntax/Physical/Assembly/Checked.lean)

On a target whose instructions accept either a register or a memory
source, `operand rm a b` lets the C compiler choose the location of
each named input independently. Each name must denote a live integer
parameter. The emitter takes a private snapshot at the declared width
before the instruction block. Every use of the selected operand must
accept both forms, including its access width. For example, on x86-64,
`addq %[delta], %[sum]` accepts a register or an eight-byte memory
source for `delta`.

`operand scratch dst count` initializes private read/write registers
from the address of `dst` and the value of `count`. A live integer, view
address, and view length can each have this mode. Within the template
the author can advance `%[dst]` independently of `%[dst_len]`. The C
emitter binds each scratch value with an early-clobber `+&r` constraint,
so even two equal input values can be used independently. The final
register values expire at the end of the block. The borrowed view
retains its original address, length, loan direction and memory effects.
Each input name has a single mode within its `target` section. Combining
`rm` and `scratch` for the same name fails admission.

For an alternative with both `cpu.NAME` requirements and explicit clobbers,
Vive emits a private C function with a `target` attribute for those features.
This lets the compiler accept a register such as `k1` in the clobber list.
The worker checks the features before calling the function. The compiler
must recognize each name in both the runtime query and the attribute.
Compile the surrounding code for the minimum CPU you support so refusal
and fallback can run there. [Native instructions](../tools/native.md#native-instructions-and-module-selection)

Native emission requires an assembly grant for each module that declares a
reachable assembly leaf. For a direct export, pass `--trust-asm-module FILE`.
For a package, grant its `asm:` origin in `[native].trust`. Module selection
chooses the implementation. Grant assembly separately from C foreign
symbols. The assembler checks
opcode and register spelling for the selected target.
[Package grants](../design/packages.md#declare-dependencies-and-exports)

#### Native export metadata

Use `./vive package build PACKAGE --kind static -o LIBRARY --header FILE`
to write a C header for the package's `[exports]` entries. Its declarations
come from the checked wrappers selected for the library. Shared library
builds accept the same option. [Building the package and its caller](../design/packages.md)

The declaring package sets `members` under `[native]` for its `repr C`
products. Each field has one addressable C member. The default
`"qualified"` mode prefixes the name with `field_`. The `"source"` mode
keeps ordinary source names. Both modes [escape names when needed](../../python/README.md#generate-c-for-an-existing-build).
Imports retain the provider's choice, including through a packed archive.
Both modes use the same size, alignment and field offsets.

For each public nominal name that identifies one C product or open
interface in the exporting package, the header exposes its `vv_obj_`
typedef. For an open interface `X`, the callback table is
`vv_table_vv_obj_X`. Its name is distinct from every product typedef.
A re-exported alias names the defining module's C type. If two public
module members share the same short name but designate different types,
neither receives that short typedef. Fixed arrays inherit their element's
public names recursively. For a generic product, the header also names
the application using public spellings of its arguments. Each argument
prefers a published nominal declaration to a transparent alias, with
ties resolved in lexical order.

The same rule names the status ABI's opaque carriers. A copyable value
uses `vv_snapshot_X`. An owner uses `vv_owned_X`, `vv_read_X` and
`vv_value_X_loan` with the corresponding borrow and loan functions. All
spellings of one type share a carrier, destructor and lifetime.
A method table can name a reader, loan or owner even when the header has
no constructor for that type. A method that takes it by value publishes
`vv_take_X` for the transfer. C++20 also exposes `vv_buf_X` for a
buffer of opaque residents published as `X`.

A direct C provider cannot reuse the name of a handle typedef or a
borrow, loan or disposal function issued by the same export group.
A call through a header can use the function it already declares,
including `vv_slot_loan_bind` and `vv_buffer_loan_bind` from `vive_abi.h`.

An included dependency provider header resolves C product and interface names
within its own package. The preprocessor substitutes the canonical
names for the duration of that include. Caller-facing typedefs use
the exporting package's public names.

With [`VIVE_CPP_NAMES`](../design/packages.md#use-source-names-in-c),
C++17 callers can use `vive::types` aliases for public products and
interfaces and `vive::codes` enums for exported code families. The
aliases preserve type identity. A generated enum has its own identity.
C++20 callers can also name private owners and snapshots exposed by
`VIVE_CPP_SPANS`. These choices leave the C interface unchanged.

For a library, `[native] signatures = "packet_api"` publishes the root
package's ordinary export signatures as a constant byte array. Its name
must be a distinct public data symbol. Each row gives the C return type
and the physical argument types, in declaration order. The table and
the C header derive from the same checked prototypes. The host remains
responsible for record layout, pointer validity and ownership.
When the header exposes several public names for a nominal type, the
first in lexical order supplies the typedef for arguments, result
members and owner layouts in the table. For a generic application the
table uses the spelling with public argument names.
[Signature format and scope](../design/packages.md#read-function-signatures-from-a-library)

Across all workers selected for a package link, declarations of one
external C function must agree on its parameter roles. An external
function cannot claim a public package symbol, including exported data,
the signature array and any owner table. A registered provider header
can supply a local definition or redirect the name. The host is
responsible for the linkage of names supplied through its headers.

`vive package emit PACKAGE -o DIR` writes `package.h` and the planned C
units without compiling or linking. Its JSON report lists input paths in
`sources`, generated C filenames in `units` and required runtime C
filenames in `runtime`. Compile the listed units from `DIR` and the listed
runtime sources from the runtime directory. Supply any foreign providers at
link time. A reachable worker supplied only as a prebuilt object cannot be
emitted as source.

Generated export and provider headers declare functions with C linkage in
C++ callers. Compile the generated units as C. C++ providers must respect
the same layout, lifetime and non-unwinding rules as C providers.
The [provider header](../design/packages.md#inline-an-export-in-a-c-or-c-caller)
for a record's allocator or disposer follows its declaring module into
compiled and inline bodies. It comes after type definitions and before
provider declarations and storage helpers.

To include a checked export and its callees in the package header, select
its public C symbol in the root manifest.

```toml
[exports]
scale = "vive_scale"

[native]
inline = ["vive_scale"]
```

The compiler checks every procedure reachable from `scale`. Its parameters and
results can use scalars (including `f32` and `f64`), fixed arrays and
`repr C` products. A plain product used only inside checked workers
can use the compiler’s internal layout. Workers can borrow `bytes`, `mutbytes`,
or a `ref<T>`, `slice<T>`, `view<T>` or `mutview<T>` of a C value type.
The wrapper checks alignment and separation for each borrow. It checks
the refinements of every initialized slice element on entry. For a raw
view, the worker checks an element's refinements when it reads the
element. A header can call a foreign C symbol when the host grants
the declaring module. The compiler checks the provider ABI against
the header's generated names and emits a C-linkage declaration after
the required object types. This does not change the provider's
effects, loan lifetimes or exit obligations. A reachable assembly leaf needs
the exact `asm:origin` of its declaring module in `[native].trust`.
The header compiles for the caller’s architecture and feature flags.
Dispatch checks the declared features and selects the first eligible
variant. With `VIVE_DISABLE_ASM` or no eligible variant, the leaf
refuses before publishing a result. The author declares all clobbers
and uses labels that tolerate duplication. Unknown symbols, ungranted
providers and workers that require saved state, the frame runtime or
concurrency fail header admission. Typed arithmetic
keeps its floating-point environment checks. A granted ambient operation
uses its declared policy in the caller's environment.
[Package planner](../Vive/Compiler/Package/Native.lean)

Under [VC-013](#vc-013) and [VC-017](#vc-017), a header body can
forward a `slots<T>` or `buffer<T>` owner that stays live on entry,
success and refusal. Helpers may also return shared references to
nested stores with checked loan origins. Both editable and shared
stores permit length and capacity reads, slot membership queries,
checked element borrows and read-only windows. An editable buffer
can lend a mutable window. Its elements can change through that loan.
Opening and closing the loan preserve the buffer descriptor. A local
reference can describe a private record or array with nested buffers
and slot stores. Reading a descriptor needs no declaration of its
element type. If the code reads a typed element, the header uses the
same layout as the library. All loan origins and refusal checks still
apply. A header cannot declare an owning store, mutate the store directly
or supply its own store disposer. When a callee accepts a store and
its body requires a storage operation the header cannot perform, the
planner keeps the worker in the library. When another store worker
calls an indexed editor, both belong in the library. The selected
worker uses local imports. An explicit `local = ["lib.vive#queue_length"]`
under `[native]` can end header expansion earlier. In both cases the
worker must be callable without saved banks and its signature must
satisfy the header rules. One immutable table in the matching library
supplies the worker addresses and the same store disposers used
by ordinary exports. Forwarding alone does not expose the resident layout.

The inline entry checks all arguments even on a path that skips the
worker. It rejects failed or mismatched handles and binds empty editable ones.
Ordinary refusal keeps earlier edits. A fault disposes the editable
stores and disables their handles. The [Lean host recipe](../../proofs/lean/ViveProofs/Packages/HostRecipe.lean)
establishes header eligibility and records the linked worker dependencies.
The native table and handle checks rely on the generated code and runtime.
[Forward a store from an inline entry](../design/packages.md#forward-a-store-from-an-inline-entry) ·
[Queue example](../tests/integration/packages/queue/lib.vive)

Include the generated header with `core/runtime` on the include path.
A function-like macro routes `vive_scale(x, &out)` to a private
`static inline` wrapper. The C or C++ compiler decides whether to inline
the call. `&vive_scale` and `(vive_scale)(x, &out)` use the public
symbol and require the matching library at link time. To pass the
private wrapper to a C callback or C++ template, use
`VIVE_INLINE_FN(vive_scale)`. Its address belongs to the current
translation unit. Both wrappers have the same C signature, check the
caller's inputs and publish results on the declared exits. Recompile
the caller when an embedded callee changes.
[Package example](../design/packages.md#inline-an-export-in-a-c-or-c-caller) · [C and C++ clients](../tests/integration/packages/native_exports.py)

For a C++17 host, `vive::entry<Function>` is a typed pointer to
the locally visible header entry or, if there is none, the external
function. Include the desired bodies before instantiating the selector.
C++20 span and handle adapters also have a single address. A handle
parameter accepts an lvalue of the required type and permissions.
It forwards the original descriptor without moving or copying it.
[Passing exports to C++ templates](../../core/design/packages.md#pass-an-export-to-a-c-template)

Under `[native]`, `local = ["vive_scale"]` lets the selected C export import eligible reachable worker bodies across package boundaries in an optimized build. These imports are exempt from the normal body-size budget. Cold and opaque calls keep external definitions, and provider grants and saved state still determine eligibility. Editing an imported body rebuilds that caller. The C compiler makes its own inlining decisions. [Host-local imports](../design/packages.md#compile-a-host-export-with-its-callees)

A `local` entry such as `"read.vive#compact"` selects a concrete worker by its package-relative file and procedure name. When reachable from a C export, it has a separate worker unit with the same local import policy. Selecting a worker adds no C entry and leaves the procedure’s visibility unchanged. Callers may still import eligible definitions.

Optimized callers can import a straight-line worker whose only steps
move whole values. They can also import a worker that passes one
scalar through copies, field projections or single-field products.
This gives the C compiler the bodies of generic swaps, constructors
and readers. A helper consisting of one buffer or sparse insertion
can instead transfer the item directly at the call site. Success must
consume only that item and refusal must keep every input. The combined
frame is checked before substitution. Explicit placement, cold and
opaque boundaries still apply.

A file and procedure selector in `native.inline` requests early native
inlining wherever a caller already has an eligible local definition.
The request follows indexed edits through eligible workers that select
a resident or adapt its frame for one call. The checks, both exits,
visibility, ABI and separate calls stay unchanged.
The `native.inline_in` table maps a source selector such as
`"lib.vive#twice"` to additional worker names for that entry alone.
A bare name selects a procedure in the same file. A file-qualified
name selects a procedure in the named file. A package-qualified target
such as `"std@1/bit_count.vive#bits_count_ones"` selects an imported
procedure in the caller’s planned local bodies. The entry may select itself
to request inlining of the local implementation into its adapter.
[Select a helper](../design/packages.md#inline-a-helper-at-its-vive-call-sites)

For [VC-013](#vc-013), the final package can map a declaring
module’s exact origin to a relative C include name under
`[native.headers]`. The include follows each C unit or inline body
that contains the provider. It appears after the generated types
and before the checked prototypes. The module still needs its
`native.trust` grant. The host supplies the header.

The host may list complete origins in `native.trust` or group them in
a [table](../design/packages.md#select-a-native-standard-module).
Each table key is the versioned package identity with its authority
prefix, if any. Its value follows the `sources` rules for naming files.
The driver joins the key, `/` and each path, then passes the resulting
set of complete origins to the same checks. For example,
`"asm:wire@1" = "crc"` grants assembly only in `wire@1/crc.vive`.

Under `[native]`, `separate = ["arithmetic.vive"]` keeps calls to that file’s shared workers from other generated units on their external ABI, including when `local` is set. Specify a package-relative path from `VIVE_ORIGIN`. Same-file calls may import the body, and an explicit `inline` export embeds eligible bodies in the header up to any linked store worker.

An inline worker can keep a variant whose arms have local layouts.
On a fault it unwinds the active arm along with the other live
fields. A store still uses the linked package's disposer.
[Inline image editor](../tests/integration/packages/queue/image.vive)

For a package with inline exports, `split_headers = true` under `[native]` gives `vive.export_package`, `vive.stage` and `vive_generate` one body header per declaring source. `package-decls.h` holds the declarations and code macros, so an edit confined to an inline body preserves the declaration header. `inline/reader.h` includes those declarations and the bodies from `reader.vive`. Source subdirectories are preserved, and package dependencies use `inline/@name@version/`. The generator percent-encodes special characters and prefixes a runtime-header collision with `@`. Distribute these files together. `package.h` includes the complete set. `vive.build` produces a self-contained library header. [Packaging options](../../python/README.md)

In a mixed link, each selected host export requires a concrete source binding. Exports outside the requested slice can lack a binding. The compiler follows each selected host’s original source dependencies for its required capabilities. A generated monomorphic object symbol resolves directly to its worker, even if an unused source method has the same spelling. [Host admission](../../proofs/lean/ViveProofs/Packages/Reselection/Hosts.lean)

Package ABI grants are a set. Publication stores them in sorted order with duplicates removed. When a dependency diamond supplies the same member twice, the reader compares both grant lists under this normalization, including lists from earlier archives. Rebased calls follow the worker resolved at their own source site. Adding an export with the spelling of a private helper preserves a call’s original target. [Grant normalization](../../proofs/lean/ViveProofs/Packages/Grants.lean) · [Rebased body](../../proofs/lean/ViveProofs/Packages/Rebase/Body.lean)

Checked procedure archives can encode occupancy masks wider than 64 bits as `xor64`. Each row stores the words changed since the preceding mask. The [inverse proof](../Vive/Compiler/Package/MaskDeltas.lean) recovers the original sequence. The reader also accepts dense masks. To supply an archive to a compiler predating `xor64`, pack the source with that compiler. [Archive reuse](../design/packages.md)

`nativeC export-many --interface FILE SOURCE OUT_DIR (PROCEDURE C_SYMBOL)... [flags]` writes a JSON report and a `C_SYMBOL.abi.h` header for each root alongside its C unit. The header contains the public wrapper and reachable provider declarations. `export-local --interface FILE` writes the report for all source groups and sends the embedded C to standard output. The leading `--interface` option can appear in either order with other leading options. Each group supplies its own grants, module selections and C host binding.

In either command, `--public-prefix PREFIX` selects all public names of concrete procedures in the root module, including explicit re-exports. It visits workers in declaration order and sorts multiple public names of one worker alphabetically. Ordinary imports, private declarations, generic procedures, methods and foreign or assembly leaves are excluded. Each C symbol concatenates the prefix with the public name, replacing periods with underscores. The report retains the selected spelling in `procedure`. The usual symbol, signature and grant checks apply to every selected export. An unsupported export fails the group.

The JSON report describes the generated C before optimization by the C
compiler. Use the following fields to integrate the exports into a build.

| Field | Build information |
| --- | --- |
| `sources` | Absolute paths of transitive source inputs, including import spellings, selected implementations and export configuration files |
| `exports[]` | Per-entry `root`, `procedure`, C `symbol` and `declaration`, `placement` (`external` or `embedded`) and `inlineRequested` |
| `exports[].files` | Relative generated files for the entry. An embedded entry has an empty list. |
| `exports[].runtime` | Whether the entry needs `runtime.c` |
| `exports[].providers` | Each required provider's symbol and C declaration |
| `exports[].workers` | Source, location, procedure and concrete instance of every contributing worker. The C symbol and declaration are null for instances consumed during lowering. The `provider` field identifies a foreign or linked symbol when present. |

Inlining and symbol retention in the final executable depend on the C
toolchain. [Batch and embedded export replay](../bench/foreign/local_exports.py)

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

##### Handling an owning call's status

| Raw status | Meaning | Ownership visible to the caller |
| --- | --- | --- |
| `0` | Entry refused before transfer | All input owners and output storage are untouched |
| `1` | Worker returned `err` | The declared error live set, which can reflect partial consumption |
| `2` | Worker returned `ok` | The declared success live set |

The raw entry checks whole-object extent, alignment and conflicts before
reading fields or entering the worker. The caller supplies valid pointers
and initialized Rust values of the declared types. Safe Rust methods call
hidden typed entries, recover the selected outcome and abort on unexpected
status. Keep preflight failure separate from the worker's declared refusal
when decoding raw status.

Incoming read-only `bytes` formals become synchronous `&[u8]` arguments and remain live on both exits. They cannot be stored, consumed, returned as new byte views or retained after the call. One descriptor transports the original pointer and byte length without copying the payload or making a boundary call per byte. Empty/interior slices and shared payload aliases are admitted. Descriptor objects are checked before reading payload extents; payloads must not overlap nonshared argument objects. An unsafe caller also keeps them disjoint from resident allocations that a consumed or mutable owner may change or release, and supplies readable immutable storage for the full call. General mutable/retained slices are outside this profile.

An incoming owner reference remains live on both returns. A returned resident loan must name a nominal host value and derive from its exact shared receiver; its Rust lifetime follows that receiver. Typed wrappers use `MaybeUninit` for vacant outputs and conditional `ManuallyDrop` recovery for moved inputs. Their explicit `--thread-neutral-provider` assertion covers allocation/release/drop behavior; transitive Rust type bounds determine `Send`, and generated controls remain `!Sync`. The compiler's profile alone grants no thread-transfer guarantee. Safe forgetting may leak a disposable owner and does not establish eventual disposal or protocol completion.

The additive Rust `slots` module retains the by-value API. `Slot<T>` holds either one live value or vacant storage; `get`/`get_mut` borrow only a live value, `take` empties the slot, and Drop destroys only a live value. Its generated companions use `slots::on(&mut owner)` for receiver methods or `slots::Access::<Owner>` for associated methods, with `&mut Slot<T>` for nonreceiver owning arguments. Every required live/vacant state is checked before C runs. A mismatch returns `SlotCall::InvalidState` without transfer, replacement or disposal. `Success` and `Refused` commit the complete declared live set before exposing scalar results; refusal may consume an input. Unexpected typed status aborts. Move receivers and returned loans continue to use the by-value API, and the module name gains underscores when necessary to avoid an owner-name collision. Slots retain their value's thread restrictions.

##### Placing outputs and accessing a mutable receiver

The private typed entry may place a fresh success-only word or nominal host output directly in caller storage when the bounded `OutputPlacement` analysis admits it. Checked occupancy is a premise: the selected place starts vacant, is initialized at most once on a path, is full on every successful root exit and vacant on refusal. After initialization, reachable operations may not mention it or perform allocator, destructor, foreign or unknown effects. Recursive, unsupported or budget-exhausted analysis retains staging. The actual ABI class is checked separately. Only opaque owning inputs use resident input storage; native controls, word inputs, loans and byte descriptors retain staging. Raw wrappers retain their existing preflight and staged behavior.

Fresh typed output storage must remain disjoint from complete resident allocations, and opaque accesses retain their provider restrictions. `Unpin` permits movement; it does not establish equality of arbitrary address-observing callback traces. Transient storage addresses are not stable value identities. The analysis and dependency-membership result are not a C/Rust refinement theorem. The [bounded qualification](../../docs/spec/results/core-positioned-placement.json) separates original native observations from correspondence of later generated products; provider validity and non-unwinding behavior remain explicit obligations.

A hidden typed owning entry may qualify its mutable receiver control pointer with C `restrict` only after classifying the whole specialized graph, including both call outcomes. Other arguments must be words or success-only vacant opaque outputs. The admitted frame/representation/owned-slot operations and checked calls have no byte windows, shared or borrowed slots, foreign leaves, faults, allocation or destruction. The wrapper stages the inline control in a fresh local and copies its current representation back on either outcome. All accessed live backing, including slot elements and occupancy flags, must be disjoint from the receiver's complete inline bytes even when it is a subobject of a larger allocation. Output storage must also be distinct. The raw entry keeps its independent checks; a failed classification retains the unqualified typed entry.

The [receiver access model](../design/typed-receivers/WindowAccess.lean) proves the access condition for finite classified traces and slot-subobject bounds at arbitrary stride. Complete footprints, correct C pointer-origin attribution, bounded accesses and disjoint live storage are premises. Its counterexample shows that separating top-level arguments alone is insufficient when an independent pointer reads a modified receiver. Source review supplies the correspondence to emitted C; this is not a C-compiler or Rust-provenance refinement theorem. The [qualification account](../design/typed-receivers/README.md) retains its original product/compiler scope.

The [maintained build guide](../tools/host_owned/README.md) and [bounded component evidence](../../docs/spec/results/core-owning-host.json) describe the qualified Queue/Pair/Page/Packet cases. Model witnesses, native rendering, Rust validity and provider behavior retain separate trust boundaries. This route adds no automatic Surface connector, general Rust-value equivalence, whole-application acceptance or performance claim.

#### Binding a Core procedure from Surface

A Surface caller uses the selected worker's checked contract. Core checks the ordered formals, types, loan origins, grants and live places on both exits. The [composition rule](../../surface/spec/SPEC.md#s-module-023) also applies across files and packages.

| What the caller supplies | What Core checks |
| --- | --- |
| [Copied scalar](../../surface/spec/SPEC.md#s-library-001) | Each operand denotes the value at its evaluation point. An edit by a later argument cannot change that value. |
| [Read-only window](../../surface/spec/SPEC.md#s-library-003) | The root stays live. Preflight checks the entire window before entering the callee. |
| [Edited owner](../../surface/spec/SPEC.md#s-owner-004) | The caller keeps the place on both ordinary exits and observes any completed writes. |
| [Taken owner](../../surface/spec/SPEC.md#s-owner-003) | Entry transfers the caller's obligation. An exit that returns the owner may reuse the physical input slot. |
| [Resident loan](../../surface/spec/SPEC.md#s-loan-001) | The producer identifies the parent. Its location and lifetime must cover all uses of the loan. End conflicting loans before owner cleanup or relocation. |

An ordinary refusal carries the live places of its exit. A fault unwinds through the caller's cleanup. Each returned resource retains its nominal identity and finalizer, even when another resource uses the same physical representation. [Resource contracts](../../surface/spec/SPEC.md#vc-004) · [Collection operations](../../surface/spec/SPEC.md#binding-collections-to-core) · [Core library](../std/README.md)

##### Exporting a Surface entry

`emit-core-export` preserves the selected entry's physical contract. `--export-name` can expose it under a new name. A copied procedure and its callers use the new name. A linked product re-exports the original procedure. An export links to its source when a selected signature uses a locally defined type, alias or named frame. Exports and launchers also link if a file owns types and a dependency imports that file or supplies a public method or policy. Separate entries then agree on the original identities and written type arguments. A snapshot of an explicitly supplied source buffer declares its own local types. A linked product needs a `.vive` path for its defining module. An indexed read needs a linked product if no visible call name reaches the imported table or its row offsets. Public logical providers keep their role headers and native targets. The host grants the emitted module before using them. The native wrapper has a separate public symbol and publishes the outputs of the selected exit.

For the [word caller](../../surface/spec/SPEC.md#read-a-callable-result), ordinary refusal preserves the fresh success-only result. A Boolean false or an error tag can be returned successfully. An editable input can still contain earlier writes on refusal. [Named exports](../../surface/spec/SPEC.md#s-export-001) · [Grouped exports](../../surface/spec/SPEC.md#s-export-002) · [Library builds](../../surface/spec/SPEC.md#s-build-002)

## Scoped traversal API

<a id="vc-014"></a>
### VC-014 - Structured traversal preserves access and indices

The [traversal Plan](../Vive/ScopedTraversal.lean) takes a writable span.
Each callback receives its original logical index and a write loan for one
cell. A split gives the children disjoint parts of the span and keeps the
parent's loan open until they join. For a positive chunk width and a
completed traversal, `Visits.exactly_once` covers every index from `base`
through `base + length - 1`, in any admitted interleaving. The Rust
adapter can run serially below its cutoff or after a refused spawn.
Each completed visit still counts exactly once.

The Plan is a Lean API. Connecting a source loop to it would require
preserving callback access, returned authority, captures, panic and
failure policy, and host boundaries. Ordinary source has two serial
forms with their own contracts.

- A [Surface count loop](../../surface/spec/SPEC.md#vc-014) can lower to
  a checked byte window and a private edit call. The call borrows one
  cell of the original buffer and takes its logical index as another
  argument. On refusal the loan closes and earlier writes stay visible.
  The [serial walker](../../surface/spec/examples/byte-walk.vive) has a
  [Reference proof client](../../proofs/lean/checks/TraversalCalls.lean).
  It checks the requested count, original index and one-byte loan.
  A collection loop over selected windows opens each descriptor once
  in input order. Each descriptor retains its parent, and the loop
  indexes from the start of the selected window.
  An indexed array, buffer or packed selection opens a whole window.
  An indexed byte descriptor already identifies the selected row.
- A [packed-byte map](#packed-byte-maps) can visit the source elements
  in reverse order while filling the destination from the start. Each
  element uses the byte order declared by its layout. Preflight and
  mapper refusal determine the visible output prefix.

Both forms use ordinary Core instructions. The Plan theorem applies to
traces of the traversal API.

## Admission and modeled execution

<a id="vc-015"></a>
### VC-015 - Surface must justify its translation

Core admits a procedure graph before any host selects an entry. The
[resolver](../Vive/Core/Check/Resolve.lean) finds declarations and
instruction operands. [`Vive.Core.withChecked`](../Vive/Core/Check.lean)
checks the graph, including custody on control-flow edges, scalar calls,
finite native instantiations, disposal and tables. Use `vive check FILE`
for this stage.

[`Vive.Compiler.checkExecutable`](../Vive/Compiler/Entry.lean) then
checks the procedure published as `main` by the entry file. A chain of
`pub import` selections can name a procedure defined in another file.
Reference execution and C emission use that procedure's linked name and
grants. A scalar executable must start with vacant
arguments and have a supported word result. A [service entry](../Vive/Compiler/Entry.lean)
must start with vacant data slots and fresh protocol grants. Both of its
exits must settle the grants and release owners, leaving only word
results. Use `vive check-exe FILE` to check the selected entry. A
reusable procedure can instead accept incoming data and authority under
its declared contract. C emission checks the entry for the chosen host.

#### Projecting a graph into the scheduler model

[`Vive.Compiler.Scheduler.assess`](../Vive/Compiler/Scheduler.lean)
projects representable procedures into the common scheduler machine.
The model has primitives with two successors, jumps, external branches,
calls, tail calls, structured forks and ordinary returns. A machine
contains an active task or a returned result. Continuation frames retain
the caller and any sibling or completed child. Primitives update local
and shared state. Waiting preserves the admitted live state.

The model checker validates instruction contexts and all legal
continuations. Elaboration inference returns an independently checked graph
whose erased instructions and signatures match the resolved input.
Parsing, source-name resolution and the selected library semantics are
inputs to these statements.

For accepted common programs, represented entry states, a valid initial world and the library laws, every finite scheduler/environment choice sequence retains the modeled typing/custody properties. Any completed return has its declared type. This is prefix safety, including executions that wait forever. It is not arbitrary termination, general deadlock freedom or correctness of every foreign runtime.

Use the [proof coverage report](../design/checked-declarations.md#check-proof-coverage)
to inspect the selected entry. Its `scheduler` field identifies the
theorem and premises when the projection succeeds, or the reason and
source site when the graph falls outside the model.

![Elaboration, Core admission and execution are separate checked stages](../../assets/spec/admission.svg)

![Conceptual pipeline animation, with a static alternative in the HTML reader](../../assets/spec/lowering.gif)

## Optimization and native rendering

<a id="vc-016"></a>
### VC-016 - Profiles preserve semantics

A native plan must preserve the result, ownership and visible effects
on each exit. For example, if the third element of a map refuses after
two writes, a grouped loop must publish those first two elements and
leave the third untouched. A guard can establish that a faster body is
valid. Its failure must lead back to the corresponding checked execution.

| To answer this question | Read |
| --- | --- |
| What does a lookup return, and which initializers are legal? | [Literal tables](#literal-tables-and-row-offsets), [computed tables](#computed-tables) |
| What happens when a byte conversion or its mapper refuses? | [Packed-byte maps](#packed-byte-maps) |
| Which checks did the compiler remove for this entry? | [Inspecting a native plan](#inspecting-a-native-plan), [bounds and value checks](#bounds-and-value-checks) |
| Can the worker change the order of accesses or use narrower storage? | [Loop schedules](#loop-schedules-and-visible-writes), [word representations](#word-representations-and-arithmetic) |
| Which assumptions cover calls and resources? | [Call frames and ownership](#call-frames-and-ownership), [host effects and allocation](#host-effects-and-allocation) |

#### Literal tables and row offsets

`[pub] table name width` declares 1..65,536 immutable words. Indent each row under the header. The next declaration or end of file closes the table. Whitespace separates entries. Outside quotes, `#` begins a comment. Each [`TABLE-WORD`](../../proofs/lean/ViveProofs/CoreSyntax/Physical/Tables/Word.lean) is an unsigned 64-bit integer and MUST fit the declared width. Use decimal, `0x` hexadecimal or `0b` binary digits, with an optional underscore between adjacent digits. The uppercase `0X` form takes consecutive hexadecimal digits. Use `word` or `u64` for 64-bit entries, including row offsets.

A table generated by a Surface declaration family or static loop must satisfy these rules after expansion.

A quoted byte sequence (`QUOTED-BYTES`) in a `u8` table contributes one entry per decoded byte, with no trailing terminator. It uses the UTF-8 and escape rules for [quoted byte arguments](#quoted-byte-arguments). Numeric entries and strings can appear together. For example, `0 "é"` contributes `0 195 169`. The 65,536-entry limit applies after decoding.

A table row also accepts the single token `be"..."` (`BE-QUOTED-BYTES`). Core decodes its contents as a [`b"..."` byte literal](#quoted-byte-arguments). The decoded bytes MUST fill the declared width exactly. The first byte occupies the most significant eight bits, independent of the target's byte order. For example, `be"(c) "` in a `u32` table denotes `0x28632920`. The trailing space supplies the low byte. This spelling is local to table rows. [Checked table examples](../bench/tabulate/literals.py)

The optional header clause `offsets index index-width` declares a second table with the same visibility. Its first value is zero. Each subsequent entry is the number of elements through the end of the corresponding data row. A quoted byte sequence in a u8 table contributes its decoded length. An empty string can delimit an empty fragment. Blank and comment-only lines contribute no row. Both tables obey ordinary entry-count and width checks. For example, rows `"é"` and `7 8` produce endpoints `0 2 4`.

The declaration defines a nongeneric, in-place word procedure. `call name index else outside` replaces an in-range index with its table value. An out-of-range lookup takes the refusal edge and preserves the index. A live read loan prevents overwriting the index. An unmarked table is local to its declaring module. Native code emits a read-only array and a bounds check. The checker records the lookup internally as `table.lookup`.

A Surface row traversal calls the offsets worker for both endpoints before calling the payload worker. Renaming or re-exporting the payload retains the offsets worker from the defining file. The payload indices are absolute. For the second row above they are 2 and 3, while the loop body sees indices 0 and 1 and values 7 and 8.
When sharing a cursor with another collection or using explicit bounds, the row length is the difference between its endpoints. A visit at relative index `i` reads the payload at the lower endpoint plus `i`. An explicit range checks `i` against that row length before each read.
When a template reads its own private table, calls to the payload and offsets retain the declaring file as issuer. The package header preserves this private association without making either name available for import.

For a numeric table with named columns, each table and label pair has
its own worker. For example, `A.B_x` and `A_B.x` keep distinct workers
when a source file or package imports either table under an alias.
A physical call to `Rate.fee` first selects an exact procedure or table
with that name. Otherwise, if this file defines the table or code
family `Rate`, the call follows its `fee` column when another file
imports this one.

#### Computed tables

A procedure can request precomputed results with
`tabulate width count` before its first instruction or label. The width is one of
`u8`, `u16`, `u32`, `u64` or `word`.
The decimal count ranges from 1 through 65,536. An explicit width
requires a nongeneric initializer with one live word argument retained
on both exits. Place `locals` before or after `tabulate`. In either
order a fragment MUST receive each local it uses as an input.
[Tabulated example](../tests/integration/source_forms/logical_calls/packed.py)

The inferred form `tabulate count` uses the declared type of a fresh
success result. Its nongeneric initializer has one live integer input
whose domain contains every ordinal from zero through `count - 1`.
If the input is retained, its value must be unchanged on each
precomputed return.

Both forms admit integers, booleans, copyable records and fixed arrays
of these values throughout the concrete call graph. A helper can borrow
an integral value by shared reference. The only input to the initializer
is the index, and a table row cannot contain a reference. Both forms
use the same count and fuel bounds. Structural key operations in the
initializer and its helpers are lowered before evaluating any row.
This includes [comparing a value with itself](../bench/tabulate/Reference.lean).
A native export can evaluate the [optimized initializer](../bench/tabulate/native.vive)
after eliminating redundant copies and branches.

The [table emitter](../Vive/Core/Tabulate.lean) runs the initializer on
each index from zero through `count - 1`. Each row starts with fresh
interpreter state and 100,000 instructions of fuel. Refusal, fault,
fuel exhaustion or a value too wide for the chosen layout rejects
emission. The diagnostic names the initializer, source location and
failing index. Accepted results become immutable C data. A call outside
the tabulated domain has the behavior of the ordinary checked body.
Reference runs that body for every input.

A package can share one inferred table among workers and inline host
calls. If the table covers every bit pattern of the unsigned input,
there is no miss. For a word input, the compiler can also
[prove](../Vive/Core/Reference/TableDomain.lean) that every miss reaches
ordinary refusal with the input intact, the result vacant and memory
unchanged. In that case the native worker may refuse directly. Other
misses, including negative signed inputs, still run the checked body.

`nativeC tables FILE` writes public literal and computed tables in declaration order as tab-separated names, word widths and unsigned decimal entries. For an inferred aggregate it lists one column per integral leaf, using field names and array indices in declaration order. Private tables are omitted. A refused computed initializer rejects the command before any table output. The listing uses the same checked values as native C data.

#### Packed-byte maps

A map applies a mapper to unsigned elements in a declared byte layout.

| Declaration | Arguments | Visitation |
| --- | --- | --- |
| `[pub] map name [reverse] input-layout output-layout mapper` | Read-only `src:bytes`, writable `dst:mutbytes`, vacant word result | Destination advances from the start. With `reverse`, source starts at the last element. |
| `[pub] map name inplace layout mapper` | Exclusive `plane:mutbytes`, vacant word result | Each element replaces its own input in forward order. |

Both forms declare a private nongeneric procedure. Use `pub map` to export it.
The generated loop calls the mapper and follows the same spawn rules as a
written procedure. A public map whose mapper requires authority must end in
`!{spawn}`, after any context option. A private map infers the requirement
unless the declaration ends in `!{}` or `!{spawn}`.

Add `with word` or `with bytes`
after the mapper name to place a live context argument immediately before
the result. Use a local or imported mapper name. A qualified mapper uses
the same dotted spelling as a module. The mapper must be nongeneric and retain the element word and
any context on both ordinary exits. It can allocate, refuse or fault.

With `word`, each element receives a fresh copy of the caller's original context. With `bytes`, each element borrows the same read-only view. The mapper may read it or pass a checked subwindow to another procedure. Its borrow ends with the call. The caller may lend a mutable actual read-only. A read-only source and context may overlap. A writable destination and context may use disjoint ranges of one allocation. At the native boundary the provider must keep every supplied extent valid during the call. Overlap of a nonempty writable range with a nonempty context refuses before processing, including for an in-place plane.

The input and output layouts specify byte order and width independently.
A 24-bit element occupies exactly three bytes and a 48-bit element occupies
six. `U48Order` supplies both six-byte orders for map families. The
[six-byte example](examples/storage-u48.vive) uses the same word mapper
for six-byte input and two-byte output.

| Stage | Observable result |
| --- | --- |
| Preflight | An incomplete input element or a short destination refuses before the first mapper call or write. An empty input succeeds with zero and skips the mapper. The host must supply disjoint source and destination ranges for a separate-output map, or one exclusive view for an in-place map. |
| One element | A mapper refusal, fault or result too wide for the output layout leaves that element untouched. The completed destination prefix remains visible. A fault follows the enclosing cleanup rules. |
| Success | The result word counts bytes written. The unused destination suffix stays intact. Borrowed views remain live on either ordinary return. |

The checked loop reads each element with `bytes.read`, calls the
mapper, and writes it with `bytes.write`. Reference charges one step
for each layout access, regardless of width. The preflight, loop
control, calls and mapper bodies also consume steps. Native emission
compiles the same loop. [Read-only lookup example](examples/storage-byte-map-context.vive)
· [Reference and native cases](../bench/byte-map/README.md)

Without `reverse`, source elements are visited in increasing order. With `reverse`, element `i` of the destination is mapped from source element `count - 1 - i`; the destination cursor still increases. Reversal changes element visitation, not byte order within an element. Captured words, mapper effects, refusal and fault follow this visitation order. Reverse in-place declarations and repeated mutable actuals are rejected, including two windows of the same mutable view; the existing host-entry overlap checks remain in force. `reverseElementBounds` proves the mirrored index identity and that its element lies within the input, assuming `i < count` and `count * width ≤ length`. This arithmetic result does not establish interpreter/native correspondence or C-renderer correctness. The [reverse-map replay](../bench/byte-map/README.md) separately exercises reference and native behavior.

#### Expanding a family of layouts

Use an ordinary static table of tags and byte layouts to generate maps.
The standard library exports `U16Order`, `U24Order`, `U32Order`, `U48Order` and
`U64Order`, each with a little-endian row followed by a big-endian row.
Selecting two rows independently produces every combination.

```vive
import std.byte_layouts (U16Order)

proc increment in x:word ok = err =
  add x x 1
  return ok
end

static for I input in U16Order
  static for O output in U16Order
    pub map reorder_{I}_{O} input output increment
```

This declares `reorder_l_l`, `reorder_l_b`, `reorder_b_l` and `reorder_b_b` in order.
To keep the same byte order on input and output, select one row and use
its layout twice. Each generated name must be unique.
[Layout-family example](examples/storage-layout-family.vive)

#### Inspecting a native plan

The `optimizedGraph` field of `./dev coverage FILE PROCEDURE` compares the linked Core graph with the graph prepared for native emission. When the alignment succeeds, completed serial Reference executions correspond in both directions under the same provider, preserving the outcome, final memory and provider state. An unsupported report identifies the first unmatched claim. The theorem’s target is the prepared graph. [Alignment theorem](../Vive/Compiler/Optimization.lean)

A projection can account for differences in private locals. It preserves every public argument slot on return and the final memory on both returns and faults. For `./dev coverage core/std/tests/sync/tasks.vive grouped`, the proof follows word assignments back to the inputs or values that produced them. It also proves that a discarded destination is vacant or contains a word, so replacing the assignment preserves fault cleanup. `Certificate.unrestricted` gives the result for typed inputs and any common provider relation, including providers that change their own state or a returned slot. When the proof needs stronger assumptions, the report names the required provider output frame and any input values that must be retained. [Word facts](../Vive/Compiler/Optimization/Tags.lean) · [Provider assumptions](../Vive/Compiler/Optimization/Retention.lean) · [Source-to-graph theorem](../../proofs/lean/ViveProofs/Optimization/Graph.lean)

The `optimizedGraph` report identifies the stage that supplied its target. At `stage: lowering` the reader validates the graph and caller choices of the prepared native worker. If preparation fails after optimization, `stage: optimizer` validates the output of the ordinary optimizer with the same ABI callback classification. `loweringError` gives the subsequent failure, and `stageTheorem` identifies the proof that any successful lowering under those settings retains the validated graph. In `core/bench/buffer-shrink/host.vive` the Rust provider supplies the size, alignment and destructor of `HostValue`. Pass its generated metadata to `coverage --host-types` to inspect the prepared worker. [Stage proof](../Vive/Compiler/Optimization/Lowering.lean) · [Host layout client](../bench/buffer-shrink/check.py)

The `selectedExecution` comparison starts with the linked Core graph. It follows the engine chosen by `Scheduler.callable` in each graph. The choice uses `Capabilities.usesSchedule` across all retained workers. A serial worker runs `Machine.exec` with a closed provider. A scheduled worker runs `Scheduler.execute` with the grants of its declared entry. The comparison covers completed public argument slots, the return or refusal, and final memory, including fault cleanup. It abstracts instruction counts and fault text. `inputClaims` gives the status of the earlier link and source interpretation. `sourceEngine` and `targetEngine` identify the two interpreters, and `sourceCallable` and `targetCallable` give their capability gate results. Rejection includes the gate diagnostic. `callableComparison` identifies a verified comparison of two permitted calls with the default scheduler options. The ordinary callable preflight accepts a protocol-free worker table directly. If the table contains protocols, the preflight examines the workers retained by default through-call optimization with the direct host ABI. An analysis failure preserves the original denial. `directSourceCallable` and `directTargetCallable` report the respective strict worker-table tests. `samePreflight` checks agreement of the effective permissions and diagnostic with the strict native worker check. [Dispatcher and observer](../Vive/Compiler/Optimization/Selected/Model.lean) · [Graph selection](../Vive/Compiler/Optimization/Selected.lean) · [Actual callable entry](../Vive/Core/Reference/Scheduler.lean)

`workerSafety` and `isolation` report `refuted` for a policy violation witnessed by the static model. `firstUnsupported` identifies the terminal operation and includes `model`, `policy` and an ordered `path`. Each hop identifies a feasible call instruction or a declared callback, its source location and callee. The path witnesses the exclusion in the static feasible-call graph. `unsupported` identifies an unresolved query. Consumers should handle both statuses and can use the path to locate the cause. [Verdict and source witnesses](../../proofs/lean/ViveProofs/Diagnostics/Policies.lean)

`serviceExecution` compares the linked graph with the graph prepared for the issued service executable. `serviceMode` records automatic service selection or an explicit `--observe`. `serviceInput` identifies the retained source interpretation when its own comparison succeeds, or the linked input. Each graph runs under the Reference service scheduler for 100,000 ticks. `launchProfiles` counts concrete launch configurations that represent every option, including any denied bank and epoch. The comparison succeeds exactly when every configuration produces identical report text or diagnostics. A mismatch yields a launch exhibiting the difference. The theorem about issued C identifies the graph supplied to its emitter. [Service comparison](../Vive/Compiler/Service/Compare.lean) · [CLI and emitter](../Vive/Compiler/Service/Product.lean)

`serviceWrapper` checks the unique `main` in the issued C unit. `--observe` selects the service entry when compiling a program. `VIVE_OBSERVE` selects JSON reporting in that entry. With JSON enabled, a completed ordinary call returns status 0 with its structured report. Otherwise the process returns 0 on success and 1 on refusal. Invalid configuration, failed required IEEE setup and a terminal fault return 2. Given the matching public state from the worker, the parsed wrapper reports the Reference banks, words, receipts and library results. The proof follows both preprocessor profiles through slot initialization, the call, publication and cleanup. [Wrapper proof](../Vive/Compiler/Service/Wrapper/Verify.lean)

`serviceWorker` interprets the worker parsed from the issued C unit together with its reporting entry. With observation enabled, a completed launch has the same decoded report and process status as the Reference result. The proof assumes successful launch preflight and pthread creation, and modeled little-endian LP64 helpers with available in-range storage. `workerSchedule` reports the checked selector class. `stock` compares the stock turns at 100,000 Reference ticks and C labels, with the same completed result for larger C budgets. `any-selector` covers every native selector at the checked budget. `all-orders` proves correctness of every finite return, with eventual return or quiescence under recurrent selection. `promptTurns` bounds prompt selectors for those certificates. A public-budget exhaustion with an `all-orders` certificate proves permanent nonreturn. [Worker invocation](../Vive/Compiler/Service/Worker/Invocation.lean) · [Schedules](../Vive/Compiler/Service/Worker/Orders.lean)

`targetProfiles` records the number of checked preprocessing choices. The complete family covers every combination of observation enabled or disabled, optimization off or for speed or size, and word helpers using portable, native or byte-swapped native loads. In ordinary mode, success and refusal yield status 0 and 1 respectively. A terminal fault yields status 2. `workerSchedule` covers whole labels and scope transitions. `effectSchedule` permits a switch at each activation, prefix operation and final transfer. The prompt bounds for joined workers are `promptTurns` and `effectPromptTurns`. Launch, fault and pending counts use the observed portable label profile. A reader that proves only that profile reports `targetProfiles = 1` and explains the additional case in `targetFailure`. [Target family](../Vive/Compiler/Service/Worker/Targets.lean)

Each comparison uses the same launch options, including the selected bank or epoch denial. Native turns may issue private identities in a different order. A checked response identifies the original stock report for those options. For `all-orders`, recurrence supplies eventual progress, while finite return agreement and permanent nonreturn hold for every selector.

Callable permission is checked on the linked workers. A Reference host then runs its original linked graph with the original engine, policy and fuel. Any reached protocol primitive uses the declared grants and protocol world. Service entry and `--observe` have their own fresh-grant checks. `Pipeline.public` compares denials and completions from independently interpreted source behavior with the prepared graph, given matched preflights and typed inputs. [Preflight](../Vive/Core/Reference/Callable.lean) · [Public comparison](../../proofs/lean/ViveProofs/Optimization/Pipeline.lean)

`scheduleOptions` identifies the options for which the comparison holds. If the source uses the scheduler and the prepared graph executes serially, the reader can combine a comparison of both scheduled graphs with a proof of serial replay for the prepared worker. At certain entries this relies on the default scheduler allocation settings and a fresh bank epoch, in which case the report gives `default`. The `arbitrary` cases quantify over all common scheduler options. Each case supports the callable theorem at its actual default options, subject to the two capability checks. [Option scope](../Vive/Compiler/Optimization/Selected/Bridge.lean) · [Comparison of the engines](../../proofs/lean/ViveProofs/Optimization/Selected.lean) · [Prepared replay](../../proofs/lean/ViveProofs/Concurrency/Bridge.lean)

When the optimizer replaces a helper call with its checked load or store, a completed prepared schedule can be expanded into a linked schedule. Each selector repeats once for an ordinary instruction or three times for entering the helper, performing the access and returning to the caller. Nested forks keep the same selected arm during the expansion. The comparison includes the public slots, held grants, bank identities and final scheduler world. When the inspected networks supply a completion budget and a unique terminal observation, the result applies to the stock execution order used by `Scheduler.callable`. [Schedule expansion](../Vive/Compiler/Optimization/Scheduled/Replay.lean) · [Access validation](../Vive/Compiler/Optimization/Scheduled/Replay/Access.lean) · [Stock comparison](../../proofs/lean/ViveProofs/Optimization/Selected.lean)

The specification reader `ViveProofs.Optimization.Pipeline` starts with a `Surface.Selected` result, retaining the exact root selection, source catalog and interpreted worker bodies. It validates both links from the interpreted program to the selected Core graph and from that graph to the issued compiler product. `Pipeline.optimized` uses the default optimizer result, `Pipeline.lowered` uses the native lowering from the coverage query, and `Pipeline.prepared` uses a callable request with its actual optimizer configuration and ABI. The checked source argument shape supplies both links. `runWith` compares the independently selected engines at the two endpoints, and `callable` includes their capability checks. `Product.corresponds` identifies the procedure in the exact returned graph. [Pipeline](../../proofs/lean/ViveProofs/Optimization/Pipeline.lean) · [File and source selection](../../proofs/lean/ViveProofs/Surface/Frontend.lean)

The `semantics` field identifies the interpreter in the certificate. After the serial comparisons, the reader can check a saved-word optimization under the executable scheduler. A removed empty restore takes its original refusal edge. An adjacent save and restore can become a single assignment. Run `./dev coverage core/bench/optimizer/scalars/call-loop.vive roundtrip` for a source whose prepared worker switches to the serial machine. For the two scheduled runs, every prepared budget of `n` ticks has a corresponding original budget between `n` and `2n`. The result includes the complete returned frame, memory, capabilities, protocol state, bank identities, next epochs, saved words and receipts. Scalar values are observed in the frame. The bank operations materialize their working copies from these slots. `preparedSemantics` names the selected interpreter for the prepared graph. For entries passing the callable grant checks, `Selected.callable` proves that both actual dispatches have the same completed frame and memory. [Scheduler comparison](../Vive/Compiler/Optimization/Banks.lean) · [Selected executions](../Vive/Compiler/Optimization/Banks/Dispatch.lean)

The bank mask tracks positions that may contain saved words. A distinct refusal edge removes the popped position from the mask, and cleanup keeps the positions that must survive. The cleanup proof follows the declaration order and compares the release history. An allocation checks the same bank and next epoch, including denial of a selected identity. In `core/bench/optimizer/saved-words/other-entry.vive`, control can enter the restore through a second edge. The validation tracks both incoming paths and the word copied before each save. [Stack analysis](../Vive/Compiler/Optimization/Banks/StackFlow.lean) · [Cleanup](../Vive/Compiler/Optimization/Banks/Sweep.lean) · [Allocation](../Vive/Compiler/Optimization/Banks/Allocation.lean)

A checked invocation transfers banks with empty stacks to a linked worker and restores the returned banks in formal-argument order. A nonempty stack in an unpassed bank can stay suspended across the call. The worker proof includes recursive calls, the actual grant split and rejoin, tail-call capability handling, protocol waits and successful receives. When the prepared graph selects serial execution, the comparison follows every reached ordinary call and return under its plain grant cut. In `core/bench/optimizer/scalars/call-loop.vive`, the caller invokes its optimized save/restore pair 1,024 times. [Linked frames](../Vive/Compiler/Optimization/Banks/Chain.lean) · [Protocol steps](../Vive/Compiler/Optimization/Banks/Protocol.lean) · [Serial dispatch](../Vive/Compiler/Optimization/Banks/Serial.lean)

The validator checks the native optimizer's bank marks across call and fork boundaries. A worker can receive or return saved words in a marked bank. A move exchanges both bank identities and their saved stacks. If the graph forks, the proof synchronizes individual ticks, including the choice of a child at each level, to cover every finite sequence of scheduler choices. It reconstructs the joined slots and bank rows from both exits. In `core/bench/optimizer/scratch/fixtures/nested.vive`, one worker saves twice in a recursive call and passes its stack through a move. The final restore in the parent reads a different bank, whose stack is empty. [Stack transfers](../Vive/Compiler/Optimization/Banks/Transfer.lean) · [Nested scheduling](../Vive/Compiler/Optimization/Banks/Schedule.lean) · [Interleaving theorem](../Vive/Compiler/Optimization/Banks.lean)

A scheduled comparison with typed entry slots can also hide a word written only in the source while proving that both final frames are identical. For each access the validator can remember both the original operand and the value it denoted when the access completed. In `core/bench/optimizer/forward-loads/invalidate.vive`, the carrier holds 7 at the store and 89 at the later load. The old cell value justifies forwarding 7. The proof follows allocation denial, the copy performed by the callee, and the ordered release of both owners. It checks that cleanup or an ordinary clear has exposed every slot by the return. The source and prepared schedulers then agree on the complete result at each budget. [Stored cells](../Vive/Compiler/Optimization/Cells.lean) · [Bank copies](../Vive/Compiler/Optimization/Banks/Copy.lean) · [Projected scheduler](../Vive/Compiler/Optimization/Scheduled.lean)

The Core optimizer applies constant propagation, access and owner-cell analysis, saved-word analysis and call-graph refinement to each concrete checked procedure. A bounds fact identifies the descriptor, index and complete access width. Each ordinary incoming edge must establish the fact, or a guarded body must establish it at its entry and preserve it to the use. Calls invalidate facts about writable actual slots and preserve facts about unpassed slots and retained formals. Byte stores retain their independent value-range refusal. The C emitter consumes the selected decisions for every native caller. Rust borrows reach the same bounds checks and optimized instructions. Native rendering and host toolchains remain in the trusted boundary. [Optimizer](../Vive/Core/Optimize/Pipeline.lean) · [Width and call-footprint proofs](../Vive/Analysis/Bounds.lean)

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

#### Bounds and value checks

For fixed-width byte accesses, `Remaining.Plan` can establish an extent from a measured limit, checked cursor order, subtraction and a sufficient-width comparison. Cursor order must hold before interpreting wrapping subtraction as a distance. Facts intersect at all incoming edges, including refusals and loop backedges; calls invalidate affected argument facts on both outcomes. `Plan.byte_fits` relates an admitted access to the actual borrowed byte extent at a reachable reference-machine instruction. `reference_load` gives the resulting read, while `oversized_store` retains exact unchanged-state refusal for an out-of-range value. Native lowering may remove only the established extent check; store value-width checks remain. These [source/model and finite native checks](../bench/optimizer/remaining-bounds/README.md) do not prove native rendering, pointer validity or a performance result for a later source revision.

The certificate may carry a measured upper bound through word copies and the appropriate unsigned-comparison edge, and track a proven zero cursor separately. Discovery only proposes candidates; the closed certificate must establish each use after joins and invalidation. Owning workers use the same remaining-byte analysis. These internal admissions preserve source outcomes, value-width checks and the checked fallback, and add no public range precondition or timing promise.

Literal and computed byte offsets use the same difference analysis. Independent groups of queries can each have a closed certificate. A successful window of length `n` supplies its extent. A length comparison or a subtraction with a proved lower bound can establish the same fact. The proof follows reachable Reference executions through joins and calls. It covers the read or write and preserves the independent refusal for an oversized store, including any earlier successful writes. [Difference proof](../Vive/Core/Difference/Reference.lean) · [Executable byte fixtures](../bench/optimizer/fixed-byte-bounds/README.md)

A separate `StoredWord.Plan` can discharge a store's value-width test when unsigned literal comparisons establish an upper bound for that word. Joins retain the larger incoming bound; writes, unknown effects and passed call arguments invalidate it on either outcome. A missing or exhausted closed analysis keeps the ordinary test. `Plan.value_fits` concerns every actual reachable reference visit, including restored call histories. The [byte store](../Vive/Core/CopyBytes/Access.lean) still requires external backing and enough room for the field. A short view or immutable backing refuses with unchanged slots and memory. Only the justified value test disappears. Earlier admitted writes remain visible after a later refusal. Ordinary and owning workers use this selector. These results establish neither host-pointer lifetime nor C-renderer or compiler refinement. [Plan](../Vive/Core/StoredWordPlan.lean) · [Proof](../Vive/Core/StoredWordBounds.lean) · [Fixtures](../bench/optimizer/fixed-byte-bounds/words.vive)

Fixed-offset byte reads and writes can use a compile-time extent instead of runtime offset arithmetic. A bounded initial chain of fixed-field reads and literal comparisons can share one entry length guard only when a short view must reach the same ordinary refusal without observable partial effects. `BytePrefix.Chain.short` relates that refusal to actual reference execution, and `Entry.called_refuses` preserves restored parent views and formal slots. Original body labels retain their checks for other incoming branches. Variable offsets, unsupported prefixes and stores retain their ordinary checks. The [fixed-field fixture](../bench/optimizer/literal-bytes/README.md) records the precise selection and native trust boundaries.

The typed-storage emitter can omit an interior word-span probe when a closed forward analysis proves a nonempty shrinking window on every incoming path. The current analysis handles procedures with at most 96 instructions and 32 slots; calls or unsupported operations leave the original checks in place. `span.open`, `move` or `drop` clears all analysis facts. The covered search implementation keeps its final probe checked. `Window.Plan.reference_load` relates each admitted load to the original interpreter's cell, slot update and successful continuation over every reachable intraprocedural prefix, assuming readable span/index operands and the declared frame size. This does not prove the C renderer or arbitrary host-pointer validity.

The typed-storage Range pass can separately prove word loads and owner stores within bounds, including across calls that leave the relevant slots unpassed. It considers at most eight storage/index/limit candidates in a procedure with at most 96 instructions and 32 slots. Unconditional certificates need no new entry test. Guarded specialization requires at least two distinct live owner/span and word-limit pairs and a useful loop check to remove; all selected limits must be within their storage extents before the specialized body runs. When all selected bounds use the same limit word, a failed gate continues in the original checked body. With distinct limit words, failure calls an outlined checked helper. The earlier Window pass remains active for word loads; byte accesses retain their existing checks.

`Range.Plan.reference_load` and `Range.Plan.reference_store` relate admitted operations to the original value interpreter along a reachable prefix, assuming the operation's readable operands and storage and, for a specialized path, the selected entry bounds. Calls may return arbitrary values into passed slots on success or refusal; the model uses the interpreter's ordered move/restore operations and preserves facts only where justified. A fault has no continuation in the caller. These theorems do not prove C rendering, compiler behavior or host-pointer validity.

The outlined checked fallback may receive a live word input by value when every instruction preserves that slot. Range analysis and `WordInputs.select` share a per-exit write footprint; passed call arguments and operations with unknown effects exclude a word from selection. `WordInputs.reference_slot` preserves the selected slot's exact value and occupancy across reachable reference-machine visits, including either normal call return. Only the private checked helper uses these copies; the public entry and specialized range body retain their existing calling conventions. This does not prove native rendering or change caller-visible writes, refusal or cleanup obligations.

A caller may select a private merge/weave worker without repeated access checks when the compiler proves both ordered, clamped run endpoints, the required owner extents and every selected output store. The proof follows actual interpreter prefixes, including prefixes before a later fault; its frame-size facts require the declared root and call arities. When all actuals satisfy a common extent bound and the bound itself stays in the caller, a local procedure with vacant locals that only moves values preserves that bound on both exits. Byte-window calls clear the tracked owner-capacity facts and retain normal window preflight/restoration. Unproved sites keep the ordinary checked worker. The public ABI and source-order refusal/fault effects remain unchanged. These model results do not establish general C-renderer refinement; the [call-bounds fixture](../bench/optimizer/call-bounds/README.md) separately compares native and reference outcomes.

#### Loop schedules and visible writes

Eliminating a loop or access check must preserve the failing iteration, successful-write prefix and endpoint behavior, including strict and equality-bounded loops. A version's bounds evidence applies after its guard succeeds. Grouped validation may resume at the first uncommitted iteration. Reordering a region requires preserving its observable exits, live values, ownership and effects.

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

An inclusive counted loop over two packed input views may use an `ordered` copy. The views may overlap. A guard checks that the counter can advance through the last lap without wrapping and that every accessed field fits. The limit need not be the start of a field. If the guard fails, the original loop retains its successful prefix and refusal edge. The [paired read example](../bench/optimizer/strip-loops/README.md) shows how to check coverage of the emitted copy and the scalar path. The C compiler, including its vectorizer, remains trusted.

A guarded directional byte-scan selection may lower a checked load/store loop to `memmove` while preserving its final loaded byte and scalar cursor/count results. The bulk path requires nonwrapping complete source/destination extents and direction-safe overlap. Failed guards retain the original scalar control flow, including byte propagation and partial-write refusal. The [memory-snapshot results](../Vive/Core/ByteMoveMemory.lean) and [loop selection](../Vive/Core/Optimize/ByteMoveRuns.lean) retain their local premises; they do not prove whole-procedure native refinement or the C toolchain. This adds no source operation, host ABI or Surface syntax. [Directional checks](../bench/byte-ranges/README.md)

The indexed-row analysis admits whole-row extent guards that divide the available capacity before forming row offsets. A failed guard retains the original scalar path, including partial writes and the first refusal. For selected nested loops with at most two remaining trips, a checked lap advances the counter once and preserves the dynamic bound. `StructuredLoop.ShortTrip.afterSecond` relates skipping the final header to the original modeled step, including maximum-word limits. The selector-to-renderer connection and native toolchain remain trusted. Source admission and the callable ABI are unchanged.

The checked shift-to-zero loop analysis can summarize an exact two-update loop using the incoming word's bit length and wrapping accumulator arithmetic. Its witness includes the header, both instruction orders and intervening jumps; retained interior labels still execute their ordinary source instructions. A zero input exits without reading or initializing the accumulator. `ShiftRuns.history_zero` and `history_total` relate the selected exit to actual reference histories, memory and untouched slots. The native renderer and compiler-specific choice to keep or summarize the loop remain separate obligations; neither analysis recognizes a container name or supplies a replacement container algorithm.

The [byte-loop proof](../Vive/Core/EqualFieldBounds.lean) establishes ordinary Core success and mismatch continuations for complete reads whose private scratch and exit results meet its premises. The native worker can compare the original borrowed bytes on those spans. If a bound or either view cannot cover the span, the scalar path retains the original checked reads and refusal edges. The proof concerns the Core machine. C and Rust callers exercise the compiled worker in separate execution tests.

A borrowed Rust record scan may return the fields used by a straight-line terminal directly from the last complete row when its checked cursor and extent justify every read. If no row is visited, the terminal sees its incoming words. If a partial row can expose intermediate assignments on refusal, the original checked reads preserve those assignments. Arbitrary continuations use the scalar path.

When both ordinary Rust block layouts would need a program-counter dispatcher, the renderer may place one copy of a loop body before its header. Side entries may enter the reachable copies while the original loop keeps its single entry. The copied graph preserves the ordered source destinations for every emitted edge. [Control-flow proof](../Vive/ControlFlow/LoopEntry.lean)

#### Word representations and arithmetic

For an unsigned minimum, either bounded operand suffices to bound the result. A maximum needs bounds for both operands. This permits narrower ordered map operations while preserving the original stored word, extent checks and refusal paths.

A word-width analysis may emit a 32-bit right shift when its closed analysis proves the source word fits 32 bits at that instruction. The selected literal count still follows the source word's modulo 64 rule: effective counts 32..63 yield zero for a proven 32-bit value. Unknown or invalidated facts keep ordinary 64-bit lowering. The analysis follows actual call/refusal histories; it does not infer a floating arithmetic contract from raw binary32 transport. This is an internal selection with no source, custody, host-ABI or Surface change; its model proof and native measurements remain separate.

For a typed wrapping sum, difference or product, the C emitter converts both operands to an [unsigned working type](../Vive/Core/Native/Integer.lean) and converts the result back to its declared type. The working type has 32 bits for results up to 32 bits and 64 bits for larger results. This avoids signed overflow under C integer promotion. The [modular arithmetic proof](../../proofs/lean/ViveProofs/Renderer/Plain/Operations.lean) covers the conversion for signed and unsigned results. Checked arithmetic keeps its original refusal conditions.

A private `word` local can use 32-bit storage if every read needs only the low bits or has a checked bound showing the high bits are zero. Formal arguments keep their original representation. For each reachable, nonfaulting primitive step, `WordDemand.Certificate.reference_step` preserves the edge, memory and projected output, including on a refused read. Projection discards the upper 32 bits of each selected local. With a mask checked without range facts, `Certificate.step_without_bounds` relates any two frames with equal projections, even at an unreachable instruction. [Checked mask](../Vive/Core/WordDemand.lean) · [Reference relation](../Vive/Core/WordDemandBounds.lean)

For bitwise OR, [`WordNarrow`](../Vive/Core/WordNarrow.lean) proves the result fits in 32 bits when both operands do. If the result can exceed that bound, `WordDemand` can still select a private destination when no consumer observes the high bits. These analyses leave the logical word unchanged. C compilation and machine execution remain trusted.

Word multiplication returns the low 64 bits of the product. For two sign-extended 16-bit operands, the complete signed 32-bit product has the same 64-bit encoding. Both backends can use ordinary wrapping word multiplication, including at control-flow joins and after calls that replace an operand. The native compiler selects the machine multiply. [Arithmetic](../Vive/Core/SignedProductArithmetic.lean) · [Fixtures](../bench/optimizer/word-narrow/words.vive)

For square root, the reference brackets the exact integer radicand between adjacent squared significands, chooses the nearest significand, and packs it once. The decoded-input proof covers every finite nonzero operand's shift onto the significand grid. Native conformance also depends on the selected floating-point environment and the platform square-root routine. [Integer bounds and rounding](../Vive/IEEE/Sqrt.lean) · [Decoded grid](../Vive/IEEE/SqrtBounds.lean)

#### Call frames and ownership

Structural `value.eq`, `value.cmp` and `value.hash` read their operands from the declared slots. SSA allocation preserves those slot identities through lowering to key workers. When an in-place hash requires a generated snapshot, the compiler marks its defining copy so rechecking reads the original key slot. The package codec retains the optional `keySnapshot` flag on that line. A copy stays usable while its original is borrowed, and a comparison between distinct slots retains both control-flow edges even when an earlier copy gave them equal values. [Operand roles](../Vive/Core/IR/Operands.lean) · [Allocation and refusal proof](../../proofs/lean/ViveProofs/Typing/Allocation.lean) · [Borrowed-key regression](../tests/unit/CoreTyping.lean)

The loan-state proofs establish immediate-parent retention and the universal [origin-coverage test](../Vive/Core/Loans.lean). [`SlotState.joinReads_retains`](../Vive/Core/Loans/Parents.lean) requires a valid parent index below the slot-table size; alternative-parent protection and successful coverage retain their stated premises. These results and [`BorrowPath.protects_root`](../Vive/Core/Loans/State.lean) do not establish complete checker correctness, native pointer lifetimes or provider refinement. The origin union is checked metadata; the runtime still carries one reference or slice, with no additional origin tag or host ABI change.

For a certified read-only call input, `readOnly_reference_slot` preserves the complete value and occupancy of its slot at every finite, reachable reference-machine visit. `readOnly_pair` preserves the equality of two certified inputs that start equal. `restore_pair` shows that writing back the two unchanged copies to a repeated caller slot has the same effect as writing once. These lemmas do not prove termination, whole-procedure purity or native-renderer refinement.

`ScalarInputs.preserves_slot` covers actual checked reference histories for the forwarding certificate. The separate `relation_lowering_keeps` lemma proves that comparison-result initialization and restoration of the two operands and result leave every outside caller slot unchanged, for identical operands or either ordinary call return. This is a local property of that expansion, not a proof of the complete key-lowering pass, C emission or a foreign provider. It supplies no restored caller continuation after a fault. Existing native argument selection and host ABI requirements are unchanged.

The [reference frame result](../Vive/Core/RangeReference.lean) also preserves every slot outside the record and field footprint of checked `pack` and `unpack`. This supports the scalar-input certificate through disjoint record movement; it does not certify writes to a selected input or establish native-renderer refinement.

The native renderer supplies a distinct C scalar object for each repeated input at an internal `restrict` pointer boundary. A floating input copies its representation bits. The public host ABI stays the same. The reference theorems cover the modeled machine. The C renderer and platform retain their existing trust boundary.

An individual checked exchange or swap can lower recursively into scalar field transfers. Record and storage-descriptor fields retain their original values and pairings; the original bounds checks precede all transfers. This changes the representation of one instruction, without replacing a library loop or changing its outcomes. The C renderer and compiler remain trusted.

Exchanging a field of type `owner` moves its complete descriptor, including the data pointer, length and any issuance flag, bank and epoch carried by the observed service. A later release reports the identity of the value occupying that field after the exchange. The same rule applies to owner leaves of nested records. [Exchange and release](../tests/integration/linked_calls/exchange-owner.vive) · [Emitted drain reader](../Vive/C/Compaction/Drain/Reader.lean)

The fresh sparse-storage certificate concerns admission at existing `slots.put` failure edges. `VacantSuffix.Certificate.on_prefix` assumes an actual finite reachable reference execution and a normal operation outcome; it proves that the certified put succeeds, without proving progress or excluding later faults. The checker uses the executable analysis while the reference proof retains its separate module.

[CallFrame.preserved](../Vive/Core/CallFrameProof.lean) establishes exact slot equality at the selected return for a validated claim. The proof follows the callee's actual reference history and the restoration of every occurrence of a caller operand. [VacantSuffix.Certificate.on_prefix](../Vive/Core/VacantSuffixProof.lean) and [CursorVacancy.selected_on_prefix](../Vive/Core/CursorVacancy.lean) use this result for the inferred plan. These are proofs about the reference value machine. They do not prove native aliasing, parallel scheduler refinement or termination.

#### Host effects and allocation

The [reference machine](../Vive/Core/Reference/Machine/Execution.lean) executes the checked graph. A [host driver](../Vive/Core/Reference/Host.lean) supplies initial slots and observes the result.

The [foreign word-return model](../Vive/Core/ForeignWords.lean) constructs the Core slots for either ordinary word-ABI completion. The host chooses status, staged words and external effects. `staged_word` relates populated originally vacant slots to the existing selected write list; `returned_input` and `caller_input` preserve each retained input and restore the complete caller slot for repeated occurrences. These are conditional return-projection results, not execution of arbitrary C providers. Ordinary and opaque reference execution still reject reachable foreign leaves; provider initialization, ABI, normal return and external effects remain trusted.

The privileged `runOpaqueObserved` reference entry accepts logical opaque identities and custody tokens, checks entry occupancy and records logical drops. It does not interpret Rust object bytes, authenticate host grants or prove that a native allocator/destructor implements those receipts. The owning-host component checks in VC-013 remain finite integration evidence, not a C/Rust refinement or terminal-protocol theorem.

Allocation refusal is observable even if a value is immediately dropped. The current shared allocation boundary preserves the actual allocator result under optimization, including LTO, without requiring unused payload stores to survive. A result-only optimization cannot silently remove a declared failure path. Placement and preservation of this boundary are native-adapter obligations.

Vector shifts, sparse gap growth, packed-byte maps and compaction finalization compile their ordinary Vive bodies. General compiler analyses may simplify their instructions when they preserve the observable effects. Native compaction operations retain their index and vacancy checks unless a closed control-flow certificate proves the corresponding refusal impossible on actual interpreter histories. A certified exhausted `compact.close` transfers the existing backing and kept length; other closes check the cursor indices. These internal analyses change no dynamic contract or Surface capability. Allocation, growth, occupancy bookkeeping and compiler-derived structural disposal use native support. The [runtime boundary](../runtime/README.md) identifies those operations and the scope of historical benchmarks.

The source contract specifies observable behavior. A missing optional
analysis keeps the checked operation. `cold` advises placement and has
no effect on typing or interpretation. Theorems for an analysis apply to
its model. The C renderer, compiler, runtime adapter and hardware have
their own trust boundaries. Measure the generated program on the intended
target for a performance claim.

## Runtime and target boundaries

<a id="vc-017"></a>
### VC-017 - Runtime roots are explicit

**Native projects.** A root `vive.toml` can select programs in `[bin]` and tests in `[test]`. Each entry takes no inputs. Success with no result exits zero. A single result word supplies an exit code from 0 to 255. Refusal and larger values exit 1. The host supplies arguments as bytes. A `std` dependency selects installed modules. Foreign authority still comes from the final host. [Project commands](../design/packages.md) · [Formatting and serialization](../std/serialization.md)

The [OS library](../std/os.md) uses mobile resources for files, TCP streams and child processes. Close consumes a stream on either exit. Wait consumes a child. Refusal outputs carry platform errno. Full transfers can fail after a visible prefix. The provider and OS implement the system calls. The scheduler certificate supplies no guarantee of disk durability or network completion.

The ordinary native C path uses the declared runtime and target capabilities, with `-pthread` for its supported concurrency runtime. Observation output is opt-in through `VIVE_OBSERVE`; it does not define the language's value semantics. Exact host behavior and linked components must be included in deployment accounting.

Within one generated namespace, an equality, ordering or hashing worker is
identified by its operation and concrete type. Selecting fewer roots preserves
that identity. These private names have no fixed spelling in the host ABI.
[Distinct keys](../../proofs/lean/ViveProofs/Packages/Symbol/Identity.lean)
· [Independent selections](../../proofs/lean/ViveProofs/Cost/KeyRequests/Images.lean)

#### Reference execution options

From `core/`, run `lake exe vive run FILE` to execute `main`. The
[driver](../Vive/Compiler/Reference.lean) selects the service entry
for a `main` with protocol grants or an explicit `--observe`. Without
grants, a `main` outside the single-word ABI selects the service only
if it passes [service admission](../Vive/Compiler/Entry.lean). It must
start with vacant slots and leave only words live on either exit.
A `main` with live inputs or a floating result can therefore use the
positional CLI. A native executable still takes no live inputs.

| Entry | Reference policy | Options |
| --- | --- | --- |
| [Service](../Vive/Compiler/Service.lean) | Alternates unfinished siblings, chooses the first external branch and allows 100,000 steps. Reports status, physical rows and any protocol observations. | `--branch-false`, `--allocation-fails`, `--lost-ack` and `--cancel` exercise environment choices. |
| [Positional](../Vive/Compiler/HostCall/Command.lean) | Defaults to 100,000 instructions and 1,048,576 live owner words plus buffer slots. Reports the selected exit, its payload and edits. | `--fuel N` sets the instruction budget, `--max-elements N` sets the allocation budget and `--deny-allocation N` refuses allocation attempt `N`, starting at zero. |

For a positional call, pass the procedure name followed by its live
arguments in declaration order. Use decimal integers, `true` or `false`
for Booleans, `hex:0123` for a byte view and `span:10,20` for a
read-only word span. `hex:` and `span:` denote empty views. The driver
checks integer domains. An `f32` or `f64` input accepts a decimal
rounded once at the declared precision or `bits:WORD` with an
unsigned decimal or hexadecimal bit pattern of that width. Pass each public
copyable record, variant or array as one [JSON value](../../surface/BUILDING.md#pass-inputs-to-an-entry).
Use the same encoding for borrowed host text, records and slices.
Fuel exhaustion reports a tool error. A
budget-based allocation refusal follows the procedure's ordinary failure
edge. Native code uses the platform allocator. The reference service
policy selects one schedule from those allowed by the formal model.

## Diagnostics and observable results

<a id="vc-018"></a>
### VC-018 - Errors retain the source cause

File and package diagnostics translate linked symbols to source names.
For a slot type mismatch, this includes an entry type that a peer imports
under another name. Ordinary words in the message keep their spelling.

A frame authority violation has code `S_FRAME_ORIGIN`, rule
`S-FRAME-001` and category `semantic`. Preserve the actual argument
location and the callee and supplying frame declarations when known.
A Core row without a token column stays a row. The editor highlights
that row in UTF-16 coordinates instead of inventing a first-column
argument, and links declarations only when the documents are available.
A more specific code such as `S_EFFECT` survives admission.

The editor resolves a located diagnostic against indexed and open files. It chooses the longest known file name followed by a valid source address, including names with colons, spaces or digits. An open file supplies the URI, text and version used for its diagnostic. [Diagnostic publication](../../proofs/lean/ViveProofs/Diagnostics/Editor/Report.lean)

Native [debug information](../design/debugging.md) maps selected instructions to their authored file and line through specialization. `--debug` retains worker frames except for explicit tail transfers. `--debug-info` permits inlining. Combined instructions can share a source site, eliminated instructions may have no address, and columns and variable types can refer to generated C. Public export names and ABI remain unchanged.

The [language server](../../editors/vive/README.md) resolves visible symbols through checked declarations. With `--project DIR` it uses the package's modules, features, selected implementations and archived contracts. Unsaved editor contents take precedence over disk. A versioned edit proposal does not write the file or buffer. An archive can supply a signature without a navigable definition.

Source diagnostics retain file/line, procedure and relevant block/instruction where available. Dispatch lowering maps synthesized tests back to their source call site. Compiler parse/name/type/admission failures are distinguished from program error returns and reference fuel limits.

A Reference fault reports the recorded file and line and the procedure’s source name. Import qualification and generic specialization retain the lexical name for this message. The issuing frame also identifies the selected worker symbol. [Source of the name](../../proofs/lean/ViveProofs/Diagnostics/Specialization/Restored.lean)

When selecting an adapter for an exclusive slice or resident edit, a failed target lookup identifies the requesting instruction or binding. A failure in the signature identifies its declaration. A rejected body instruction identifies its own row. [First failing source site](../../proofs/lean/ViveProofs/Diagnostics/SliceIssues/Origin.lean)

`./dev signature FILE [NAME]` describes calls in the entry file's scope.
The query reports the declaration location, visibility, parameters and
their modes, ordered results on success and refusal, and example call
forms. A framed declaration also exposes its physical entry and exit
places. Published signatures, declaration families and fragments appear
in `templates`. A signature offers a splice for a nonempty input group
or a whole procedure header with its roles, defaults and both exits.
A call with concrete operands still undergoes type, effect and
loan checking. [Signature query](../../surface/README.md)

The Core `declarations` command writes the checked interface to standard output and exits 0 on success. Source parse or type rejection exits 65 and reports its diagnostic on standard error. File or import I/O failure exits 1, and invalid command usage exits 2. A failed query yields no interface. [Declaration command](../design/checked-declarations.md)

A positional call with one scalar result returns `{"status":"ok","result":N}`
on success. Boolean `false` publishes 0 and `true` publishes 1.
An `f32` or `f64` publishes its complete IEEE encoding as an unsigned
integer, including the sign of zero and any NaN payload.
A public aggregate uses its typed JSON representation, including all
nested scalar fields. On either ordinary exit, a loan publishes a
snapshot of the selected range or value. A taken input returned in the
same slot appears at its declared position in the payload. `&T` and
`T[]` use typed JSON. Byte and typed windows use `hex:` with two lowercase digits per byte,
including padding. No descriptor survives the call. With zero or several
results, `result` is an array in success result order.
Ordinary refusal sets `status` to `err` and `result` to null. A nonempty
refusal payload adds `error`, a single value or an ordered array.
On either exit `edits` maps editable inline inputs to their final values.
`mutableBytes` lists editable byte arrays in argument order. Each field is
absent without corresponding inputs.
[CLI and host examples](../bench/host-results/README.md#compare-success-refusal-and-fault)

Read the JSON status to distinguish success from refusal. The service entry reports row states
and any resource observations instead. These are CLI reports. For
transport across a native boundary, use the selected [host ABI](#vc-013).

## Compiler work and capabilities

<a id="vc-019"></a>
### VC-019 - Checking is bounded and reproducible

Common context inference and typed generic checking must terminate or report an implementation limit. Arbitrary program safety and eventual resource release are not decidable by one complete effective checker. Required evidence can be supplied by admitted library laws and supported dynamic checks; unsupported programs may be rejected conservatively.

Core checks the captures, mobile types and ordinary exit states of joined workers. Running the compiler’s own declaration checks in parallel is a separate scalability goal. A future connector must record source and reviewed Git revisions, Core/toolchain versions, target, flags and selected profile. [Worker rule](#vc-008)

## Editions and cross-layer compatibility

<a id="vc-020"></a>
### VC-020 - Both layers evolve under one contract

Each Vive 1.x compiler and matching standard library MUST build every valid program from every earlier 1.x release unchanged. On the same supported target with the same application dependencies, grants and inputs, observable behavior MUST satisfy the earlier contract. This applies to Surface, handwritten Core and their supported host interfaces.

The compiler reviewed for draft 522 declares version `1.0.0`.
At the time of review, this was an untagged development candidate
awaiting release. It accepts `min_compiler = "1.0.0"` and refuses
`min_compiler = "1.0.1"`, including in dependency manifests.

This compiler reads and writes `.vpkg` format 11. An earlier
archive may retain a place or width choice that changes a charge or
conversion, or a call that bypasses a frame’s owner, even under an
unchanged approval.
[Rebuild suppliers in dependency order](../../docs/migration.md#rebuild-packages-and-proofs)
and keep the existing approvals while checking each client.

Standalone files use language 1. Each source [package](../../core/design/packages.md#choose-a-language-and-compiler-release) MUST declare `language = "1"`. The package's own version and optional `min_compiler` have separate meanings. See the [manual update guide](../../docs/migration.md) for draft programs and the [CPU compatibility policy](../../docs/spec/CPU.md#compatibility-policy) for release obligations and the separate rules for native artifacts, archives and persistent data.

The paired specs and shared manifest describe one reviewed contract revision. Any change to observable semantics, input/output contexts, capabilities, private visibility, host transport or supported admission paths requires a paired review and conformance update. Pure placement/performance changes may preserve the contract but must not inherit unrelated new proof claims.

The edition identifies a pair of documents. The [source review](../../docs/spec/sources.lock.json)
names inspected paths at a Git revision. For a change to an interface,
review the Git diff, update the source and affected rules together, and
run the fixtures for that interface. The [paired workflow](../../docs/spec/README.md)
explains which changes need a revision or a fresh source review.
Executable fixtures exercise the named cases at the tested revision.

<!-- compatibility:start -->
| Contract | Surface | Core target / current boundary | Connector |
| --- | --- | --- | --- |
| [VC-001](../../surface/spec/SPEC.md#vc-001) - Meaning and representation | Integers, domains, floats and packed lanes | Typed scalar operations preserve signedness, bounds and the selected overflow policy. | checked procedures |
| [VC-002](../../surface/spec/SPEC.md#vc-002) - Evaluation and control | Branches, loops and recursive calls | Each edge must satisfy its destination frame. Recursion need not terminate. | checked procedures |
| [VC-003](../../surface/spec/SPEC.md#vc-003) - Every outcome has a contract | Named and anonymous results, products, alternatives and refusal | Calls and matches track the type and live places on each exit. | checked procedures |
| [VC-004](../../surface/spec/SPEC.md#vc-004) - Custody survives every path | Explicit transfers and marked cleanup | Mandatory duties must be returned, transferred or settled on every path. | checked procedures |
| [VC-005](../../surface/spec/SPEC.md#vc-005) - Loans refer to actual backing | Projected places, anchored records and variants, and single-use destinations | Borrowing follows the actual storage. Mutable access requires separation. | checked procedures |
| [VC-006](../../surface/spec/SPEC.md#vc-006) - Liveness is not validity | Typed places and host projections | Live storage can still hold an invalidated host view. Host preservation promises are trusted. | checked procedures |
| [VC-007](../../surface/spec/SPEC.md#vc-007) - Values compose their duties | Generic records, variants, arrays and containers | Fields determine storage, copying, disposal and mobility permissions. An initialized cell owns its resident. Sparse field exchange preserves occupancy. | checked procedures |
| [VC-008](../../surface/spec/SPEC.md#vc-008) - Scopes own child work | Joined workers, linear task results, resource policies and opt-in progress | Workers split custody, retain shared loans and rejoin. Restricted calls bound effects. Opt-in wait analysis checks modeled lock and channel progress. | checked procedures |
| [VC-009](../../surface/spec/SPEC.md#vc-009) - Cancellation is a protocol | Cooperative cancellation and shared owners | A request does not imply completion. The C11 and pthread provider is trusted. | selected native adapters |
| [VC-010](../../surface/spec/SPEC.md#vc-010) - Protocol safety and progress are distinct | Channels and synchronization | Ownership and endpoint protocols do not guarantee scheduling progress or freedom from deadlock. | checked procedures |
| [VC-011](../../surface/spec/SPEC.md#vc-011) - Libraries declare the protocol once | Provider and resource contracts | Nominal operations belong to their declaring module. Protocol grants remain explicit. | checked procedures |
| [VC-012](../../surface/spec/SPEC.md#vc-012) - Public contracts are closed | Modules, interfaces, closures and checked export promises | Specialization checks the selected implementation. Dynamic dispatch selects a closed alternative or calls through a trusted borrowed table. | checked procedures |
| [VC-013](../../surface/spec/SPEC.md#vc-013) - The selected host path must admit the values | Native values, layouts and borrowed views | Each selected ABI admits its own layouts, exits and grants. Foreign code and native compilers remain trusted. | selected native adapters |
| [VC-014](../../surface/spec/SPEC.md#vc-014) - Structured traversal preserves access and indices | Serial loops, scoped windows and parallel workers on explicitly split ranges. | The formal traversal Plan remains a separate API. Ordinary loops do not inherit its theorem. | Checked calls and workers. Automatic partitioning through the traversal Plan is a candidate. |
| [VC-015](../../surface/spec/SPEC.md#vc-015) - Surface must justify its translation | Source mapping and Core admission | A lowered procedure undergoes Core checking. Native agreement is tested for specific inputs. | checked procedures |
| [VC-016](../../surface/spec/SPEC.md#vc-016) - Profiles preserve semantics | Call planning and native optimization | Optimizations must preserve the checked behavior. The scheduler certificate covers only its modeled projection. | checked procedures |
| [VC-017](../../surface/spec/SPEC.md#vc-017) - Runtime roots are explicit | Libraries, programs and tests | The final host selects exports, providers and runtime dependencies. | selected native adapters |
| [VC-018](../../surface/spec/SPEC.md#vc-018) - Errors retain the source cause | Checked queries, editor and debug information | An authored location can correspond to several optimized instructions or none. | selected native adapters |
| [VC-019](../../surface/spec/SPEC.md#vc-019) - Checking is bounded and reproducible | Specialization and incremental builds | Sharing thresholds guide code generation. Host resources and Reference fuel remain finite. | checked procedures |
| [VC-020](../../surface/spec/SPEC.md#vc-020) - Both layers evolve under one contract | Paired editions and release review | Stable rule IDs, source review and conformance evidence have separate roles. | review process |

### CPU conformance

The [release checks](../../docs/spec/CPU.md#release-checks) run these clients. The report for a particular target records the observed outcomes.

| Executable client | Shared contracts |
| --- | --- |
| [value-composition](../../surface/tests/component/test_composable_modules.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-011](#vc-011), [VC-012](#vc-012), [VC-015](#vc-015) |
| [mixed-packages](../tests/integration/packages/mixed_check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015), [VC-017](#vc-017) |
| [private-duty-units](../../surface/tests/component/test_operation_units.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-011](#vc-011), [VC-012](#vc-012) |
| [owned-records](../../surface/tests/component/test_owned_records.py) | [VC-003](#vc-003), [VC-004](#vc-004), [VC-007](#vc-007), [VC-012](#vc-012) |
| [private-recursive-inputs](../../surface/tests/component/test_private_call_graph.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-012](#vc-012), [VC-015](#vc-015) |
| [allocators](../tests/integration/allocators/check.py) | [VC-004](#vc-004), [VC-007](#vc-007), [VC-013](#vc-013) |
| [integers](../tests/integration/integers/check.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-013](#vc-013) |
| [objects](../tests/integration/objects/check.py) | [VC-001](#vc-001), [VC-005](#vc-005), [VC-007](#vc-007), [VC-013](#vc-013) |
| [object-views](../tests/integration/object_views/check.py) | [VC-001](#vc-001), [VC-005](#vc-005), [VC-006](#vc-006), [VC-007](#vc-007), [VC-013](#vc-013) |
| [foreign-callbacks](../tests/integration/foreign_callback/check.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012), [VC-013](#vc-013) |
| [differential](../tests/integration/differential/check.py) | [VC-001](#vc-001), [VC-013](#vc-013), [VC-015](#vc-015), [VC-016](#vc-016) |
| [object-providers](../tests/integration/object_providers/check.py) | [VC-005](#vc-005), [VC-006](#vc-006), [VC-007](#vc-007), [VC-013](#vc-013) |
| [ambient-rounding](../tests/integration/ambient_f32/check.py) | [VC-001](#vc-001), [VC-011](#vc-011), [VC-013](#vc-013), [VC-016](#vc-016) |
| [bfloat16](../tests/integration/bfloat16/check.py) | [VC-001](#vc-001) |
| [packed-words](../tests/integration/typed_lanes/check.py) | [VC-001](#vc-001), [VC-015](#vc-015), [VC-016](#vc-016) |
| [octet-loans](../std/tests/byte_buffer/check.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-006](#vc-006) |
| [typed-modules](../tests/integration/typed_modules/check.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012) |
| [typed-packages](../tests/integration/typed_modules/packages.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012), [VC-015](#vc-015) |
| [open-interfaces](../tests/integration/open_interface/check.py) | [VC-005](#vc-005), [VC-012](#vc-012), [VC-013](#vc-013) |
| [callables](../tests/integration/callable/check.py) | [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012) |
| [callable-packages](../tests/integration/callable/packages.py) | [VC-012](#vc-012), [VC-013](#vc-013) |
| [synchronization](../std/tests/sync/check.py) | [VC-004](#vc-004), [VC-008](#vc-008), [VC-009](#vc-009), [VC-010](#vc-010), [VC-011](#vc-011) |
| [native-projects](../tests/integration/packages/check.py) | [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015), [VC-016](#vc-016), [VC-017](#vc-017), [VC-019](#vc-019) |
| [editor](../tests/integration/tooling/project_lsp.py) | [VC-012](#vc-012), [VC-018](#vc-018), [VC-019](#vc-019) |
| [native-debug](../tests/integration/tooling/package_debug.py) | [VC-013](#vc-013), [VC-016](#vc-016), [VC-018](#vc-018) |
| [resident-helpers](../../surface/tests/component/test_anchored_iterator_gates.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012) |
| [scoped-groups](../../surface/tests/component/test_scoped_tasks.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-008](#vc-008), [VC-009](#vc-009) |
| [edit-groups](../tests/integration/tooling/edits.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-012](#vc-012) |
| [proof-coverage](../tests/integration/tooling/inspection.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012) |
| [package-interop](../tests/integration/packages/mixed_oracle.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012) |
| [durable-receipts](../../surface/tests/component/test_durable_kv.py) | [VC-005](#vc-005), [VC-008](#vc-008), [VC-012](#vc-012), [VC-013](#vc-013) |
| [export-promises](../tests/integration/packages/scoped_imports.py) | [VC-005](#vc-005), [VC-012](#vc-012) |
| [return-bounds](../tests/integration/packages/returned_indices.py) | [VC-005](#vc-005), [VC-012](#vc-012) |
| [typed-holes](../tests/integration/tooling/holes.py) | [VC-003](#vc-003), [VC-005](#vc-005), [VC-012](#vc-012) |
| [family-arithmetic](../tests/integration/source_forms/logical_calls.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012), [VC-015](#vc-015), [VC-017](#vc-017) |
| [integer-domains](../../surface/tests/component/test_integer_domains.py) | [VC-001](#vc-001), [VC-012](#vc-012), [VC-015](#vc-015) |
| [private-value-signatures](../../surface/tests/component/test_private_value_signatures.py) | [VC-002](#vc-002), [VC-003](#vc-003), [VC-007](#vc-007), [VC-012](#vc-012), [VC-015](#vc-015) |
| [frame-places](../tests/integration/source_forms/frame_places.py) | [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015) |
| [ieee-bits](../tests/integration/ieee_bits/check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-013](#vc-013), [VC-015](#vc-015) |
| [package-signatures](../../surface/tests/component/test_package_signatures.py) | [VC-003](#vc-003), [VC-012](#vc-012), [VC-015](#vc-015), [VC-018](#vc-018), [VC-019](#vc-019) |
| [source-1.0](../tests/integration/compatibility/1.0/check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-008](#vc-008), [VC-012](#vc-012), [VC-014](#vc-014), [VC-020](#vc-020) |
<!-- compatibility:end -->

## Running the reference tools

Start in `core/` with the [pinned Lean toolchain](../lean-toolchain).
The [split-view program](#a-complete-ordinary-program) allocates two
words, lets two children write disjoint cells and reads the second cell
after the join.

```sh
lake build vive nativeC
lake exe vive check examples/split-view.vive
lake exe vive check-exe examples/split-view.vive
lake exe vive ssa examples/split-view.vive main
lake exe vive run examples/split-view.vive
lake exe vive run examples/split-view.vive --allocation-fails
```

`check` admits one procedure. `check-exe` validates the entry and both
exits. In the SSA listing, follow the two edges out of `alloc`. On
success, the reference report has `status` set to `"ok"` and
`rows[1].word` equal to `11`. With allocation refused, it reports
`"err"` and both words are `null`. Both runs return a report and exit
the CLI successfully.

### Compare the native observations

With Clang available, generate the same program and enable observation
output in the C runtime. Compare its status and rows with the reference
reports above.

```sh
out=$(mktemp -d)
.lake/build/bin/nativeC examples/split-view.vive > "$out/view.c"
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime "$out/view.c" runtime/runtime.c -o "$out/view"
"$out/view"
"$out/view" --allocation-fails
```

### Generate a Rust binding

The [host example](examples/host.vive) reads one field of a `Point`.
Select the public procedure `read_point` and name the C symbol
`vive_read_point`.

```sh
out=$(mktemp -d)
.lake/build/bin/nativeC bind-rust spec/examples/host.vive "$out" read_point vive_read_point
```

The output directory contains the C worker and Rust binding. Follow the
[native guide](../tools/native.md) to link a caller. The [source guide](../examples/README.md)
covers other programs and the [spec maintenance guide](../../docs/spec/README.md)
covers the paired editions and conformance fixtures.

## Formal-model and proof boundaries

The common program theorem covers its modeled runtime under library laws. The typed-storage ownership/slot models, retained-reference/device/reactor studies, scoped traversal, native adapters and read-only host rules each retain their separate evidence. A frontend/native renderer requires its own correspondence evidence before claiming to inherit a model theorem end to end.

The [Lean specification](../../proofs/lean/README.md) shows which parts of each shared rule have proofs and what those proofs assume. For a certified entry, it relates the expanded source to execution of the selected Core graph. Its [integer lowering proof](../../proofs/lean/ViveProofs/Compiler.lean) checks the arithmetic plan used by the native emitter. C rendering and platform execution remain trusted.

Core's two-counter simulations establish universality under unbounded abstract storage, with bounded-storage failures separately modeled. The [two-stack simulation](../../proofs/lean/ViveProofs/Turing.lean) models the tape with unbounded lists.

Full database parity, a full Surface compiler, every platform/driver adapter and universal performance superiority are not consequences of Core admission. The [research evidence map](../../surface/FEATURES.md) records current proofs, experiments, proposed features and their limits without merging these claims.

## Interface source appendix

Standalone Lean clients import `Vive.Compiler.Load` to load and check a Core program, `Vive.Source.Module` to read its source files, or `Vive.Core.SourceScope` for procedure lookup and diagnostics. `Vive.Core.ByteRanges.Guards` contains the host overlap rows and their coverage theorem. The full byte-range model is available from `Vive.Core.ByteRanges`.

<!-- sources:start -->
Browse the [Core tree at the reviewed revision](https://github.com/vive-code-lang/vive/tree/11e9a6f7184572c9aff81c52fe92c1e5eed51532/core). The [review record](../../docs/spec/sources.lock.json) lists the files and directories in scope. A directory includes all tracked files below it at that commit. In a checkout with that revision, use `git show` to read one file. For example, this prints the Core checker as it stood at review time.

```sh
git show 11e9a6f7184572c9aff81c52fe92c1e5eed51532:core/Vive/Core/Check.lean
```
<!-- sources:end -->

## Qualification notes

A qualification records how a particular source revision behaved on specified inputs. For the current contract, use the [rule map](#typed-cpu-programs). For an executable check, choose a [CPU client](#cpu-conformance) or follow the [conformance workflow](../../docs/spec/README.md#normal-commands). When reproducing an earlier observation, use the tool and source revisions from its own record.

| Question | Current rule | Recorded study |
| --- | --- | --- |
| How does Surface lower a function? | [File procedures](#file-authored-procedures), [admission](#vc-015) | [Reference and native cases](../tests/integration/compatibility/1.0/check.py) |
| How do count loops preserve their bounds and owners? | [Serial counts](../../surface/spec/SPEC.md#s-iter-001), [ownership](#vc-004) | [Count replay](../../surface/tests/count-iteration/README.md), [latch lemmas](../../surface/tests/count-iteration/latch/Bounds.lean), [earlier per-function owner limit](../../surface/tests/iteration/function-count-owner-limit/QUALIFIED.md) |
| Where do input types come from? | [Input declarations](../../surface/spec/SPEC.md#s-infer-001), [numeric schemes](../../surface/spec/SPEC.md#s-infer-003), [procedure composition](../../surface/spec/SPEC.md#s-module-023) | [Shared signature](examples/private-call-graph.vive), [recursive calls](examples/private-recursion.vive) |
| What happens to signed leaves and copied fields? | [Signed compound values](../../surface/spec/SPEC.md#s-numeric-013), [field updates](../../surface/spec/SPEC.md#s-record-011) | [Contextual literals](../../surface/tests/numeric/contextual-literals/README.md), [field update cases](../../surface/tests/component/test_record_field_scopes.py) |
| How do libraries borrow word and byte windows? | [Loan origins](#vc-005), [storage](#vc-007) | [Word search](../../surface/tests/algorithms/word-search/README.md), [CRC-32](../../surface/tests/algorithms/crc32/README.md), [storage replay](storage/README.md) |
| Which host observations were checked? | [Host calls and exports](#vc-013) | [Captured ordering roots](../../surface/tests/host-ordering/captured/README.md), [direct field reads](../../surface/tests/host-ordering/fields/README.md) |

The [full qualification notes at `6110b259`](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/spec/SPEC.md#qualification-notes) retain the original descriptions, counts, pins, failure cases and references for these studies, including package reports, call planning and declaration catalogs. The [edition history](../../docs/spec/CHANGES.md) records changes to shared contracts.
