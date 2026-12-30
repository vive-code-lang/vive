# Vive Surface specification

How to declare a function, use its results and keep borrowed storage live.

<!-- edition:start -->
> **Paired edition 0.1-draft.523 / contract 535.** The [CPU profiles](../../docs/spec/CPU.md) identify the implemented interfaces. The review covers interface source at `ce818a2d370990c29cb04d4b1ec246d1c16ebad2`.
<!-- edition:end -->

Start imports and top-level declarations in column 1. Declare a function with `fn`. Its signature tells the caller what it reads, what it can edit and what the caller owns on each exit. A *place* is a typed location, such as a parameter or a record field. Use `proc` when you need to specify which physical places are live on entry, success and refusal. Core checks the lowered procedure graph before interpreting it or compiling it for a native caller.

![Surface, admission and Core execution, with separate native trust boundaries](../../assets/spec/layers.svg)

## Reading this specification

| Question | Start here |
| --- | --- |
| What does a Surface module look like, and how do I run it? | [Packet reader](#a-complete-source-example), [toolchain and quick start](../README.md) |
| How do I declare a procedure that returns a borrow or several results? | [Typed modules](#s-frame-002), [physical frames](#s-frame-001), [call arguments and results](#resolved-frame-calls) |
| What happens if a check or a call fails? | [Value outcomes](#vc-003), [cleanup on refusal](#framed-refusal-cleanup), [ownership](#vc-004) |
| Can I use or edit a value while a task holds a reference? | [Loans and their backing](#vc-005), [validity](#vc-006), [scoped work](#vc-008) |
| Can a C or Rust caller use this entry? | [Host admission](#vc-013), [build and export guide](../BUILDING.md), [target matrix](../../docs/spec/CPU.md) |
| What does Vive 1.x guarantee? | [Implemented CPU programs](#typed-cpu-programs), [conformance clients](#cpu-conformance), [open boundaries](#conformance-and-open-boundaries) |

**MUST**, **MUST NOT**, **SHOULD** and **MAY** specify requirements for the profile named by a rule. A **candidate** describes a proposed feature. An **implemented Core target** identifies a Core capability that a future Surface frontend could use. For an implemented Surface feature, read the source form, admission conditions and supported host entry together. The [conformance manifest](../../docs/spec/compatibility.json) identifies which examples have executable checks.

Each `VC-` identifier names the same obligation in the [Core specification](../../core/spec/SPEC.md). An `S-` identifier names a Surface rule. Link to these stable IDs when citing a contract. The grammar defines well-formed text. Type checking, ownership checking and Core admission determine whether a particular program can execute. The [maintenance workflow](../../docs/spec/README.md) explains how to revise both specifications.

## A complete source example

The [packet reader](../../core/tests/integration/compatibility/1.0/packet.vive) decodes a two-byte big-endian length, lends the payload to its caller and advances the cursor.

<!-- vive:check -->
```vive
type BE16 = bytes<u16be>

fn packet(src:bytes, edit pos:word) -> body:bytes@src
  size := src.BE16[@pos]
  first := pos + 2
  past := first + size
  guard past <= src.len
  pos = past
  return src[first..past]

pub fn copy_packet(src:bytes, edit dst:mutbytes, cursor:word):word
  pos := cursor
  payload := packet(src, edit pos)
  for i in ..payload.len
    dst[i] = payload[i]
  return pos
```

`[@pos]` counts bytes. Starting at byte 1 of `99 00 03 61 62 63`, the reader decodes 3, sets `first` to 3 and `past` to 6. The guard checks the entire payload before changing `pos`. The result `body:bytes@src` refers to the original bytes in `src[first..past]`. The caller must keep them live while using the result.

`copy_packet` passes its local cursor for editing. If `packet` refuses, `copy_packet` returns that refusal. On success the loop copies the payload and returns the advanced cursor. Run the exported function from the checkout root. The last argument is the starting cursor.

<!-- vive:run -->
```sh
./vive run core/tests/integration/compatibility/1.0/packet.vive copy_packet hex:990003616263 hex:2d2d2d2d 1
```

```json
{"status":"ok","result":6,"mutableBytes":[[97,98,99,45]]}
```

A length of 4 in this packet would fail the guard before the copy. A short destination fails during the copy. The caller keeps the completed writes, even on refusal.

<!-- vive:run -->
```sh
./vive run core/tests/integration/compatibility/1.0/packet.vive copy_packet hex:990003616263 hex:2d2d 1
```

```json
{"status":"err","result":null,"mutableBytes":[[97,98]]}
```

The [1.0 clients](../../docs/spec/CPU.md#replay-unchanged-1x-source) exercise both refusals and an empty payload with Reference and generated C. For a numerical loop, compare the [bounded sum](examples/sum.vive) with its [handwritten Core counterpart](../../core/spec/examples/sum.vive).

## Typed CPU programs

A source file or package can combine functions and physical procedures. Each has one checked entry and two ordinary exits. A native entry must also satisfy the [host interface](../../docs/spec/CPU.md) on the selected target.

<a id="s-frame-002"></a>
**S-FRAME-002 - Typed modules.** Indent a function body under its header. Use `=>` for a single expression on the header line. For example, `fn next(n:word):word => n +% 1` returns one wrapping sum. A function such as `fn done()` can omit its body if the entry state satisfies its success contract. To name success results, list them after `->`. Use `!` for refusal results. The [input and exit rules](#declare-inputs-and-the-two-exits) specify the modes, defaults and origins on each path.

A named signature supplies the whole contract. Given `signature Step n:word -> value:word, limit:word=4`, the body `fn next:Step => n +% 1` returns the increment and the default limit. A list of expressions supplies named results in order. An expression must follow `=>` on the same line. For an indented body, leave the marker off the header.

If a signature name contains a hyphen or is a reserved word, put it
in backticks. For example, declare ``pub signature `price-inputs`(n:word)``
in `layout.vive`. After `import layout`, use
``fn cost(..layout.`price-inputs`):word => n`` or give the inputs a
prefix with `` ..item:layout.`price-inputs` ``. For a complete contract
named `` `price-step` ``, write `` fn charge:layout.`price-step` ``.
Inside a family, `..{group}` splices the signature supplied for `group`.

A role header ending in `= core` binds [Core instructions](../../core/spec/SPEC.md#vc-002) through the following `end`. Grouped inputs keep their public paths. Each path such as `price.base` names one slot, distinct from any plain identifier. When the signature declares an anonymous success result, write `= core(name)`. Use backticks for a Boolean name, as in `` = core(`true`) ``. Only the instructions see this slot name. Keep the backticks on a role, local slot or group root named `` `true` ``, `` `false` `` or `` `else` ``. Also quote the variant tag `` `else` `` in `inject` or `case`. Bare `else` after the operands introduces a refusal target. Write `` match `call` `` to match a slot named `call`. In `match call`, quote an input named `with` before the case list.

Use `pub` to publish a declaration. The function below reads a record and returns a reference into it.

<!-- vive:check -->
```vive
pub record Row<T> revision:word payload:T

pub fn payload<T>(row:&Row<T>) -> item:&T@row
  return &row.payload
```

`row` borrows an existing record. `&row.payload` selects the field inside it. The origin `@row` requires the caller to keep the record live while using `item`. [Loan origins](#vc-005)

<a id="s-module-023"></a>
**S-MODULE-023 - Composition by procedure.** Files may import each other. Each selected name must resolve to a declaration. A cycle of re-exports with no defining declaration or a cycle in the expansion of an input group is an error. Calls can recurse. Each procedure has one checked signature in its declaring scope. This rule does not establish termination. [Mutually importing callers](#s-module-001) · [Signature expansion cases](../../core/tests/integration/packages/import_templates.py)

A published contract retains its producer's nominal types, labels, origins and required authority in a source file or compiled package. Two nominal declarations with the same spelling and representation remain distinct. A type alias preserves the type it names. An identifier resembling a generated worker or type name cannot capture an import or select a private declaration. For name resolution, see [module scope](#vc-012) and [file imports](../../core/spec/SPEC.md#importing-files-modules-and-procedures).

To use a type from the entry file, a dependency MUST import it.
If `entry.vive` imports `worker` and declares `pub type Count = u16`,
write `import entry (Count)` in `worker.vive` to use `Count` there.

In an imported family, `invoke parallel right(x,a) | callback(x,b)?`
can start two different workers named `right`. The first comes from
the definition. If the caller supplied `right` for `callback`, the
second comes from the caller. Each worker keeps its own visibility
also in [nested expansions and indexed calls](../../core/tests/integration/typed_modules/check.py).
The same rule applies to a generated [mapper, provider callback or disposal worker](../../core/tests/integration/packages/interop_calls.py).
A literal worker belongs to the definition’s scope. A worker supplied
as a family argument belongs to the caller’s scope. Each type argument
in a callback such as `via worker<Kind>` likewise resolves where written,
including a type argument inside a [quoted worker name](../../core/tests/integration/source_forms/logical_calls/families.py).
For example, a fragment can declare `Metric := n` and call
`Metric(Metric)` to convert that local value through `type Metric = u8`.
A worker named `Metric` at the expansion site has no effect on the conversion.
A worker declared inside the fragment takes precedence there.

A template parameter used as the name after `expand` takes a whole
fragment declaration. For example, `pub fragment Send(place dst, syntax action)`
can use `expand action(dst)`. In `expand Send(dst, Digit)`, the caller
supplies `Digit`, even when both files define that name. A private
fragment can also use `syntax action=Digit`. Omitting its argument
then selects the definition’s `Digit`.

An argument such as `expand Send(dst, Write_{key})` or a private default
such as `syntax action=Write_{key}` can compute a complete name. It resolves when
the input binds. The target after `expand` must be a literal path or one
declaration input. Both `expand Write_{key}(dst)` and a path with a
supplied module prefix are invalid.

When several manifest keys name the same provider, importing through any
of them selects the same declarations. A qualified import that denotes
two different dependency modules is ambiguous. Rename one manifest key
to select the intended module. Re-exporting a nominal type preserves the
defining provider’s public inherent methods. A packed template retains the bindings of its defining
file for nested invocations. Its private helpers stay outside the client’s
import scope.

A package module can supply bodyless `fn` declarations in its `interface` file.
Each has exactly one implementation among that module's `sources`.
`implements f(x, y)` binds the live inputs in declaration order.
`implements f in x y result?` binds the physical frame, including vacant
outputs. Both forms use the declared procedure name, including a protected
name. The parenthesized form also accepts protected input names, as in
``implements `read-slot`(`source-buffer`)``. After `in`, use Core slot
names. An opened field follows its input when the implementation
renames it. Callers keep the declared labels, defaults, modes, ordered
results and loan roots. Both forms inherit a declared `[deadlock_free]`
promise. A Surface implementation uses the arithmetic policy of the
declaration, including any explicit pin. Local types, named signatures
inside the body and short calls use the scope of the implementation.
For example, in `namespace lane`, `implements api_run(x) => step(x)`
looks for `lane_step` before `step`. Private declarations in the
interface are visible within the module. A `pub` declaration is also
available to importers. [Packet example](../../core/design/packages.md#mix-surface-and-core-procedures)

The checker determines admissible values, modes and capabilities at the point of use. Each procedure’s inputs, grants, effects, cleanup and export eligibility depend on that procedure and its calls. A signed value keeps its interpretation beside a byte or word view, provider, host input or opaque resource. Each projected provider formal must match its selected Core declaration. The selected entry’s contract determines the available ABI. Native grants and target requirements include reachable callees.

In the typed CPU profile, this rule supersedes graph-wide exclusions, caller counts, operation placement restrictions and source-size limits in earlier S-MODULE, S-ITER, S-OWNER, S-RECORD, S-OUTCOME, S-LIBRARY and S-INFER rules. Apply the local type, custody, loan, validity and provider checks to each call. For the exact earlier refusals and the revision they describe, see the [earlier reference and fixtures](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md).

## Physical frame procedures

<a id="s-frame-001"></a>
**S-FRAME-001 - Physical frames.** Use `proc` to choose where a vacant place occurs among the inputs or to refer to named Core frame states. An `invoke` passes the complete frame in physical order. The [Core file procedure reference](../../core/spec/SPEC.md#file-authored-procedures) defines the entry and exit rules.

In `frame`, `expose` and `state`, write frame, slot and state names
without backticks. Use the same spelling in an explicit Core worker’s
masks, instructions and loan roots after `@`, as in
`locals pos:Position@source-row`.
In Surface headers, calls and expressions, [quote each hyphenated
component](#s-lex-001). Quote hyphenated type names in either form.
For example, write ``field out obj `Host-A`.id`` in a Core worker.
Here `main` returns 7.

<!-- vive:check -->
```vive
frame Line-item unit-price:word
  expose unit-price
  state in-stock unit-price
proc price(%`Line-item`.empty) -> %`Line-item`.`in-stock`
  `unit-price` = 7
pub fn main():word
  let `unit-price`:word
  invoke price(`unit-price`)?
  return `unit-price`
```

A `proc` can list its slots before the arrow. For example,
[`map_init<K,V> map? reserve -> map`](../../core/std/owned_map_storage.vive)
starts with a vacant map and reads the requested capacity. Both types
come from the surrounding `places` declarations.
A parenthesized entry group can span lines in a `proc` or `method`.
In a family that takes `T`, the adjacent slots `(left:T,right:Count)`
use the supplied type for `left` and the declaring file’s `Count` for
`right`. The same bindings apply in both exit masks, as in
`ok(left:T,right:Count)`. The complete header determines how to read the
body. In an explicit Core procedure, each instruction also continues
across newlines within parentheses. Put `end` on its own line.

Physical entries, exits and locals use the same quoted type names, loans
and array counts as a `fn`. The catalog selector `::` is one token.
Spaces around it are allowed in a count like `word[Axis :: Last + 1]`.
Both `word[2]` and `array<word,1 + 1>`
hold two words. The [picker](../../core/bench/static-methods/picker.vive) takes
`order:&word[2]` and `rows:T[]`. The procedure uses
`order:&word[Axis::Last + 1]` for the same width. Its [implementation](../../core/bench/static-methods/pick.vive)
must lend the result from `rows` because the method specifies `&T@rows`.

<!-- vive:check -->
```vive
pub proc split(low?:word, val x:word, high?:word) -> low high ! low
  if x == 0
    fail 7
  return x & 15, x >> 4

pub fn rejoin(x:word):word
  if try invoke split(low, x, high)
    return low + 16 * high
  return low
```

Here `low?` and `high?` start vacant. `val x` supplies a word between them. The caller passes all three places to `invoke split(low, x, high)`.

| Exit | Results in declared order | What `rejoin` observes |
| --- | --- | --- |
| Success | `low`, `high` | For input 37, the two words are 5 and 2. The caller reconstructs 37. |
| Refusal | `low` | Input 0 publishes 7 in `low`. The caller can return 7. `high` remains vacant. |

A logical call to the same contract supplies the live input alone. For example, `match try split(x)` binds the results listed after `->` or `!` on the selected arm. Their order comes from that exit. Core checks liveness and ownership even when a branch or nested call changes a slot's state. [Runnable frame](../../core/tests/integration/compatibility/1.0/slots.vive) · [Outcome matching](#bind-the-two-exits-of-a-call)

A generic physical call uses the instantiated frame. For example, `invoke take_payload<word>(box, item) else clean` selects a worker with word payloads. The mode of `box` and the live set on each exit determine what the caller owns at `clean`. [Generic owner and split exits](../../core/tests/integration/source_forms/frame_places.vive)

For direct control of retained storage, list the physical slots and their live sets in `ok(…)` and `err(…)`. These masks have no logical result roles. A shared signature can supply both masks. A named frame state or grant can appear between complete typed groups. In the [channel example](../../core/spec/examples/typed-grants.vive), `(edit n:word, @tx, %Message.empty)` declares an editable number, a sending grant and a vacant message. Both exits return the updated number, grant and filled message, even if sending refuses.

Use a flat input group such as `..Step` with masks or named states. Omit group prefixes and `take` because each slot has its own name and the exits determine custody. Inputs keep their types, permissions and field openings. A plain input stays read-only. A physical call supplies every slot, including inputs with defaults.

<!-- vive:check -->
```vive
signature Step(val n:word)
signature Pair(a b:u8, ..Step) ok(=) err(=)
pub proc advance:Pair
  a, b = b, u8(n)
```

Here `=` includes all live inputs. An empty mask such as `ok()` or `err()` leaves no slots live. A simultaneous assignment evaluates each expression in its destination type before publishing the row. With `a = 11` and `b = 12`, passing 5 writes 12 and 5. Passing 256 refuses and leaves the original values intact. Use `move source` to consume an owner during evaluation. An indented body succeeds at its end. Use `return` to succeed earlier or `fail` to refuse. Assign the required slots before taking an exit. Both exits close scoped resources. [Shared masks and staged writes](../../core/tests/integration/source_forms/logical_calls/declarations.py)

A suffix `?` marks a vacant typed slot in a mask header. For example, `(val x:word, low? high?:word) ok(=, low, high) err(=, low)` starts with two vacant words. Writing `low = 7` then `fail` returns the first and leaves the second vacant. A type and leading `val`, `view` or `edit` apply to every name in a group. Exit masks and named frame states determine custody. Only a role header accepts `take`. In any indented header, use `view` for read-only access. Quote a mode name or `read` in backticks before another input name, even inside a shared type group. A comma ends that group. A name alone, including `val`, reserves a vacant slot whose type can be supplied on the exit. In `ok(err)` the slot is named `err`.

The [`api` query](../BUILDING.md#call-the-frontend-from-a-tool) of a physical module includes the frame of each public
`proc` and `method`. A method's declared inputs and both exits contribute
to the module fingerprint. Types named only on an exit also enter the
inventory, including private aliases reached through a reexported
procedure, signature or declaration family. The resolved signature defines
the frame. In a raw `in` clause, `dst`, `dst:vacant` and `dst?:vacant`
all denote the same untyped vacant slot. They publish `dst?:vacant` and
give the same fingerprint. A typed slot such as `dst?:word` retains its
declared type. Typed groups of ordinary places expand to individual slots.
In a slot list or exit mask, the whole annotation `vacant` specifies
occupancy even if a shared signature’s provider declares a type of that
name. In `array<vacant,2>` the element still names the type.

A named layout is private to its file. Declare `pub frame State fields...`
to export the name. Import it with `import meter (State as Reading)` and
use `%Reading` or `%Reading.ready`. With `import meter`, use
`%meter.State` or `%meter.State.ready`. The reader tries the complete
label first, then the last component as a state. A frame keeps its
defining identity through aliases and re-exports. An imported layout
in a file API and a frame's package `type` promise MUST retain the
`brand` of the defining file and frame. A named type and a frame
cannot share a name in one file. A module cannot publish both under
the same name. A published signature or family that mentions a
frame keeps the identity from its definition even if the caller
defines another frame with the same name. Using the signature or
family does not import the frame name. When forwarding
those places to another worker, write `invoke step(..)?`. The signature
reader suggests this forwarding form for a frame hidden from the caller.

Indent `expose` and `state` under the declaration. The next
unindented declaration or the end of the file completes the frame.
Each field needs its own annotation, such as `count:u8` or `rows:Cell[2]`.
Use `:vacant` for a slot without a declared type. Named states cannot
list that slot as live. Only fields declared with `:word` can be exposed.
The type belongs to the scope that supplied it. In a family with a
parameter `T`, `pub frame name x:Lane y:T` keeps the family’s `Lane`
for `x`. Passing `Lane` for `T` selects the caller’s `Lane` for `y`.
Omitting `pub` leaves both types unchanged. An indented procedure
taking that frame can use all its fields in the defining file. In any
other file, it can name only fields listed under `expose`, even with
backticks. A private member can share a name with the caller’s formal
or a hidden member of another frame. On either exit, a bare name
selects the visible place. These rules hold for file and package imports. The
[frame rules](../../core/std/word-collections.md#defining-a-frame) still determine
which positions are live on each exit.

A named frame can occupy any position in the entry list. For example,
`proc add(delta:word, %Counter)` keeps the entry positions live on
both exits. Use `-> %Counter` to return only that state on success or
`! %Counter` on failure. An omitted exit inherits the full entry live
set. Use `ok(…) err(…)` to list individual places alongside states on
an exit. If the caller binds the same frame, `invoke add(delta, %Counter)?` passes every slot of
`Counter`. A frame operand takes the complete name, including any module
qualifier. Only entry and exit declarations can select a state.
The `signature` command suggests a visible marker or `..` for a hidden
layout. Either form requires the corresponding bound frame.
Each name in `%Frame.state` is one identifier. Enclose a
name that spells a Boolean literal in backticks.

For a named frame, `frames` lists storage types in declaration order
under `slots`, with `vacant` for an untyped slot. Its `exposed` names
map to zero-based positions.
Each declared name in `states` maps to its live positions in ascending
order. These facts affect the fingerprint. A module query includes
published layouts and private layouts named by public procedures,
inherent methods, signatures and declaration families. An entry query
follows the selected header. A frame supplied to a family keeps the
caller’s layout even if the family’s file has a frame of the same name.
The file API spells each slot type as it appears in the type inventory.
Package source review uses canonical type keys and names private frames
relative to the source directory. Both include the records and aliases
used by each reported layout.

For a logical function, `frame` retains access modes, public group
labels and both physical exits. The `logical` object gives any integer
`defaults` as exact decimal strings. If the caller transfers inputs,
`take` lists them and `success` and `failure` give the ordered result
slots on each exit. An input can appear again as a result. These details
contribute to the API fingerprint. Physical declarations omit `logical`.

A generic procedure or method uses its ordinary name, including for
`--entry`. Its API row has ordered `type_params` and a sorted `requires`
list. The list includes declared bounds and inferred obligations on the
caller, including those forwarded by private helpers. If a parameter
requires both `key` and `ord` unconditionally, `key` covers both.
Requirements and the types they expose contribute to the fingerprint.
An obligation that depends on a hidden implementation can name the public call as
`selectedCall`. A recursive worker can report both a direct binding
and a `selectedCall` on itself. For example, a call that swaps two
type arguments must also satisfy the bindings reached after the swap.
The header-only `signature` query reports any written bounds on
remaining parameters in `type_bounds`.

The optional `bindings` array covers methods and overrides reached by
the selected calls or their nominal receivers. Each entry has a public
`name` when available. Its `applications` record the type tuples used
by each caller, including calls through ordinary helpers and exclusive
slice workers. The `caller` field gives a public name when available.
A selection through a generic helper can remain in the checked graph
even when the forwarded tuple has an exact implementation or the
default body has no type requirements. Each choice
lists its `kind`, matching `types` and implementation's `requires`.
An `exact` tuple takes precedence over a fixed `receiver`, a receiver
`family` or an ordinary generic's `default` body. A generic with
overrides lists the default body's requirements on its function row.
An empty `choices` list means the method needs an implementation.
A `selectedCall` whose
`procedure` is null refers to that choice's own hidden implementation.
A choice that makes further selections has a `worker`. Its value
matches `caller` on the applications made by that implementation.
A private worker receives a label such as `#1` within the report.
Private types and each worker's type parameters are numbered separately.
These labels cannot be used in source.

When checking defers a permission, `requires` on the application
records it for that tuple. This distinguishes spawning `pick<A>`
from spawning `pick<B>` when a caller uses both. The `workerSafe`
and `isolated` duties follow ordinary calls. A restriction such as
`permitted` can name positions in the restricted call's own frame.
For inputs that the effect analysis traces through ordinary helpers,
the application gives the grant in the method's own frame. If a
helper passes `pair.right` and then `pair.left`, a grant on
`pair.left` applies to slot 1. If a helper packs inputs into a
private record, indexed fields such as `sync@0.#0` identify the
first input's first field without exposing its name. Each exclusive
slice occupies one public slot both on the function's `requires` and
on the selected application. Overlapping paths or an unresolved
origin can leave just `workerSafe` on the application. The enclosing
call keeps its concrete check.

An application's `faultFree` duty means that a live resource has
no implicit disposer. If disposal depends on a type parameter,
the application lists `disposeOnFault` with the caller's `parameter`.
The parameter needs a disposer only if the selected worker can fault.
A later call after the resource is consumed can have a different duty.

Disjoint windows of one byte descriptor share its saved-word stack.
An application can require `sharedBank` at each affected zero-based
`position`. When present, `ifShared` names a caller input. The duty
then applies only if that input shares its descriptor. Both indices
count source slots.
A function or choice lists `bodyBankWrites` for input
stacks its instructions or ordinary callees may change. The selected
method must leave shared stacks unchanged.

A [scoped callback](#c-providers-and-synchronous-callbacks) keeps each captured loan
descriptor intact. `bodyDescriptorWrites` lists input positions for
which the body or an ordinary callee lacks that guarantee. At a
method call, `{"kind":"retained","ifCaptured":0,"position":2}`
means that capturing the caller's first input requires the selected
method to retain its third input. An edit of the bytes can preserve
their descriptor.

A scalar with a live reference may supply an ordinary read or a `val` input.
For example, `sum(&n, n)` can call `fn sum(p:&word, x:word):word => p +% x`.
If `p` already refers to `n`, use `sum(p, n)`. For generic `n:T`, an
`integer` or `float` bound establishes scalar storage. End the loan
before passing `edit n` or `move n`.

In a frame invocation, each use of a repeated scalar slot or word literal
needs a verified read-only position. For an explicit `edit` word input, a
known word constant such as `word.max` or `u8.bit_width` follows the
same rule. For example, `invoke keep<word>(x, x)?` can
call `fn keep<T>(edit a b:T)` when Core verifies that both positions
preserve the word. The same call can appear inside `fn via<U>(x:word)`.
Its `word` argument fixes the instance needed for the read even while
`U` is unknown. Core checks the selected method bodies when the abstract
declaration cannot establish that permission. A nominal receiver binding
can supply it while other type arguments are open if no exact override
can win. An open tuple can also fix the storage and the selected worker
through every helper. For example, `invoke keep<word,V,V>(x,x)?` can
use a reader even when `keep<word,i16,u32>` writes the word. With
`V,W` the writer can still win.
Owner reads and [scalar checks](../../core/spec/SPEC.md#literal-and-repeated-scalar-arguments)
include forwarded positions in unreachable Core instructions. A required
read can select a finite instance there even if no reachable call selects it.
An application found only on these paths carries `"reachable":false`.
The marker is absent if an executable path also selects that tuple.
An `ownerRead` duty on that tuple can still carry `"reachable":false` if
only these checks request the read. On either entry `checkedBy` lists
alternative paths. Each uses the same conditions as `ifChecked`.

A `readOnly` duty covers a scalar. An `ownerRead` duty covers a stored
owner, including its saved-word stack. `ifReadOnly` names the caller
input and `position` names the selected method’s input, both in source
slots. When the caller needs
its input preserved, the method must preserve the indicated position. An
`ownerRead` duty without `ifReadOnly` comes from a declared read. If
the duty is executable, it applies to every call of that body, including
those through a private helper. `bodyScalarWrites`
and `bodyOwnerWrites` list inputs whose scalar value or owned storage
the body or its ordinary callees may change. A choice also lists
owner inputs reserved for an edit or a take. `bodyOwnerReads` lists
conditional permissions. Each names a `position` and the type argument
indices `withoutDestinations`. These arguments must contain no
destination arena in storage. `bodyWithoutDestinations` lists the
same restriction for mandatory reads in this body, its executable ordinary
callees and its `via` callbacks under their bound type arguments. A `null` index means the loan reaches a destination in fixed
storage. The frame and the choices for the actual type tuple still
apply. If every choice grants the read unconditionally, the file API
can omit its forwarding duty.

`bodyConditionalReads` describes mandatory reads reached by checking
an input at an unreachable call. Each row pairs a `withoutDestinations`
index with an `ifChecked` list. An `input` index names a checked position.
A `scalar` or `storage` index names a type argument that is scalar or
stores a destination, respectively. All conditions in a row apply
together. An empty list indicates a private check. Package pins include
these conditional rows in `requires`.

A function or choice can list `faultFree`, `workerSafe`, `isolated` or `ambient`
in `bodyExcludes` if its own instructions or ordinary callees rule
out that guarantee. `ambient` rules out use in a callback that
borrows the host's floating-point controls. The scan stops at the
next method selection.
For a generic with overrides, the function row describes the default
body. Check the selected choice and any further calls for the actual
type tuple. An absent exclusion does not certify a concrete call.
A worker-safe body that can interact with resources may also report
`bodyEffects`. Each row gives a `label` and a `resource`. An
`input` resource names its zero-based public `slot` and a list of
field indices. An `unknown` resource has no established input path.
The analysis follows ordinary calls and stops at the next method.
Missing rows cannot certify a grant or an order of waits.
The fingerprint includes these effects, exclusions, selections and
obligations. It does not cover implementation behavior.

The `domains` object describes named integer domains in the public frames
and reachable field types. Each interval has inclusive `bounds`. Each
fixed-width domain names its `storage`. Bounds outside the JSON safe
integer range are decimal strings, including in nested field types.

The `nominals` array describes records, variants and resources using the
external Core declaration view. It lists types by name. Within each type,
readable `fields`, `alternatives` and their `payload` types keep their
declared order. A constructible record with [selected fields](#open-records-and-borrow-their-fields)
lists pairs of field and child names in `selections`. For example,
`["limit","bounds"]` means that `page.limit` selects `page.bounds.limit`.
For `bounds(*):Span` the pair is `["*","bounds"]`. Ordinary field
permissions still apply.
The API fingerprint includes this path because it also determines what
`charge(..page)` supplies for `limit`.
For a constructible type with [fields marked `order`](../../core/spec/SPEC.md#keys-and-ordering),
`order` lists their names in the order used by `ref.cmp`. These names
also contribute to the fingerprint.
`payloadNames` lists the names of each readable case's
arguments in the same order. On a constructible type, `fieldDefaults`
gives omitted integer values as exact decimal strings. Its keys are
field names for a record and `Case.field` for a variant. A sealed
variant can expose its cases while `constructible` is false.

For `derive zero`, `emptyValue` gives the readable integer overrides
for typed `..0` using the same names and decimal strings. An empty
object still records the grant. Its presence and contents contribute
to the fingerprint. Overrides of unreadable fields stay private.

For a type the caller cannot construct, `permissions` reports which of
`copy`, `forget`, `dispose`, `mobile`, `sharedElement`, `key`, `ord` and
`layout` the type supports. Each entry lists the type parameters that need the
same permission, in declaration order. An empty list grants the permission
for every substitution. A missing entry means it is unavailable.
For example, `pub resource Job<K,V> order rank:K payload:V` reports
`{"ord":["K"]}`. Comparing two borrowed jobs requires `K:ord` and
places no requirement on `V`. The fingerprint includes these permissions.
Private field names and inaccessible constructor defaults stay hidden.

`layout` covers the inline representation used by `sizeof` and
`alignof`. Only parameters whose storage contributes to that layout
need an inline representation. For `pub opaque record Bill<T> tag:u8
data:buffer<T>`, the buffer contributes a fixed descriptor, so the
entry is `"layout":[]`. Changing `tag` to type `T` requires `"layout":["T"]`.
The fingerprint records this requirement. The actual size and alignment
can change with the private storage. Each query result must fit in a word.

The `aliases` object gives the type parameters (`params`) and the
`resolved` Core type for each reachable transparent alias.
When a readable field uses a parameterized alias, directly or through
another alias, `fieldTypes` maps that field or `Case.field` to its written type.
An alias that refers to such an application also has a `target`.
With `pub type Id<I> = I`, `pub type Small = Id<u8>` and
`pub record H key:Small derive copy forget`, `fieldTypes.key` is `Small`
and `aliases.Small.target` is `Id<u8>`. Changing the target to
`Id<u16>` changes the field's width and the API fingerprint.

A named packed view exposes its projections in `packets`, even through
an alias. Each field gives its `layout`. A scalar at a fixed location
also gives `offsetBytes`. The `byteLayouts` array describes public
`bytefields` declarations, including the extent and each field's offset,
width and byte order.

For an imported type shown in the report, `typeOrigins` maps its
visible label to the original declaration. Reexporting through an
intermediate file retains that identity. A selected worker reports
origins only for types in its inventory.

For a whole module, `tables` describes each public indexed table under
its visible name. A numeric table or column reports its original `name`,
cell `type`, `length` and ordered `cells`. For packed rows, `offsets`
includes each endpoint, with a `name` when also visible. Its length is the row
count plus one. A public static table gives its original declaration
in `name`, its row count in `length`, its column count in `columns`
and its literal tokens in `rows`. Reexports retain the original name.
Rows retain their order and repetitions. These entries contribute to
the module fingerprint.

The `codes` object lists the ordered `members` of each public code
family, even when a separate type has the same visible name. A variant
publishes its cases only through its nominal. Each code member has a
`name` and its integer `value`, using the
same exact encoding as domain bounds. A family with attributes also
lists its typed `columns`. The `protocols` object maps each public
interface to its method names in declaration order. Both orders
contribute to the module fingerprint.

The `templates` object describes each published family, fragment and
signature under its visible key. Each entry’s `name` identifies the
original declaration and contributes to the module fingerprint.
Signature keys and names start with `..`. A re-export of `Port`
from `lib.vive` as `Row` has key `..Row` and name `..lib.vive#Port`.
A whole signature supplies a `header` of `fn` or `proc`, both exits
and `result_defaults`.
If a type parameter shadows a visible name for a declared type
used in that signature, the role and the type inventory give the
qualified name. The parameter keeps its bare name. Each procedure
and signature chooses the spelling in its own parameter scope.
When an import qualifier occupies the local module name, a captured
local type uses the filename followed by `::` and the type name.
Each published entry gives its `kind`, ordered `parameters`,
`requires_body` and `arithmetic` mode. Each fragment or family parameter
reports its binding mode (`value`, `place`, `static` or `syntax`) and
any declared type or default. The mode of a syntax input MUST remain
`syntax` when it selects a fragment, catalog or field.
An assembly fragment has `assembly` set to true. A register
arrangement such as `v18.{lanes}{cell}` MUST NOT select a byte layout.

A fragment or family has `"scope":"definition"`. Its header describes
the interface, captured types and effects required of callers. A named
type in `x:&Item` belongs to the declaring file. In `syntax T, x:&T`,
the caller supplies the type. The header MUST NOT predict the arguments
or the declarations chosen by a future caller.

In a public family or fragment, a parameter type or default MUST NOT
assemble a name. Each type constructor MUST be a complete lexical
name or a whole required syntax input. Forwarding that input also
preserves its type. Pass counts and range bounds as integers or inputs.
Use a distinct name for a static input if it would substitute for a
type constructor. These rules apply to required and optional parameters.

A public template default MUST use only literal values, built-in
numeric conversions and earlier inputs. A quoted input MUST keep its
binding in a grouped default expression. A quoted callee MUST select
a whole supplied input, even if its name matches a built-in conversion.
A caller-supplied catalog can
supply a literal member, a column or its length. A supplied type can
open a layout or construct a value. A runtime value or place may
supply a value in a runtime default. It cannot supply a name or
static expression. A default may read a single length such as
`rows.len`. A static or explicitly typed value may also read a
numeric property or a column of a member selected from a supplied
catalog. A default MUST NOT compose a path such as
`data.Packet.tag.stride`, which can select a private byte layout.
Pass the complete selection or perform it in the body.
A bare syntax name MUST come from
an earlier syntax input. To select a policy or label, supply the
complete operand at the call. Private templates, template bodies and
explicit arguments retain their ordinary lexical scope.

**Review the public declaration.** An ordinary declaration and one
issued by a family have the same contract. Renaming an import or
reexporting it MUST retain the original public supplier. A public
declaration retains the order of its fields, cases, signature
parameters, physical slots and exit masks. A counted slot exposes
the resolved count. A published default carries its effective type
or value when known. An expression that depends on an open parameter
keeps the parameter. A bound type parameter MUST NOT select a
same-named declaration.

The compiler MUST check each expanded operation for type, ownership
and permission requirements. A supplied procedure, method, fragment
or block resolves in its supplying scope. Binding a place such as
`items[i]` captures the coordinate. A syntax operand can read a
changed index when the body uses it. An opaque type exposes only
its accessible fields and public permissions.

In `Fee::{key}`, `key` MUST supply one member name. In
`Fee::{key}.{field}`, the dot belongs to the expression and `field`
selects the property or column. An argument, default or list cell
MUST NOT supply a separator or an unfinished selection. An input
can supply a qualified catalog such as `east.Fee`, a relative
field path such as `part.handle` in `row.{path}`, or a complete
operand such as `Fee::Item.rank`.

A public table or catalog MUST retain its ordered rows and cells,
including repeats. To approve an ordered policy, expose the table
or catalog that carries it. For example, a buyer that reexports
`Fields as Policy` can save `Policy.table`. Reordering its rows
from `[A B A]` to `[A A B]` changes the promise. The code that
reads the rows can change without changing this declaration.
A public promise does not specify a private implementation’s
control flow, operation count or order, or computed results.
To depend on a particular implementation, review and pin the
trusted artifact or Git revision.

**Pin the fields you need.** A package exports independent promises
for each public member. For a callable, `definition` identifies
the original public worker, `frame` pins the interface and
`providers` pins the reached native authorities. Saving only
`frame` permits a change of worker behind the same interface.
Pin `requires` to check changes to caller obligations, including a
new binding needed after recursive calls reorder their type arguments.
A buyer can separately pin the public `type`, `signature`,
`template`, `table` or `codes` of an ordinary or issued declaration.

An approved `template` object MUST match in full. Explicit
`"partial":true` within it allows the buyer to omit names inside
`referencedTypes` and `referencedFrames`. Each retained value
and the rest of the header MUST match exactly. Incompatible
approvals require manual review. Source and archive admission
MUST refuse an unknown or stale promise before execution or
publication. Editor checks MUST report the same change. See
[reviewing a source template](../../core/design/packages.md#review-a-source-template).

A host-bound procedure has a `provider` object. It records the
target (`leaf`), calling convention (`mode`), explicit C argument
and result mapping (`call`), count of bound callback inputs
(`callbackPrefix`) and declared resource `effect`. These facts
contribute to the fingerprint, including through a reexport.
A wrapper’s `providers` set MUST include each reached native
authority with its issuer, transfers, storage hooks and associated
public operations. A generic application retains the types that
select the native frame. A callback driver MUST include the
authorities available to its callback. Private worker names and
unreadable region fields stay hidden. A package promise of
`providers` MUST match the whole set. The actual grants for all
reachable providers MUST be checked before effects, including
for packed libraries and when no public promise was saved.
Package review also includes the transitive `workerSafe` guarantee.

The `methods` object maps each exported receiver spelling to its
inherent procedures, sorted by method name. A row with `entry` names
the public function carrying its contract. Other rows describe the
contract directly, using the same fields as a function. A generic
method’s selected body then uses the name `Receiver.method`.
Types reached through a method contribute to the module fingerprint.
Re-exporting a receiver alone leaves its workers out of `functions`.

A module query lists functions by public name and includes every
exported type. An interface method re-exported under the same name
as a table remains in `functions`. The table remains in `tables`.
A reexported worker keeps its selected `name`. Its `definition` joins
the relative file path or installed module name to the original public
worker name with `#`. Redirecting a reexport to a different definition
changes the fingerprint even if both frames match. Moving a function
within its file preserves the fingerprint.
Order within each frame still matters. The API prefers an
exported type name. For an unnamed dependency type, it uses the
declared module or a chain of public re-exports. If neither is
available, it uses the defining file’s stem or a relative path to
distinguish files with the same stem. Changing a private import alias
leaves the API name unchanged. Renaming a file can change a name
derived from its stem or path.

Selecting an entry limits the query and its fingerprint to that entry
and the types visible through it. Changing a reachable alias target,
packed layout or the order of exposed fields or cases changes the
fingerprint. The response always includes `functions` and omits other
empty top-level collections.

Physical declarations use Core's existing carrier types, ownership and requirement inference. Word expressions and structured control in a physical body lower to ordinary Core operations. The declared frame can carry several borrowed inputs, multiple results, or no value result. The caller still has to satisfy Core's aliasing, liveness and capability rules at each operation. Target-specific instructions and foreign calls retain their existing provider, target and trust boundaries. [VC-001](#vc-001) · [VC-006](#vc-006) · [VC-013](#vc-013)

### Declare inputs and the two exits

Within a parenthesized header or inline expression, a newline separates
tokens just like a space. An indented body starts after the complete header.
For example, the newline separates the two input groups here.

```vive
pub fn add(left:word
           right:word):word
  return left +% right
```

In a function, a parameter group gives several places one type and mode. An ordinary input retains its place on both exits. `edit` allows an in-place update, `val` requests value transport and `take` consumes the place on success. The ordered list after `->` names the values returned on success. An output declared there is vacant on entry. A previously declared `take` parameter may also be returned.

A leading `view` in a logical input group requests ordinary read access
for each place. This also overrides a mode inherited from `signature edit:`.
The type stays the same. For example, `view g:Group` and `g:Group` each
declare one input. `view:Group` names a place. A mode word followed by an
input name MUST start a group, including in an indented mask header.
A comma or a completed type ends a group. In an unfinished group,
`g view x:Group` is ambiguous and rejected. Write ``g `view` x:Group``
for three names, or `g:Group, view x:Group` for two. Quote `read` to use
it as a name in this position; it is not a mode. Field selections and
result lists do not introduce input modes.

An input group with `=integer` MUST contain one name. For example,
`fn choose(object, mode=1)` keeps `object` required under `places: word`.
Both `object mode=1` and `object mode:word=1` are invalid. For two
defaulted inputs write `object:word=1 mode:word=1`. This rule applies
to direct and parenthesized inputs, including shared signatures and
methods. A generated declaration can use an earlier static
integer by name. [LocalRate](../../core/tests/integration/compatibility/1.0/local_rate.vive)
computes `cents` before declaring `rate:word=cents`. The input must hold
an ordinary or `val` integer and the value must fit its resolved type. Transparent aliases
preserve the underlying literal type even when a type argument
chooses the integer width or floating-point precision. For example,
given `type Id<T> = T`, an input `delta:Id<i8> = -1` has the same
range as `delta:i8=-1`. Required and defaulted groups can appear in
any order. A trailing comma is allowed before the closing parenthesis.
Positional arguments bind consecutive inputs starting at
the first. Name a later input to skip an earlier default. Every skipped
or trailing input without an argument must have a default. This rule
also applies to `invoke`. A vacant destination requires a place even
when the callee declares a default value for that result.
With bare `..`, required inputs take the caller’s visible places by
public path. This includes the live inputs of `invoke`.
A static column shadows an enclosing local or worker input of the same name
until the row ends. This holds for inherited roles and for a fragment
that receives the selected place and forwards it. The worker binds its
own input again outside that row. A column surrounding the worker
declaration cannot override that input, including when the declaration
starts with `using` or `using on fail`.
For a qualified input such as `price.base`, the caller
can supply that path through an input group or a record named `price`.
Generated slot names do not participate in lookup. An argument label
names the callee's role regardless of the caller's slot names.
Optional inputs take their declared defaults. Write `fee: fee`
to pass a visible place for an optional role. With `..p`, a record or
named input group supplies its visible members. A missing optional
member takes the declared default. A named override wins in both
forms. A selected place must be live and have the appropriate type.
Core calls and the native interface still use the complete frame.
Changing a default affects callers that omit it when they rebuild.
A saved public frame pins the declared defaults. Each explicit
operand takes precedence, even when equal to the current default.

A free function starts with `fn` and is private to its defining file.
`pub fn` makes it available to importers. An explicit `open in sibling.vive`
on a private function widens access to that sibling alone.
[Imported procedures](../../core/tests/integration/source_forms/logical_calls.vive)

Use `proc` when the header places vacant slots among its inputs or
names a Core frame state. A reused signature follows the same rule.
A role header can declare a single unnamed result with `):T` and use
`=>` for an expression body.
In `proc exchange(take old:word, out? add:word) -> out old ! old`,
the second physical slot is vacant at entry. A logical call takes just
`old` and `add`. Success fills `out` and returns `old`. Refusal
returns `old` in its original slot and keeps `out` vacant.
[Interleaved slots](../../core/tests/integration/source_forms/logical_calls/declarations.py)

A colon after the parenthesized inputs declares one anonymous result.
For example, `pub fn identity(n:word):word => n` returns a word.
A refusal clause may follow the result type. An expression call receives
the value. An explicit invocation supplies its destination by position.
The destination is vacant on entry and live only on success.

The roles after `->` and `!` are place names. Their spelling has no
effect on how the header parses. Under `places: word`, `-> Row` and
`-> bytes` each name a word result. `-> count:word` declares the type
at the point of use. [Named and anonymous results](../../core/tests/integration/source_forms/logical_calls/declarations.py)

A dotted exit place MUST name an exact input group member. A taken
member returned on either exit keeps its physical input slot. For
example, `-> pair.left.box ! pair.right.box` returns the left owner on
success and the right owner on refusal. Use `fn f():m.Item` to return
a value of the qualified type. [Returned buffers](../../core/tests/integration/source_forms/frame_places.py)

Use `return` to supply success values in order or `fail` to supply refusal values. A statement body that reaches its end succeeds with its named places in their current states. Every required result must be live. The last statement has the same meaning as every other statement.

For a public logical declaration, C success pointers and positional CLI
results follow `->` order. A returned take passed by value is a result,
even when the worker reused its input slot. A C or Rust struct return
also publishes the `!` payload on ordinary refusal. The CLI reports it as
`error` in `!` order, with `result` null. Editable scalar inputs
keep their written values on either exit. The public declaration supplies
the host labels even if the implementation uses different place names.
[Host interfaces](../../core/spec/SPEC.md#vc-013)

```vive
pub fn extent(origin size limit:word):word
  if origin >= limit return 0
  if size <= limit - origin return size
  return limit - origin
```

Each condition runs once if execution reaches it. Only a selected return evaluates its operands. For example, `if valid(key) return lookup(key)` propagates refusal from either call. An unnamed result exists only on success. A partial result on refusal must permit forgetting when the caller discards it. Bind it to a named place to observe it in a handler. [Calls and effects](../../core/tests/integration/source_forms/ordered_value.vive)

Use `if` and `else if` to choose among updates. Only the selected statement evaluates the destination's indices and the new value. Without an `else`, all conditions can be false and leave the destination in its prior state. [Ordered updates](../SYNTAX.md#assign-the-first-matching-value)

Write `name?` to reserve a vacant slot anywhere in the caller’s frame. In `(low? x high?:word)`, all three are words. Only `x` is live. Every slot in a group with an access mode must be live. A reserved slot becomes live on each exit that lists it. Omit it from both exits for scratch storage. A scratch slot in a named signature inherits its type at the signature’s definition. The list after `!` names outputs or consumed inputs that must be live on refusal. A typed place after `!` introduces a fresh failure-only output. For example, B-tree entry returns an occupied handle and its value on success, and a vacant handle on refusal.

A lexical `signature Name` supplies a procedure header. At the top level
of a logical file, `pub signature Name` also makes it available to
importers. Use `fn copy:q.Read` for a function or `proc split:q.Split`
for a frame with explicit slots or exit masks. The provider resolves
earlier splices, nominal types, field selections, modes and defaults.
Each place in that signature uses its provider's default when present.
Other places keep the caller's defaults. [Selection proof](../../proofs/lean/ViveProofs/Parser/Headers/Signature.lean)
The contract keeps type parameters, lenders, scratch slots and both exits.
The checker validates a signature's type parameters and bounds at its
declaration, even if no procedure uses it. For example, `<T:integer>`
declares one parameter. `<T,T>` repeats the name and is invalid.
[Binder proof](../../proofs/lean/ViveProofs/Parser/Headers/Procedure.lean)
A `%Frame` or `@grant` still requires the frame or grant at the implementation.
Core callers use the resulting physical signature directly.

Declare a shared type parameter where its type is written.
For example, after `pub signature Item<T>(x:T)`,
`fn copy<T:integer>(..Item):T => x` binds the input to the procedure’s
`T`. Adding a type named `T` in either file leaves the input unchanged.
Use `places<T> item:T` for a named place, `places<T>: T` for a
default type, or `signature<T> edit: dst:T` for a shared input mode.
Those declarations supply types to consumers with matching parameters.
Each other type name must resolve in its defining scope, even in unused
roles. This covers qualified types such as `q.Index`, both exits and
elements such as `q.Index[]`.

Without a parameter, `T` selects a declared type. A shared role keeps it
in the defining file as well as its importers. With `type T = u16`
and `signature Args(x:T)`, `fn f<T>(..Args, y:T)` takes a `u16`
and a value of the procedure’s type parameter. A whole signature
can declare its own parameter with `signature Echo<T>(x:T):T`.
A parameter scopes the annotations written in its own declaration.
Stored fields, variant payloads, alias targets and roles of other
procedures retain their declared types. For example, given `type T = u16`
and `record Row<X> low:T high:X`, `fn f<T:integer>(row:Row<T>)`
sees a `u16` at `row.low` and its own parameter at `row.high`.
Borrowing or opening the row preserves that distinction. A generic
call, indexed edit, window or copy through an alias uses the record
or integer domain named in the alias. For example, if a field has
type `Line` and `type Line = Pixel[2]`, `edit xs[i].line[..]` lends the
declared pixels even inside a procedure with a type parameter named `Pixel`.
[Window and borrow cases](../../core/tests/integration/source_forms/logical_calls/windows.py)
In a host path such as `table.rows[i].value`, each intermediate record keeps
its declared host type and the accessor belongs to that record.
These rules also apply when a closure borrows a private signature
inside an imported family. When a closure or an interface method borrows
a generic signature, the enclosing declaration must supply every type
parameter and bound. An interface supplies `Self` and its associated
types. For example, a method can borrow
`signature Read<Self>(self:&Self) -> value:word`.
[Binding rules](../../proofs/lean/ViveProofs/Parser/Headers/Signature.lean)

Each slot type and loan root must be well formed at the declaration,
including annotations in the `ok(...)` and `err(...)` masks.
Only a nonempty input group with no following clause or parameter
bounds can be spliced. Declare any bounds on the consuming procedure.
Write `..q.Read` to splice its inputs or `..left:q.Read` to prefix their
names with `left.`. The import qualifier names the provider. Lenders
refer to the resulting input paths.
Group dependencies must be acyclic. A signature and a declaration family
with the same name can be selected or re-exported together. Each use picks
the appropriate definition. Source and archive consumers reuse the same
resolved contract. [Examples](../SYNTAX.md#share-a-signature-across-procedures)

To reuse a whole signature, write `fn echo:Echo => x` after
`signature Echo<T>(x:T):T`. The procedure inherits the parameter
and any bounds. A `cold` hint on either
declaration applies to the procedure. Importers see each public
procedure’s expanded contract.

A named signature supplies its parenthesized inputs. If it leaves an
exit unspecified, the procedure can supply it. After
`signature Input<T>(x:T)`, `fn get:Input:T` adds an anonymous
result and `fn get:Input -> item:T` names that result. After
`signature Slots(n y?:word)`, `proc pick:Slots ok(n,y) err(n)`
supplies both masks.

A whole signature retains the defining file’s masks and loans on its named
frame members. Given `frame Pair a:bytes b:bytes` and
`pub signature Pick(%Pair, side:word, out?:bytes@a|b) ok(=,out) err(=)`,
the provider can implement `pub proc pick:Pick`. A consumer can write
`proc relay:q.Pick` and `invoke q.pick(..)?`.
The result still borrows from `a` or `b` in that pair.

An exit mask can also declare the type of a hidden vacant slot. With
`frame Cache item:bytes saved:vacant`, the provider can publish
`pub signature Save(%Cache) ok(=,saved:bytes@item) err(=)`.
A consumer forwarding that signature returns the filled `saved` slot
on success. Consumers cannot name hidden members in their own bodies
or masks. A private name in a loan or mask must identify a single
hidden member among the defining file’s own groups in that signature.

The file defining a frame can pass its members to an imported
worker’s ordinary parameters, including edits and vacant results.
It can also supply individual places to a worker that uses the
caller’s frame. Suppose this file defines both `Rates` and
`Twin`. For an imported worker taking `%Twin`, you can write
`%Rates` explicitly if its places are compatible. A range `..`
covering the whole group still requires a bound `%Twin`.

At each position the requested and selected parameters MUST
agree on the field identity. To change the identity of the
place at that position, the original caller’s file MUST define
every frame involved. An implicit reference or view keeps its
lender’s field identity when the call is checked. Scalar and
indexed calls follow the same rule. Importing or reexporting a frame does not grant this
authority. An importer can copy an exposed word to a local
and pass that independent value.
[Source and archive examples](../../core/tests/integration/packages/import_templates.py)

An interface method resolves signatures and place defaults
in the same scope as a function. Its first expanded input must still
be `Self` or `&Self`. This lets several methods share the
receiver and the stores they edit.

In an input group, `..left:Point` splices a visible signature
`Point` under the qualifier `left`. A leading `..` always selects
a signature and requires the input-only form below. Its declared modes, types
and order are preserved. `left` names a group of places, so it
cannot be used as a single value or reused as an input or result
name. A qualified input like `left.x` can itself have fields.
A group qualifier can also name a type or callee. In
`Small(Small.max)`, the conversion uses type `Small` and its operand
selects the field `max` of input group `Small`.
Nested signature groups retain their full paths. Use those paths as
labels in a named suffix or after a range. Given `signature Point x y`
and `fn score ..left:Point ..right:Point => left.x +% right.y`,
`score(a, b, right.x: c, right.y: d)` supplies the four inputs in
order. A same-named group in the caller affects the operand expression
only. The label names the callee's member. Each component is a field
name and can use a contextual word such as `view`. After a source group,
`score(..first, ..second, right.x: c)` and
`score(..first, ..second, x: c)` both replace the first member of
the second group. In `score(..first ..second right.x: c)`,
the second `..` is separate from `first` and attached to `second`,
so it starts another group.
After several source groups expand, the last
fixed group can be followed by ordinary positional operands and
an ordered named suffix. Labels immediately after the group
override its members first. For a later input with the same short
name, supply its value positionally. Any omitted trailing input
or record field must have a declared default. A same-named local
does not replace that default.

A complete frame call expands each input group at its declared width,
even when the call uses only one group. Given a logical procedure
`combine(..point:Point, delta=7) -> total ! code`, write
`if try invoke combine(..left, total: n, code: why)` to supply the two
members of `left`, use the declared default and name both destinations.
With `..left, .., total: n, code: why`, `delta` still defaults to 7.
Write `..left, delta: delta, total: n, code: why` to pass the caller’s
value instead. The callee’s entry and exit masks still apply.
[Qualified inputs](../../core/tests/integration/source_forms/frame_places.py)

In a borrow annotation,
a source name resolves within the nearest enclosing group that declares
it, then in procedure scope. If `..left:Row` and `..right:Row` each
include `cursor:Position@data`, each cursor belongs to its own group's
`data`. An output type can name one input explicitly, as in
`Position@left.data`.
A local function sees the signatures and type defaults visible at its
enclosing procedure's header. When there are no declared results,
`=> expr` supplies one anonymous result. If there is no default
place type, the [expression determines its type](#s-infer-004).
A local formal or group hides an enclosing
group of the same name throughout the local body. Other groups remain
available for capture. Each lender in an alternative or simultaneous
loan resolves within that scope. A result annotation alone does not
capture a place.
[Header rule](../../proofs/lean/ViveProofs/Parser/Headers/InputGroups.lean)

For a record, `name(..):Type` opens the direct fields of one live record input. The group `name(first second):Type` selects named direct fields in order, as `place name.first, name.second` at entry. Both forms accept the ordinary input modes, including `edit name(..):Type` and `edit name(first):Type`. The whole place, its permissions and its place on each exit are unchanged. A selection can use the named role type from `signature:` or a named `places` declaration. Given `signature: row:&Span`, write `row(low high)` to select those fields or `row(..)` to open the whole input. A type annotation overrides the named role. The selection keeps its meaning if a signature with the same name becomes visible. A vacant parameter or a result cannot open fields. Parameters, results, field aliases and named selections have priority over a header wildcard, regardless of input order. Use `name.field` for a field whose short name is already bound. Two wildcards that supply the same remaining name require an explicit selection. With `left(..):Span, right(low):Span`, `low` refers to `right.low`. Omit both openings to use `left.low` or `right.low` directly. Named selections and local `place` bindings must be fresh in their scope. [Checked live inputs and exits](../../proofs/lean/ViveProofs/Parser/Headers/Exits.lean)

In a local worker header, `row(width height)` opens the two named
fields of `row`. The same space in a body call such as
`pack(width height)` separates arguments.

In a parenthesized input list, `..Name` inserts the inputs of an earlier local signature or imported group. [Declaration families](#expand-declarations-at-compile-time) use the scope of the name’s author. A signature can include groups and add its own inputs and exits. Expansion happens once, at the declaration, so a group cannot refer to itself or to a later group. Each reference occupies a whole comma-separated group. The signature must have at least one input and no type parameters, placement hint, frame states, vacant places or exit clauses. Both `..Name` and `:Name` keep the types, edit permissions and field openings declared with the signature. An omitted type uses the defaults at that definition, even after dedenting or expanding the group inside another signature. Results appended by the caller and body locals use the caller’s defaults. Duplicate names are rejected. The caller ABI and both exits are those of the expanded declaration.

```vive
signature Sample(edit total:word, value:word)
signature Weighted(..Sample, weight:word)
fn add_sample(..Weighted)
  total += value * weight
```

A static loop can declare `signature Pair{i}(edit row{i}:mutbytes, size{i}:word)` for each index. A procedure can then take `..Pair0, ..Pair1` in order. [Input groups and both exits](../../core/tests/integration/source_forms/logical_calls/arguments.py) · [Substitution proof](../../proofs/lean/ViveProofs/Parser/Headers/InputGroups.lean)

A logical procedure or named signature can list its input groups directly after its name. In `fn grow edit cap val shift`, `cap` names the caller's edited place and `shift` names a detached value. In this direct form, `edit`, `take` and `val` can begin a new group without a comma. Write a comma before `view` when the previous group is unfinished, or quote it to name an input. A type annotation, field selection or named splice completes a group. For example, `fn inspect ..Bounds row(first last) limit` takes the inputs of `Bounds`, the record `row` whose fields it selects, and an ordinary `limit`. A comma can end a group explicitly, including when an ordinary input follows untyped edited names. Grouped names before a type annotation share that type. Procedures with empty frames can use `()`. The reader normalizes both header forms before expanding named inputs, so they share the same type defaults, ownership on both exits and caller ABI.

Both exits accept groups of names sharing a type. After `->`, an annotation
applies to every name in the group. After `!`, it applies to the last name
and all earlier names without a declared type. In
`-> low high:u8 count:word ! count tag code:u8`, `low`, `high`, `tag`
and `code` are bytes. Both exits use the same word `count`. An explicit
annotation on a shared place must match its type. Earlier names from
named place declarations also keep their type. With `places: word`,
use `! tag, code:u8` to give a fresh `tag` the module default.
For new source, separate an existing place from fresh results with a
comma. For example, `-> low high:u8, count:word ! count, tag code:u8`
keeps the word on both exits and groups only the two new refusal bytes.

Parenthesized inputs can omit the comma after a type, default, field
selection or signature splice. In `fn mix(x:u8 y:word=1 z:word=1)`, `x` is
a required byte and both words default to one. Use a comma to end a
group of untyped names or before a borrowed role such as `&row`.
Commas inside type arguments keep their usual meaning.

Direct and parenthesized lists accept a signed integer, a primitive
integer literal such as `word(255)`, or the `min` or `max` of a built-in
integer as a default. The literal MUST fit its written type before
an optional leading minus negates its value exactly. The resulting
integer MUST fit the destination. This also applies to a defaulted output suffix. For example, `cap:word=u8.max` defaults to
255. In `fn add x:word step:word=1 -> sum:word => x +% step`,
`=1` supplies the optional step and `=>` introduces the expression.
The first success group is required. Each later group can have its
own default. Once a success group has a default, every following
success group needs one. Use the same rule in a shared signature.
[Named result defaults](../../core/tests/integration/source_forms/logical_calls/declarations.py)

`places: word` supplies a default type for unannotated logical parameters, results and locals in the enclosing namespace or file. An explicit annotation takes precedence, followed by a named declaration, then the enclosing default. A named frame such as `proc seq_init(%Deque.empty) -> %Deque` uses the existing ordered fields and private names of the Core frame. Each omitted exit preserves the incoming frame state. In a call from a logical function, a whole frame occupies one argument. A vacant individual result before or after the frame can be a [fresh destination](../../core/tests/integration/source_forms/frame_places/inputs.py). Its type comes from the instantiated signature. A trailing `cold` before the opening parenthesis retains the worker placement hint.

In `places left right:word ready:bool`, the annotation closes the group of
names sharing its type. A comma between typed groups is optional.
Use `signature: row:&Row left right:word` for named types
that apply only to later procedure headers and named signatures in
the file. A local named `row` in another body keeps its own type.
In an `= core` body or an `implements f in x result?` body,
`signature:` and `places:` can name instructions. These labels leave
the defaults for later declarations and templates unchanged, even
when the `fn` header spans several lines. An explicit annotation wins. Within one group, each name may be declared once
across `signature:` and named `places` declarations.

`signature edit:` declares named types with an input mode.
For example, after `signature edit: dst scratch:mutbytes`,
a bare `dst` or `scratch` in a later input list means an editable
mutable byte view. Each opened role follows the same rule.
An explicit mode or type supplies the parameter's own mode.
Output names follow the ordinary named type rules, and a local
uses its own body scope. The exported signature records each
effective mode. An invocation supplies the same permission as
if the header had spelled out `edit`. [Default declarations](../../proofs/lean/ViveProofs/Parser/Headers/Defaults.lean) · [Executable cases](../../core/tests/integration/source_forms/logical_calls/declarations.py)

In an input list, `&name` borrows the value type declared for `name`
by a named `places` or `signature` declaration. The parameter has
type `&T` for the declared type `T`, and inherits its field
selection. It lends those fields for reading. The marker consumes
one name, so in `&left right` the input `right` follows its own
declaration. A missing named type is diagnosed at `name`. The
[parser relation](../../proofs/lean/ViveProofs/Parser/Headers/Parameters.lean)
records the type, selection and permission.

A live input may select a nested or indexed [place](#forward-named-places-and-select-continuations).
For example, `edit records[i].count:Rows` binds `count` and
`edit records[i](count kind):Rows` binds two fields. The argument
and its type describe the whole root `records`. Each index is a literal
or a place available at entry. Its value is captured once. The
projection checks the current row on each use, so an unused opening
does not require the row to be present.

An unannotated live input inherits the selection declared in
`signature:` or `signature edit:`. A worker binds each inherited
field at the input, including a single field selected by a path such
as `reading.left`. A new selection replaces that
default. A written type suppresses the inherited selection. An
explicit mode changes the permission. An output or a vacant parameter
inherits only the type. All names obey the usual scope and loan rules.
A local worker in a statement fragment MUST use the inferred types,
modes and openings in scope where the fragment declares the worker.
Imports and reexports preserve this scope. A missing type is an error
even if the caller has a setting for the same name. A type argument
can supply a complete annotation. A selected signature keeps its own
declared roles.

A borrowed input or field opening closes its group. In
`fn(owner(size) tag:u8):word`, `owner` uses its declared type and
the annotation applies only to `tag`. In
`fn(rows[which](size),which:word):word`, `which` is a worker input.
A generated worker MUST resolve its input types, defaults and
openings under the same rules as an ordinary worker. An inactive
static arm contributes no worker.

See the [selection grammar](../../proofs/lean/ViveProofs/Parser/Headers/Selection.lean).

A module can declare common parameter and result types with `places src:bytes, at count:word`. A later signature can use `src`, `at`, or `count` with its declared type. An explicit annotation in the signature takes precedence. A place declaration introduces no value and allocates no storage. Modes and refusal outputs belong to each procedure. Generic type names are resolved in the scope of the procedure that uses them. Imported procedures expose their fully resolved signatures.

For a generic call with one success result used as an argument, a known parameter type of the enclosing call can fill in missing type arguments. For example, if `visit` expects a `view<Row>`, `visit(byte_view(data))` infers `Row`. An unbound parameter of the enclosing call supplies no type. If the result type remains undetermined, give the inner call an explicit type argument or bind it to a typed place.

A generic result keeps the type arguments fixed by its declaration. With `type Same<T> = T`, a `Same<T>` result leaves `T` open. If `make<T>(x:T)` returns `Pair<u16,T>` and `read` returns the first field, `read(make(1))` supplies a `u16` operand even while the other field needs a type. The first field supplies the same width through a shared loan. [Call example](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A result such as `rows:view<T>@data` ties the returned view to the actual input. An expression call can bind it directly, even when a type alias names the view. A caller that returns the view must still declare a compatible origin. [Typed view example](../../core/tests/integration/object_views/README.md)

Ordinary concrete scalar inputs of a logical `fn` MUST satisfy the checked
readonly effect contract. Explicit physical operations and calls obey the same
`edit` requirement as expression assignment, including effects before ordinary
refusal. Self-writes and mutation followed by restoration require `edit` under
the existing conservative certificate. Unknown or unproved effects do not gain
readonly permission. A `val` input retains its independent local-copy rule.
A physical `proc` requests the same check with `read` in a typed input group.
When a method promises a read, each implementation must declare that
position readonly and pass the check after substitution. An ordinary
scalar can pass through a generic helper to `read x:T` while the
method receiver remains open.
An explicit `edit` binds a retained input for in-place updates. Unmarked
physical places keep their existing write-back rules.

Each source slot records its access mode. Core numbers readonly requests
after expanding the frame. Requests MUST NOT count as evidence. Concrete
generic instances, including programs without a method table, and imported
worker permissions use the checked scalar-effect boundary. Rebuild compiled
images without source slot modes. Logical writers must declare `edit`.
The physical argument layout stays the same.
[Independent effect controls](../tests/readonly-effects/CONTRACT.md)

### Share input declarations

A private helper and a public entry use the same rules for input types. Group names before a type, give a group a lexical default with `places`, or reuse a `signature`. A call checks the resulting contract.

<!-- vive:check -->
```vive
signature edit: total:word

fn accumulate(n:word, total)
  total += n

pub fn from_seed(n:word):word
  total := 10
  accumulate(n, edit total)
  return total
```

Here `total` in the helper inherits `edit total:word`. In the caller, `total := 10` initializes a local. Calling `from_seed(3)` returns 13. A shared header can also declare both exits. The [EBML reader](../../core/spec/examples/private-call-graph.vive) passes two edited words through three helpers. Its callers observe the last marker and width even when the reader refuses.

### Resolve names and bind foreign procedures

Workers synthesized for ambient operators, closures, place updates,
tasks and open dispatch are private to the lowering that issues them.
An authored call cannot select an implicit worker by its generated name.
The same spelling remains available for an explicit declaration.
Generated closure and editor result types belong to the defining module.
Two imported files named `ops.vive` may each define a function with
the same name and its own local workers.

An import names a module or a quoted relative `.vive` file. Separate
imports with commas. `as` gives a file-local qualifier. Without it,
the qualifier is the last module component or the filename stem.
For example, `import util.steps, "other steps.vive" as other` binds
`steps.next` and `other.next` if each provider exports `next`.
A qualifier cannot designate different providers in one file.
A standalone type error can distinguish `steps.Cell` from `other.Cell`
using the qualifiers in the file where the error occurs. If a type
alias hides two distinct declarations with the same name, the
diagnostic identifies their defining files.

List exact selections in parentheses to bind short names. Backticks can
enclose a qualifier, an exported name or its local alias. For example,
``import rates (`unit-cost` as price)`` binds the same target as
`` rates.`unit-cost` ``. Quoting preserves visibility and all alias rules.
A selection can span several lines between the parentheses. Outside
them a newline ends the import, even after a comma.
`import util.steps as s (Cell, next as advance)` binds `s.Cell`,
`s.next`, `Cell` and `advance`. A missing, private or duplicate
selection is an error even if the name is unused. A selection cannot
shadow a local declaration or a built-in numeric conversion. Type
selections also reserve built-in type names such as `owner`. A `bytefields`
layout, code family or table can share a built-in type's spelling. For
example, after `import wire (Header as owner)`, `owner.extent` gives the
layout's size and `&owner` borrows a byte owner. A file or package
qualifier cannot make an invalid declaration name legal. Adding an
unselected export such as `min` leaves a call to the builtin unchanged.

A selected code family can share a local name with a type, layout or
frame. Either declaration can be the import. One side must supply only
the family and its columns, the other only the type, layout or frame.
Each declaration keeps its own visibility.
For example, after `import palette (Color)` and `type Color = u8`,
`c:Color` uses one byte and `Color::Blue` reads the imported integer.
A column declared `u8<Color>` resolves its labels in that family.
[Source and packed examples](../../core/tests/integration/packages/import_types.py)

A module cannot export a value type and a separate procedure or interface
under the same name. An inline `dynamic` declaration names its receiver
and method group together. Choose an import qualifier distinct from the
file's declared or imported value types and interfaces. This keeps
[`Counter(n)`](../../core/tests/integration/packages/import_methods.py) and
[`Event.Data(x)`](../../core/tests/integration/packages/import_types.py)
bound to the same conversion or constructor as a module adds exports.

`pub import util.steps (Cell as Item, next)` also publishes `Item`
and `next`. The list is required. The two names retain their defining
identities, permissions and contracts. Resolving a re-export must end
at a declaration. Local qualifiers and unselected exports stay local.
Loading a transitive dependency brings none of its names into scope
without an import or re-export.

In a standalone file, `import std.foo` selects the bundled module.
A quoted path such as `"std/foo.vive"` always selects a local file.
It uses text literal escapes, so `"caf\u{e9}.vive"` and `"café.vive"`
select the same file. Supply an ASCII qualifier such as `as cafe`.
In [`import "firm<%3C>.vive" as firm (Both)`](../../core/tests/integration/typed_modules/check.py),
`<%3C>` is part of the filename even when `Both` calls a private generic worker.
The protocol imports `std.channel`, `std.publication` and
`std.transaction` apply to the file that uses their instructions.
[Resolution rules](../../core/spec/SPEC.md#importing-files-modules-and-procedures) ·
[Typed import examples](../../core/tests/integration/typed_modules/check.py)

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
to call the selected worker.

When a procedure parameter or a sibling procedure has the same name as
a visible numeric table, `rate[i]` indexes the table and takes the error
exit for an out-of-range index. A call such as `rate(edit amount)`
selects the procedure.

An import selection applies to type constructors, code families, named
tables and procedures throughout the file. A type parameter shadows the
selected name inside its own declaration. With `<T:integer>` or
`<T:float>`, `T(n)` and `` `T`(n) `` both convert to `T`, even if
the file or active namespace has a worker named `T`. Use the qualified
worker name or `invoke T(n, result)?` for a worker with that frame.
A literal call in an imported fragment uses the fragment’s own bindings.
To convert to the caller’s `T`, [pass it to the fragment as a syntax input](../../core/tests/integration/source_forms/logical_calls/native_templates.py).
When a family writes its own type parameter, a supplied call target
with the same name MUST resolve in the caller’s scope. To use the
parameter, write the conversion in the family body.
An ordinary alias such as
`type Row = layout.Packet` retains the target's representation and methods.
A selected catalog name resolves its members, column values, patterns,
dimensions and static iterations in the defining catalog. A catalog's
private column types need not be selected by its clients.

`namespace lane` qualifies the logical procedures in its indented body. For example, `pub fn advance(x)` in this block publishes `lane_advance`. Nested names append to the enclosing prefix. An unnamed `namespace` retains the prefix. The body inherits the enclosing place types, arithmetic policy and code selections. Each file or group may declare one broad `places:` type and one `arithmetic` policy. A named `places` or `signature:` declaration may shadow an inherited name once, replacing its input permissions too. A header-only override leaves local place types unchanged. Dedenting restores the enclosing settings. A sibling cannot shadow an exact import selection or a qualified interface call, including in a packaged template. A [short call](../../core/tests/integration/source_forms/logical_calls/declarations.py) to `advance` can name `lane_advance` when the file declares it under `namespace lane`. Reopening that namespace in the same file preserves the abbreviation. A top-level declaration or import spelled `lane_advance` provides that full name. If a namespace sibling and an unselected file declaration both match `advance`, the short call is ambiguous. Call `lane_advance` in the namespace or `advance` outside it. The worker after `via` in an `extern … fn` follows the same lookup, including for a [sibling from the same instantiation](../../core/tests/integration/packages/interop_calls.py). Fully qualified names work across groups and files. Places, types, labels, record fields and an external provider's C symbol keep their declared names.

```vive
places: word
namespace lane
  places: u8
  arithmetic wrapping
  pub fn next(n) -> result => n + 1
pub fn next(n) -> result => n + 1
```

`lane_next(255)` yields zero. `next(255)` yields 256. Each import uses the defaults and prefixes of its defining file. [Nested and generated groups](../../core/tests/integration/source_forms/logical_calls/native_calls.py)

A file selects receiver methods independently of ordinary procedure names. For example, `methods lane_advance as advance, Reader.read` selects exactly those two procedures for `.advance(…)` and `.read(…)`. See [Methods and associated types](#methods-and-associated-types).

Mark a declaration template `pub family`, `pub fragment` or
`pub asm fragment` to publish its name. Each declaration generated
by a family has its own visibility.

A logical module binds a C provider with an ordinary logical signature. The binding is private by default. Prefix it with `pub extern c` to let direct importers call the bound procedure. For example, `extern c fn parse(job) -> width size ! failure = ff_parse` takes one live word and publishes width and size on success or failure on refusal when the module declares `places: word`. Use `proc` in place of `fn` to position a vacant argument among the live inputs. The ABI preserves that order. A failure-only result can use a named place type or the module default. The C provider must return normally. The optional `noescape`, `threadsafe`, `threadsafe noescape` and `transfer` contracts select the corresponding Core foreign calling convention. A host grants the declaring module authority to use these symbols. Direct calls and provider aliases use the same argument order and success and refusal places as the Core declaration.

In `extern c fn add(x:word step:word=1):word = add_step`, the outer
`=` binds the C symbol. A logical call `add(x)` supplies one for
`step`. The C function still receives both inputs and the result pointer.
See the [typed provider example](../../core/tests/integration/object_providers/README.md).

To call a function or macro in a granted header, put its
[return convention](../../core/design/packages.md#call-a-function-or-macro-from-an-existing-c-header)
after the symbol and before any effect clause. For example,
`extern c noescape fn locate(data:bytes) -> key:word = key_at(const char*) nonnull`
passes a pointer and a byte count. A null result refuses.
Write hints in C argument order. Use `_` or omit trailing hints
to pass the corresponding inputs unchanged. A byte view with
`len:T*` passes its address and a pointer to a count initialized
to its length. Writing that count does not resize the view.

After a single C name, `thread_local` or `global` selects a generated
word initialized to zero. With no inputs, read it. With one word input,
replace it and return its previous value. These declarations take no hints
and require the same native grant as a call. See the
[cell scope and ordering](../../core/design/packages.md#share-a-word-between-native-workers).

Use `.member(const Type*)` or `.member(Type*)` to read one field of a
header-defined record. The sole input must be a word retained on both exits
under `noescape`. A null receiver refuses, even for a `nullable` result.
For a scalar member use `value`. For a pointer use `nonnull` or `nullable`.

With no inputs, `const NAME` reads a scalar or pointer by name and
`address NAME` takes its address. `defined NAME value` reports macro presence
as a boolean or word. `sizeof(Type) value` and `alignof(Type) value` return
the size and alignment in bytes as words. Each form accepts a single C
identifier and publishes one fresh result
on success. Native emission requires a grant for the declaring module.
The host must supply the matching C declarations and keep referenced objects
live. [Header reads](../../core/design/packages.md#read-a-member-or-constant-from-a-c-header)

`out:T*` passes a pointer to a fresh native scalar. It takes no
input. `inout:T*` initializes the scalar with the next value
input. Both return fresh results. For a pointer-valued result
use `T**` or `const T**` after the hint. The corresponding
Vive value is a word, which can be zero.

For an output object with a pointer member, `out:Type*.field` passes
the address of a fresh `Type` and publishes `field` as a word on success.
The provider header declares the complete type. For example,
`key_info(const Key*, out:Match*.key) nonzero` returns the selected key
when the lookup succeeds.

After any direct C result, list the values from `out:`, `inout:`
and `len:` in their order in the C call. They are published only on
success. The provider must initialize each fresh output on success
and cannot retain the address of a temporary. With `nonzero`,
any nonzero return means success. With `zero`, only zero does.

With `value`, a scalar or public C product crosses by value. The product
uses its generated C type in parameters and results. A native
`float` or `double` uses `f32` or `f64`. A returned address is a word
whose lifetime the host must honor. See the [Core rules](../../core/spec/SPEC.md#native-return-conventions)
for the allowed input, result and refusal shapes.

A stateless callback getter has one fresh word result and the form
`extern c noescape fn action() -> ptr:word = callback(Key*) void via advance`.
It returns the address of a private `void (*)(Key *)` entry. Each invocation
passes the pointer as a word to `advance` and discards its checked status.
For a C call taking a callback address, `fn:Action` casts the word
argument to the header's `Action` function pointer typedef.
[Callback lifetime and grants](../../core/design/packages.md#give-c-a-stateless-callback)

To call a C function supplied by the host, write `*fp` in place of
the symbol and name `fp:word` as the first input. A zero address
refuses without invoking the function. Hints apply to the other live
inputs. Use `value` for a scalar or public C product result. `value(size_t)`
names an explicit C scalar type. Pointer modes require the exact pointer type, for
example `nullable(const void*)`. Status modes use C `int`.
The [native call example](../../core/design/packages.md#call-a-c-function-supplied-at-runtime)
explains the declaring-module grant, signature and lifetime obligations.

With `noescape`, `&T` and `edit item:T` can pass the address of
a native object. Shared references require a const pointer cast.
For a named or addressed function, `data:char*` passes a byte view
without its length. Use `data:const char*` for read-only bytes.
`end(view)` succeeds only if the returned pointer equals the original
end of the named byte view. Refusal leaves earlier writes in place.
[Exact-length writer](../../core/design/packages.md#pass-a-byte-address-without-its-count)

### Pass arguments and receive results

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
`return pair(x)` forwards the results to the caller's declared
destinations in that order. A generic call infers temporary storage
types by matching the formals to known argument and destination
types. A concrete type argument supplies missing type information.

An enclosing generic call can specialize the input type of a nested
call, constructor, integer literal or integer conditional expression.
It uses the declared types of sibling places, including later arguments,
and known success destinations. The ordinary type of a computed
argument can determine the shared type parameter for a bare numeric
literal or a `.(...)` constructor. A bracket list containing only
these forms or nested lists of them can use that same context.
When only integer literal expressions determine a shared type, it
defaults to `i64` if any contains a negative literal and to `word`
otherwise. A shift count or the condition of a choice does not affect
that default. Rows and nested generic calls can inherit a peer's type.
For a nested call, only inputs whose types share an open parameter
with the result can constrain that parameter. Resolve transparent aliases,
expand input groups and apply named overrides before identifying those
inputs. A replaced group member contributes no type information.
Multiple fields supplied by one range contribute separately.

An integer constructor, including one with an inferred target, supplies the width of
arithmetic involving generic calls on literals when neither a typed
operand nor a matched type argument fixes it. With
`fn id<T>(x:T):T => x`, `u8(id(255) +% 1)` yields zero.
`u8(id<word>(255) +% 1)` checks the completed sum and refuses.
A receiving interval without a bit width cannot supply a wrapping
width. [Checked fields](../../core/tests/integration/source_forms/logical_calls/constructors.py)

In an ordinary generic function, a parameter can be the complete type
of one or more read or value inputs, including through transparent aliases.
If these are its only uses among the inputs, typed integer arguments
select a supplied type that can receive every typed argument by identity
or lossless widening. The selection respects nominal identity and
signedness. It constrains literal expressions before the destination.
For `fn first<T>(a b:T):T => a` and `p:bool`, the destination in
`v:u8 := first(.(x),p)` supplies the numeric type requested by `.(x)`.
The call uses `first<u8>` and promotes `p` to 0 or 1. Without that
destination, write `first(u8(x),p)`. Two Boolean inputs still select
`first<bool>` when their result goes to a byte.
If types conflict, the diagnostic uses names visible in the caller,
as in [`Count` and `Other`](../tests/inference/package-numeric-schemes/controls/mixed-nominals.vive).
An explicit type argument fixes the specialization.
Match the resolved types of inputs and results in declaration order,
including typed vacant slots of a complete call. Widening a result
preserves the worker's type.

A byte-view operand resolves its packet in the declaring scope.
Specialization leaves a built-in byte format unchanged. For example,
in `fn lend<u16le>(x:u16le, data:bytes<u16le>) -> part:bytes<u16le>@data`,
`lend<u8>` gives `x` type `u8`. Both views still read two-byte
little-endian elements.

Expand transparent aliases before matching a field, element or loan.
For example, `type Flip<A,B> = Row<B,A>` makes a `Row<u16,u8>`
supply `A = u8` and `B = u16` to a `Flip<A,B>` input.
A nominal type supplies its arguments even if they occupy no storage.

```vive
record Ticket<I> amount:word derive copy forget
type Price<I> = Ticket<I>
fn step<I:integer>(ticket:Price<I>, n:I):word => word(n +% 1)
pub fn example():word => step(Ticket<u8>(1),255)
```

Here `Ticket<u8>` supplies `I = u8`, so the addition wraps to zero.
If only the operation needs a type, give it an explicit type argument
and keep the input untagged.
[Transparent aliases](#transparent-type-aliases)

A fresh copy keeps the type arguments of its source or referent.
A take, a loan, an edit and a cut keep the arguments of the stored
element. Opening a compaction cursor or reserving a destination
slot also preserves them. A scalar input can read the loan from
`compact.last(cur)` just as it reads a named loan. Core checks
the same storage and permissions.

An inferred constructor uses typed fields first. Match remaining
parameters in declaration order, then apply literal defaults.
A computed field or element supplies its type just as a named place does.
A selected record keeps the types that its producer assigned to
literal fields. Those types can fix the fields of another input.
A method’s receiver is its first input. Looking up a type does not
evaluate the producer or the index. The nested result and its worker
use the same integer widening. An unrelated parameter can stay open
while the selected field supplies a type. A destination for a generic
result can fill arguments still open after matching its typed inputs.
For example, given `fn unwrap<T>(x:Frame<T>):T => x.value` and
`n:u16`, `z:Pair<u8,u16> := unwrap(Frame(Pair(255 +% 1,n)))`
wraps the sum to zero. The destination supplies the first width.
The typed second field keeps its own width. A destination alias
supplies the arguments of its expansion. For a result `Frame<T>`, a
`Frame<Pair<u8,u16>>` destination can fill missing arguments of `T`.
For a shared input `&T`, a stored value supplies its type as a peer.
A fresh scalar, record or fixed array follows the rules for `T`. The call
borrows the completed value.
For example, suppose `lent<A,B>` takes `&Trio<A,A,B>` and returns
the third field. In `[lent(.(x,x,.(x))), lent(.(x,x,u8(249)))]`,
the shared input supplies the record family and the second result
fixes the first conversion at `u8`. Passing each record through a
generic identity function preserves that inference.
When a slice or view borrows a returned array, it can supply a missing
element type. The producer fixes the array length.
With `fn size<I:integer>(xs:view<I>,hint:I):word => xs.len`,
`size(if p then [1] else [2,3],u8(0))` borrows bytes in either arm.
It returns `1` when `p` is true and `2` otherwise.
With `u16(0)` as the peer, each list keeps its length and supplies 16-bit elements.

Each nested call selects its worker from its own inputs. Its
receiving type can supply a constructor name and fill missing type
arguments. Given `fn gate<T>(x:T):T => x` and `n:u8`,
`z:Pair<u8,u16> := gate(.(n,1))` selects `gate<Pair<u8,u16>>`.
A `Pair<u16,u16>` destination would conflict with that result.
To select the wider worker, write `gate<Pair<u16,u16>>(.(n,1))`.
The same rule holds for `gate(Pair(n,1))` in an array, a choice or
an argument to another call.

For `fn first<A,B>(row:Row<A,B>):A => row.amount`,
`amount:word := if flag then first(Row(.(x),2)) else 0` supplies
the missing `A` through the selected result. If `x:i8` is negative,
the conversion to `word` fails only when `flag` is true.
In `if flag then first(Row(.(x),u16(7))) ^ flag else u8(3)`,
the other arm supplies `u8` for `A` and the XOR. The tag sets only `B`.

A numeric operand or receiving slot can supply a missing worker
result type in a calculation. Given `fn pick<T>(x:u8):T`,
`v:u16 := 1 +% pick(u8(n))` selects `pick<u16>`. Writing `pick(.(n))`
checks the same conversion to `u8` and keeps the same worker.
An integer calculation supplies its ordinary default width when no
other width is given. For `p:bool`, both `p ^ pick(u8(n))` and
`pick(.(n)) ^ p` select `pick<word>`. The same default applies to
the complement in `(~pick(u8(n))) in 0..=7`. It cannot supply a
missing numeric conversion target. Comparing two open workers still
requires an operand type.

A predicate cannot satisfy an `integer` constraint on a worker result.
In a choice with a Boolean peer, an integer destination can supply
the missing width. With `fn amount<I:integer>():I`,
`v:u8 := if p then true else amount()` selects `amount<u8>`.

A literal supplies a default only for the parameter it initializes.
Given `fn emit<U,I:integer>(flag:U):I => 1`, the argument in
`emit(7)` supplies `U`. The array `[emit(7),u8(255)]` has `u8`
elements and `[emit(7),255]` has `word` elements. For
`[emit(7),emit(7)]`, declare the element type or supply the type
arguments of a call. In `[emit(false) +% 0,u8(255)]`, the Boolean
sets `U` and the second element supplies `u8` for `I` and the sum.
In `(if flag then first(Row(emit(false),u16(7))) else 1) +% u8(255)`,
the tag fixes `B` and `false` fixes `U`. The byte operand sets `A`
and `I`, so the sum wraps to zero on either arm.

The receiving type identifies a variant case such as `.Some(...)` or
a record written as `.(...)`, even through a generic call. Match
its fields as for the qualified case or named record. When a
parameter is shared by two aggregates, a known peer gives earlier
literal fields their types. For example, `keep(Row(0,x),id(b))`
with `x:u8` and `b:Row<u32,u8>` infers
`Row<u32,u8>` for `keep<T>(a b:T):T`.
A named constructor can supply the family while typed fields of a
contextual peer supply the arguments. Match both fresh inputs even
when every field of the named input already has a type. For example,
`keep(Box(255),.(u8(1)))` selects `Box<u8>`. Use
`keep<Box<word>>(Box(255),.(u8(1)))` to select word storage.
With `type Echo<A> = A`, `a:T` and `b:Echo<T>` share the same
parameter. A shared reference to an aggregate can supply the
referent’s arguments. A parameter for a whole aggregate needs its
complete type after alias expansion.
A field or cell selection reads the storage of its producer. To give
a list a specific element type before indexing it, declare the array
first or supply the type on a named constructor such as `Box<word>(1)`.
For `y:u16`, `word(y +% y)` keeps the addition at 16 bits and gives
the field word storage.
A named constructor in either arm can identify the family of a fresh
choice. With `record Byte n:u8`, `if flag then .(7) else Byte(0)`
selects a `Byte`. When the arms share a record or variant family, each can
supply typed fields before either defaults its literals. This applies
inside nested field choices and array elements too. With `x:u8`
and `y:u16`, `if flag then .(0,y) else Row(x,0)` selects
`Row<u8,u16>`. For a record `Pair<A,B>` with fields of types
`A` and `B`, let `x:u8`. Then `if flag then Pair(255 +% 1,3) else Pair(x,4)`
selects `Pair<u8,word>`. The first sum wraps to zero while the second
field defaults to a word. `[Pair(255 +% 1,3), .(x,4)]` selects the
same element type in either order. An array like `[.(7)]` needs an
expected element type. When both constructors supply an integer type
for a field, the narrower one can widen as in a scalar choice.
An unsigned catalog column supplies a `word`. With `y:word`,
`if flag then Pair(x +% 1,3) else Pair(y,4)` selects
`Pair<word,word>`. At `x = 255`, the byte addition wraps to zero
before widening. Only the selected arm runs. If a case has no field
for a parameter, the other arm or the receiving type can supply it.

The same field matching applies to fresh variant cases, array elements
and inputs sharing a generic parameter. With
`variant Sample<T> = Low item:T | High item:T derive copy forget`, the array
`[Sample.Low(x +% 1), .High(y)]` has type `Sample<word>[2]`.
If a worker or a record field expects `Pair<I,I>`, both fields of
`Pair(x +% 1,y)` supply types for `I`. The byte sum wraps before it
widens to a word. The same rule applies across separate inputs and
inside each arm of a choice. For `r:Pair<I,J>, n:I`,
the fresh first field and `n` supply types for `I` in either input order.
A stored `Pair<u8,word>` cannot satisfy `Pair<I,I>`.
For `Pair([x +% 1],[y])`, `I` is `word[1]` and the byte sum still
wraps before widening. If `n:I` is already stored as `word[1]`,
`Pair([x],1)` can supply `r:Pair<I,J>` with a fresh `word[1]` field.
With inputs `r:Pair<I,J>, n:I[1]`, passing `Pair(flag,1)` and
`[word(1)]` selects `I = word`. The fresh field stores the Boolean
as zero or one. A caller that consumes a result of type `I` sees a
word even if it uses the result directly in another generic call.
A Boolean and an integer literal alone cannot supply a common type
for two call inputs sharing an inferred parameter.
For `fn left<T>(a b:T):T => a` and `p:bool`, `left(p,-1)` refuses.
Use `left(p,false)` for a Boolean call or `left<i64>(p,-1)` for a signed one.
[Boolean input examples](../../core/tests/integration/source_forms/logical_calls/scalars.py)

For `record Cell<A> value:A derive copy forget` and `x:u8`,
the elements of `[Cell(.(x,1)), .(Pair(65535 +% 1,1)), .(.(u16(511),1))]`
share `Cell<Pair<u16,word>>`. The first two elements identify the
record families. The third supplies the wider field, so the sum wraps
at 16 bits. Reordering these elements preserves their field types.
In a choice,
`(if flag then Cell(.(x)) else .(Cell(255 +% 1))).value.value`
is a byte. The first arm names the outer record, the second names the
inner record, and `x` sets the width of the sum. Either arm can
supply a wider field even when the record names alternate between
arms at successive levels.
[Computed aggregate inputs](../../core/tests/integration/source_forms/logical_calls/constructors.py)

Each arm of a scalar choice computes with its own input types.
The operands and result of `sqrt` or `fma` share one precision.
Only the data operand of a shift determines the result type.
Membership tests and other predicates produce `bool`. When all typed
inputs for an inferred type parameter are Boolean, they select `bool`
before any result conversion.
For `fn fee<T>(x:T):T` and a call `ready()` returning `bool`,
`word(fee(ready()))` selects `fee<bool>` and converts its result.
`fee(word(ready()))` selects `fee<word>`. Convert the input this way
if the parameter has an `integer` bound. A choice supplies one input.
`v := fee(if p then ready() else 1)` selects `fee<word>` because
the integer arm has no declared width. Given `fn waiting<T>():T`,
`(if p then waiting() else ready()) << 1` selects `waiting<bool>`
in either arm order. The shift uses the selected 0 or 1 as a number.

A fresh window borrows its parent’s element type. A byte selector
supplies its own layout, so `data.u16be.bytes` yields a raw `bytes`
view. A choice between two shared windows on `u16` arrays supplies
`T = u16` to a `row:T[]` input whether passed inline or bound first.
[Window choices](../../core/tests/integration/source_forms/logical_calls/scalars.py)

An implicit borrow supplies the same referent type as an explicit
borrow. With `fn id<T>(x:T):T => x` and
`fn read(k:word, v:&u8):&u8@v => &v`,
`read(k, if p then 255 else id(255) +% 1)` lends a temporary
holding 255 or 0. The open call and addition use byte precision.
Choosing between `read(k, 255)` and `read(k, id(255) +% 1)` keeps
the selected reference. A Boolean choice can initialize a fresh word
with 0 or 1.

A field, element or loan can fix the storage of an integer parameter.
A narrower value input can widen to that type in either declaration
order. For `fn next<I:integer>(n:I, tag:&I):I => n +% 1`,
bind `k:word := 1` and `n:u16 := 65535`. Both `next(n, k)` and
`[next(n, id(k)), u16(1)][0]` yield 65536.

Lending a computed scalar supplies the same type as lending
a local. Given `type Loan<T> = &T` and
`fn bump<I:integer>(tag:Loan<I>, n:I):I => n +% 1`,
bind `x:u8 := 1`. Then `[bump(id(x), 255), u16(1)][0]`
yields zero. The addition wraps at eight bits before the result widens.

An open numeric call can take the fixed integer width or floating
precision of the temporary lent to the next call. With
`fn sample<I:integer>(v:&I):I => v`,
`n:u8 := sample(sample(255 +% 1))` yields 0. In checked arithmetic,
`w:word := sample(sample(-1))` refuses when the signed result must
convert to a word. [Scalar arguments](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A Boolean can share a bare generic read or value parameter with a
structural integer that admits both 0 and 1. The same rule applies
to inferred fields and array elements. Given
`fn first<T>(a b:T):T => a`, `first(true, u8(7))` yields `u8(1)`.
The typed integer supplies the width. `first(true, 7)` is invalid because
`7` cannot initialize a `bool`. Write `first<word>(true, 7)` to select `word`.
With `p q:bool`, `v:word := first(!p, !q)` selects `first<bool>`
and converts its result to a word.
With `p:bool`, `first(p +% 1, p)` and `first(255 +% 1, p)`
select `word`. With an identity function `id<T>`, `first(~id(1), p)`
and `first(id(255) +% id(1), p)` also select `word`.
A fresh field or array element keeps that width, as in
`first([if p then 255 +% 1 else p][0], p)`.
The choice can also return the array, as in
`first((if p then [p] else [255 +% 1])[0], p)`.
The calculation needs an integer width. Without a typed
integer peer, it uses the ordinary literal default. This default cannot
supply the type of an anonymous conversion in `first(p +% 1, .(7))`.
Use an explicit conversion for a nominal domain or a range that
excludes either Boolean value.

For `fn sum<T:integer>(a b:T):T => a +% b`,
`word(sum(u8(255), 1))` returns 0.
`sum(u8(255), u16(1))` and `sum<word>(u8(255), 1)` return 256.
For `fn byte(n:u8):u8 => n` and `fn buy<T:integer>(x:T):word => word(x)`,
the parameter of `byte` supplies the target of `.(n)`. The length in
`buy(byte(.(n)) +% "A".len)` widens the sum to `word` and selects
`buy<word>`. Converting the length with `u8("A".len)` selects
`buy<u8>`. Both selections are the same with `u8(n)` in place of `.(n)`.
[Integer call examples](../../core/tests/integration/source_forms/logical_calls/scalars.py) · [Uniqueness of a common integer type](../../proofs/lean/ViveProofs/Arithmetic/Widening.lean)

For other bare parameters shared by the result and its inputs, declared
places take priority over computed inputs. Peers at the chosen priority
must agree on the type.
With `fn first<T>(a b:T) -> value:T => a`,
`item := first(9, u16(n))` infers `u16`, and
`first(1.5, f32(2))` infers `f32`. The same rule applies to
named inputs and transparent aliases. A type parameter's name cannot
select a type in the caller. For `fn bump<Tag:integer>(x:Tag):word => word(x +% 1)`,
`bump(u8(255))` returns 0 even if the caller defines `type Tag = u32`.
[Argument type rule](../../proofs/lean/ViveProofs/Surface/ArgumentTypes.lean)
With `record Cell repr C value:word derive copy forget`,
`first(.(9), Cell(n))` infers `Cell`. A conditional evaluates only
the selected arm. In a runtime expression, integer literals in both
arms must fit the receiving domain. A static integer choice uses both
arms to infer its type and checks literal bounds only on the selected path.
Reading a type does not evaluate an index, acquire a loan
or transfer a value. Inputs still evaluate in source order. The checker
verifies the complete call with the actual types and modes.

The same specialization determines the result type in an arithmetic
expression. With `fn second<T>(a b:T) -> value:T => b` and
`item:u16`, `v := second(9, item) +% 1` binds a `u16`. If
`item` is 65,534, `v` is 65,535 and `v +% 1` is zero. Declaring
`v:word := second(9, item) +% 1` widens the result of the
`u16` addition. Then `v +% 1` yields 65,536.
[Width and wrapping example](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A consuming input can take a computed value. For example, `xs[i]`
reads a copy under the ordinary indexed access rules and transfers
that copy. It leaves `xs[i]` in place. Passing an existing local or
owned field still requires `move`.

A [call](../SYNTAX.md#read-both-exits-of-a-procedure) can put results
directly into distinct vacant places of the same types. These include
the caller’s outputs at entry, a local just declared and an inferred
binding. A consumed input returned on success, a type conversion
or a possible backedge still requires staging.
Both exits keep their declared ownership obligations.

Each value input is read at its position in the operand list. This holds
for result calls, call tests and `invoke` of a logical `fn`, including
inputs whose types are aliases or parameters. In
`combine(n, ready, bump(edit n ready))`, the first two arguments
retain their earlier values. The edits remain visible to the caller
on either exit of `combine`.

A value input can name a place also passed for edit. For
`fn step(previous:word, edit n:word):word`, `step(n, edit n)`
saves the value of `n` at the first operand. The same rule applies when
a lexical worker edits a captured place. In `first(n, move n)`,
the first input receives a saved value and the second takes the
original. A live loan of `n` prevents either edit or transfer.

In a result call to a physical `proc`, a bare operand supplies a value.
If the frame can overwrite or consume that input, taking the value from
an existing place requires copy permission. This rule applies to concrete
types and type parameters, with or without bounds. The caller releases
a private copy on any exit that leaves it live, keeping it while a
result borrows it.

To pass the original place, write `edit x` when both exits keep it live
or `move x` when either exit consumes it. Declare a read-only lender
as `read` in the physical frame to preserve its storage identity.
A complete physical `invoke` can pass the named places directly.

Suppose `proc swap<T>(a b:T, tag?:word)` exchanges its inputs. For
`x y:u32`, `tag := swap(x, edit y)` sets `y` to the old `x` and leaves `x`
alone. Use `tag := swap(edit x, edit y)` or `invoke swap(x, y, tag)?`
to exchange the original places. In either form, `u32(x)` supplies
a value at the operand's position even if `x` already has type `u32`
and the call infers its type arguments.
[Checked caller](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A record, variant or fixed array with copy and forget permission can
supply more than one read or value input. In
`values(r, r, r, revise(edit r))` with
`fn values(val before:Row, a b:Row, tick:word)`, all three inputs see
the row before the edit. Only `before` can change its private copy.
The same timing applies to a field such as `box.row` and to `..box`.
An edit or consuming input requires exclusive access to the original
place at entry.
[Field and forwarding example](../../core/tests/integration/source_forms/logical_calls/arguments.py)

Given `r:&Row`, `invoke inspect(r.item, out)?` can supply a field of
type `Item` to `view item:Item` or `val item:Item` when `Item` permits
copying and forgetting. A value parameter can edit its private copy.
Both forms leave the shared record intact on either exit.
A local function that captures a read-only `row` can also pass
`row.item` and lend its array in the same call, as in
[`lookup(row.item, row.item.names)`](../../core/tests/integration/source_forms/logical_calls/arguments.py).

In an expression call to a procedure that accepts `p:&Row`, passing a
copyable `box.row` lends a snapshot taken at that operand. Passing
`&box.row` lends the original field, so a later operand cannot edit
its parent while the loan is live. In a physical `invoke` frame,
the bare record path `box.row` in a reference position names the original storage.
[Field loans and snapshots](../../core/tests/integration/checked_optimizer/snapshots.vive)

A read can borrow the original value if it stays unchanged. If a later
operand can change the value, the caller saves it first. Editing a field
changes the value of its parent. A sibling field outside the edit
remains unchanged. The checker requires copy permission for the saved value, even
for a type parameter. If the value cannot be copied, the call is rejected.
To read the updated value, finish the edit in a separate statement first.

The caller releases a saved value on either exit unless a result
borrows it. In that case the copy stays live until scope exit.
A record can derive `copy` alone when its fields permit explicit
disposal. An explicit or stored loan keeps its referent. An array
supplied for a slice lends its storage. A transfer or edit uses the
original place.
[Copy and transfer examples](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A field borrow becomes live when its argument is evaluated, except when it [shares an indexed selection with an edit](#open-records-and-borrow-their-fields). In `inspect(&b.x, bump(edit b))`, the second argument cannot edit `b` or `b.x` while `&b.x` is live. An edit confined to a disjoint sibling `b.y` is permitted. A formal whose type aliases `&word` can likewise receive `&rows[i].x` in a call that edits `rows[i].y`. To read after a conflicting edit, perform the edit in a separate statement, retain its result and then call `inspect`. [Argument cases](../../core/tests/integration/source_forms/frame_places.py)

```vive
places: word
pub extern c fn select_vps job id -> present base layers = ff_hsei_select_vps
```

In an importing module, `present, first, last = select_vps(job, id)`
supplies the two live inputs and binds three results. Each fresh
destination gets the corresponding result type. A definition of
`select_vps` with the same logical signature accepts the same call.
Authorizing the foreign provider requires a grant for its declaring
module. [HEVC bindings](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/h26x/hevc_cbs_sei/state.vive)

Refusal selects the places listed after `!`. In
`-> stamp:u16 ! stamp code bit:u8`, `stamp` keeps its success type.
The trailing `:u8` supplies the type of both fresh outputs, even if
`places code:word` is in scope. To use that default, separate the
groups as `! stamp code, bit:u8`.

A taken input named on refusal remains at the supplied place. For a
single result in the same slot,
`return move msg` and `fail move msg` give the owner back without a
physical move. For example, `fn process(take msg:Packet) -> msg ! msg`
can edit `msg` and return it on either exit. The selected place must
still be live. When a fresh output is live on both
exits, the bound destination receives its refusal value before
propagation. For example, `first, second = pair(x)` publishes both
destinations on refusal if `pair` declares `-> low high ! low high`.
To name a refusal-only output or select both continuations explicitly,
use `invoke` with every frame operand.
[Output ordering, returned borrows and refusal](../../core/tests/integration/source_forms/logical_calls.vive)

Write `&T` to borrow a T for reading. The prefix covers the entire
type. For example, `&Pair<word,word>` borrows the pair and `&u8[4]`
borrows the array. A result `&T@source` borrows from the named input.
In an expression, `&place` borrows the place and `a & b` computes
bitwise AND.

A fixed array `T[n]` holds n elements. Each dimension wraps the type
to its left, so `u8[4][2]` is two arrays of four octets. A shared
slice `T[]` lends a sequence of elements. A dot qualifies a name.
For example, `schema.Row[]` borrows rows imported as `schema.Row`.
If the qualifier is `slice`, `slice.Row` names the imported type and
`slice.Row[]` borrows a sequence of those values. A result `T[]@source`
retains its origin. A shared reference or typed slice cannot itself
be the element of an array, reference or typed slice. An anchored
record can hold borrowed fields.

Use these annotations in aliases, signatures, locals, fields and
explicit type arguments. Core calls the three types `ref<T>`,
`array<T,n>` and `slice<T>`. For example, `sizeof<u8[4]>()` returns 4.
Counts in `T[n]` and `array<T,n>` use the same arithmetic in calls, aliases
and fields. In a private fragment, if `Lane` names a module catalog, the
capture `x:array<u8,Lane::First + 1>` uses that catalog.
A parenthesized count in a type argument can span lines in
an indented or `=>` body. A typed integer literal can supply the whole
count, with or without parentheses. If a family sets `width` to `u8(3)`,
`array<u8,width>` has three elements. The count
must be positive and fit the declared integer type.
A missing catalog or code is reported at its use in a field,
signature, alias or layout query. In `type Row = u8[1+Missing::*.len]`
the error identifies `Missing`. For `p.Color::Blue` it names the
whole selection and points to `p`. If the file imports a catalog such
as `Index` and its declaration fails to expand, a direct count
like `Index::*.len` leaves that declaration’s error intact.
In an imported template whose
catalog has no member `C`, the error in `Arg::B + K::C` points to
`K::C` in the template.
A zero divisor or an out-of-range typed literal,
such as `1/0` or `u8(256)`, gives an error showing the whole count.
If a sum also uses missing catalog lengths, the first missing length
in source order takes precedence. In `1/0+First.len+Second.len` it
is `First` when both names are unknown.
In `array<array<T,n>,prefix>`, the last argument marks the initialized
prefix of the array. It keeps this meaning even when the client or
template declares a type or type parameter named `prefix`.
Quoting an ordinary identifier preserves its lexical binding. Use
distinct names for the constructor and its count, as in
`sizeof<array<u8,width>>()`.
In ``if try type.size(m,u8[K.`len`]) then type.size(n,u8[1+2])``,
each query uses its own count. After `import metrics as type`, the value
expression ``type.size(3,xs[K.`len`])`` calls `metrics.size`. If a
local array shares the name `K`, this index uses the array’s length.
In `n = match key`, the same call can supply an arm’s value.
A statement arm such as `0 => type.size(n,array<u8,K::*.len>)` uses
the catalog count in the layout instruction.

In a layout query, a type argument MUST retain the binding of the
scope that supplied it, including across a static guard and a call
to a helper. Each invocation uses the operands from its active row.
For example, given `type T = u8[3]` and `type Cell = u8[7]`, both
`sizeof<T>()` and ``sizeof<`T`>()`` return 7 inside
`static for T in [Cell]`. Name the column `item` to keep access to
the declared `T` and its size of 3. A public signature or worker
exposes the layout used by its declared slots. Changing a size
calculation in its body can leave that interface unchanged.
[Layout queries and scope](../tests/component/test_modules.py)

With a two-member code family `Width`, `sizeof<u8[(Width::*.len+1)*2]>()`
returns 6. Spaces around operators and parentheses are optional.
Keep each identifier or integer in one token. `sizeof<u 8>()` cannot
select `u8`. Write `u8[12]` for twelve
octets or `u8[1 + 2]` for three. The value `[1 2]` contains two elements.
Counts can reference an imported code family. Given
`pub codes Width = First=3 Last=7` and a selection of `Width`,
`pub type Row = u8[(Width::*.len + Width::First) * 2]` declares 10 octets.

In an expression, write `<` immediately after a name to open type
arguments. The angles must balance and the closing angle must precede
`(` or `.`. Given `type Sample<T> = T`, `Sample<i8>.min` is −128
and `Sample<f32>.inf.bits` is `0x7f800000`.
In `row.first<u16[2],word>(n)`, `u16[2]` remains
a type even if a place has the same name as the element type.
Outside an array dimension, a primitive such as `word(3)` can supply
an endpoint in a complete nested `range<low,high>` with an optional
representation. Other calls in adjacent comparisons belong to their
own operands. A space before `<` always selects comparison. For example,
`choose(n < cells[0], n > (1))` passes two predicates.

A live input of type `&T` can receive a place holding `T`. Elaboration
creates a shared reference for the call. Passing an existing reference reuses
that reference. The checker tracks the resulting loan and its lifetime on
both exits. This lets a collection and an existing read borrow both use the
same length procedure.

### Forward named places and select continuations

In a logical procedure, `let ..result` introduces a vacant local per
field of the visible record type of `result`, in declaration order.
Each name obeys the same scope rules as an explicit `let`. The
compiler substitutes the actual type arguments. This declaration
reads no value and can precede construction of the record. Use
`pack result ..` once the fields are live.
A range in `pack` or `unpack` uses the visible place for each omitted
field. A static column shadows the same local name for the transfer.
The selected place may be a record field. In a generated declaration,
an enclosing argument can name an existing place when the procedure has
no matching local. If neither supplies a place, `unpack` introduces
the field under its own name.

`place` gives a lexical name to a typed place. `place lane = lane0`
binds the entire `lane0` under the name `lane`. `place cursor.pos`
binds `pos`, `place offset = cursor.pos` binds `offset`, and
`place cursor(..)` binds every direct field by its declared name.
`place seats(clock devices)` opens just `clock` and `devices`.
An indexed selection such as `place rows[i](low high)` names both
fields of the same selected row. An inferred local declaration can name
fields at the point of binding.
`span(low high) := decode(input)` initializes `span` and then introduces
`place span.low, span.high`. `span(..) := decode(input)` opens every direct
field. The initializer sees the enclosing scope. Each selected name refers
to the field of the resulting place, including when the place holds a loan.

Items separated by commas are introduced in order. A path starts at a typed
root and follows fields and subscripts. A local binding evaluates each
subscript expression once, from left to right, and captures the selected
position. A compound update such as `low += 1` reads and writes that
position even inside a fragment or a scope that reuses the index or
collection name. A packed write through `place packet = rows[i].data`
updates the bytes of that same row.
In a [complete frame call](../../core/tests/integration/source_forms/logical_calls/places.py) such as `invoke mark(edit packet[1..])?`,
the window ends at the length of the selected field even if an inner
scope gives `i` another value.
With `type LE16 = bytes<u16le>`, `place x = row.LE16[i + 1]`
selects cell `i + 1`. `place y = row.u16le[@2 * i + 1]` selects the
word at byte offset `2 * i + 1`. A procedure header takes an integer
literal or a named word for each subscript. In a worker inside a
fragment, `rows[which](size)` introduces the selected element's
`size`. A formal named `which` supplies the index even when the
caller has a local place with the same name. After `place pending = storage[0].mail[slot].preparing`,
assigning to `slot` or shadowing `storage` keeps `pending` attached to the
original owner's selected position. A duplicate name in the current scope is
an error.

Each use, including forwarding by `..`, reads, edits, transfers or borrows
the corresponding place under the ordinary rules for that operation. Bounds
and occupancy checks happen when the place is used. Moving a new collection
into the owner therefore makes the alias refer to the replacement at the
captured position. [Example with both exits](../../core/tests/integration/source_forms/live_fields.vive)

An explicit frame call can forward a contiguous run of same-named places. In `invoke send(header, .., written) ?`, the first and last operands are explicit. The caller supplies each intervening place under the corresponding formal name. Locals and scoped field bindings obey ordinary lexical lookup. `invoke send(..)?` forwards the entire named frame. A range covering a complete grouped formal such as `%State` MUST forward a bound frame of the same declaration. This also applies to a signature imported from a source or packed package. Count each member when locating the ends of the range. If explicit operands cover part of a group, the range supplies the remaining places by their individual names, subject to the same visibility and ownership rules. `edit.call` counts the selected resident first. `split.call` and `ranges.call` count both children. You can explicitly pass another bound frame with compatible slots, as in [`invoke seq_grow(%Vector)?`](../../core/std/sequence.vive). An empty argument list supplies no caller places, including on either arm of `invoke parallel`.

In an instruction body, a statement fragment MUST receive each named
caller place as a syntax input, including vacant slots with inferred
types and locals declared after `tabulate`. In `return {dst} Hit {src}`,
the case name `Hit` stays literal. Supply the destination and payload.
In `match call else arg with …`, the worker is named `else`. Supply
the input `arg` even when its name is quoted.
This rule also applies to each place in a call window.
A declaration may assemble a local place within its own emitted worker.
An expanded fragment must still receive the caller’s place explicitly.
A complete name assembled by the worker stays supplied when a syntax
input forwards it unchanged to another fragment.
Passing `buf` alone does not give a fragment access to the caller's
`off` in `{src}[off,1]`. A default is written in the fragment's
scope and obeys the same rule.

A statement fragment MUST receive the caller’s storage group explicitly. A literal `%State` or a `..` that would select the group cannot capture the caller’s fields. For example, `fragment Fill(place delta, syntax members)` can use `invoke assign(.., members)?` for a worker taking `delta` and `%State`. With `expand Fill(seed, %State)`, the forwarded `delta` is `seed`, even if the caller also has a place named `delta`. [Grouped call example](../../core/tests/integration/source_forms/frame_places/inputs.py)

In a logical call or constructor, a single `edit` or `move` marks
consecutive places up to the next comma. For example, `pair(edit a[i].x
b[j].y, mode)` edits both fields. Each place retains its own evaluation
order, permissions and loan checks. Use commas between computed arguments.

A call result can supply the record, indexed element or window for the next
read. In `total = advance(edit counter).value`, the call runs once, with the
usual refusal continuation, and `value` is read from its result on success.
In `digits(counter, advance(edit counter).value, counter)` the first and
last arguments see the counter before and after the edit. A returned view
can supply `lend(data)[i]` or `lend(data)[start,count]`. In
`read(&borrow(&row).cell)`, the field loan lasts through the call to
`read` and retains its original backing. The selector uses the permissions
and lifetime of a fresh local bound to the result. [Evaluation, refusal and loans](../../core/tests/integration/source_forms/logical_calls/results.py)

A result call on a function or a masked procedure binds the live inputs in
declaration order. Vacancies between inputs do not occupy operand positions.
For `proc stamp(edit part:mutslice<word>, total, view key:word) ok(=,total:word) err(=)`,
`score := stamp(.., part: edit rows[i,1])` forwards `key` and binds
`total` to `score`. Use `invoke` to pass a named storage frame.
[Window and interleaved result](../../core/tests/integration/source_forms/logical_calls/windows.py)

A result call can forward any one contiguous run of matching input names. In `next = read(.., width)`, lookup binds required places in the prefix in input order. With `read(..packet.bounds, width)`, the same input names select fields of `packet.bounds`. A projected source is a named place followed by zero or more field selectors. The receiving signature supplies the edit mode. A transfer requires an explicit operand such as `item: move item`. Each forwarded place MUST behave like the corresponding named operand. For example, with `data:&buffer<u8>` as the first input, `read(..packet, n)` supplies `packet.data`. If that field needs an explicit borrow, write `read(&packet.data, n)` or `read(..packet, data: &packet.data, n)`. A range cannot add an implicit `&` that naming the place would omit. A place that is already a shared reference passes through unchanged. Explicit operands retain their own modes and evaluation order. The call still publishes its result and refusal payload through the enclosing expression.

A caller with qualified inputs can write `read(..left, width)`.
Each forwarded name selects a member of `left`. A single range
fills the positions left open by explicit inputs. With multiple
ranges, each qualified group supplies its declared number of inputs.
One remaining range can fill the other positions. In
`compare(..a, ..b, ..)` the group names can differ from the
callee’s qualifiers. The receiver’s member order and access modes
apply. A named override such as `read(..left, x: 0, width)`
substitutes just that operand. The same alias and occupancy checks
apply to the expanded call. [Example](../../core/examples/page_log.vive)

In a result call, `..` forwards required inputs. A statement such as
`rows[i].bump(..)` leaves fresh results unbound. Their types must
permit forgetting. Matching local names do not bind outputs.
If an unbound owner is still live at an exit, the vacancy error
identifies the producing call and any declared result name.
Bind the value, then consume or return it.
To receive the results of `fn pair(val key) -> low high ! low`,
write `low high = pair(key)`. On refusal `low` receives the published
value and an initialized `high` retains its previous value.
[Result bindings](../../core/tests/integration/source_forms/logical_calls/results.py) ·
[Indexed call](../../core/tests/integration/source_forms/logical_calls/members.py)

The opening parenthesis of a procedure call, method call or contextual
constructor belongs to that call. The reader MUST reject a slot that
supplies the argument list after a separately written name or `.`.
A grouped expression such as `(sum(2))` keeps its own call.
A typed integer bound by a static row MUST keep its type and value
in a logical expression or a physical instruction operand, even
when the row uses only bare names.

In a result call without a range, a positional prefix can be
followed by named inputs in declaration order. This is the same rule as
for a record constructor. Supply each required input, give each name
once and keep explicit modes such as `dst: edit row`. Only a declared
default can fill an omitted position. For a procedure with inputs
`(seed:word, fee:word=7, scale:word=2)`, `price(seed, scale: 5)` supplies
7 for `fee` even when the caller has a visible `fee`. A method receiver
supplies the first input. [Named operands and defaults](../../proofs/lean/ViveProofs/Parser/Arguments/Binding.lean) · [Forwarded places](../../proofs/lean/ViveProofs/Parser/Arguments/Order.lean)

Named operands immediately after a range override individual positions. In `request(.., count: limit)`, the `count` input comes from `limit`. In `Row(1, ..bounds, middle: value, 2)`, the first and last positional operands select the ends of the record. The range fills the fields between them by name from `bounds`, using `value` for `middle`. Each override names one position inside the range, in declaration order. After several fixed input groups, labels for trailing operands can follow the last group’s overrides. The source can omit the overridden field. Explicit operands keep their usual modes and evaluate once at their position. This rule also applies to constructor literals, as in `Row(..0, count: width)`. [Executable cases](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A result call may repeat a scalar literal. In `port.read(1, ..0, count: n, 2)`, the receiver and the first and last positional inputs bind as usual. Each intervening input takes the literal `0` except `count`, which takes `n`. Each copy of the literal is typed as if written at that position. For `static n := u8(7)`, `gate(..n)` keeps the same `u8` worker as `gate(n)` even when the receiver is wider. A primitive integer from a template input or row works the same way. A numeric conversion uses one copy. For example, `i8(..-7)` gives −7 and `u8(..256)` is out of range. For a `val` or `take` input, `..0` may initialize a fresh value using the same type evidence and initialization rules as a typed place. An earlier fresh owner is dropped if a later input refuses before the call. A fill cannot edit or move an existing place. Use a named operand with its mode for that position. [Executable cases](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A range marker belongs to the written argument list. The expression
`(..0)` initializes one value of the expected type. In a call to
`fn sum(n:word, k:word=3)`, `sum((..0))` leaves the default of `k`
in effect. The range in `sum(..0)` supplies zero at both positions.

Trailing positional operands bind from the end of the signature.
With `total(price units:word)`, `total(.., 5)` supplies `units`.
Adding `fee:word=7` at the end moves the `5` to `fee`, even if the
caller still checks. Use `total(.., units: 5)` to keep that binding.
Review the expanded call after changing a dependency. A literal equal
to a default does not prove the caller omitted the argument.

The range `..source` supplies matching fields of that record,
including named projections of nested fields. A qualified input
uses its published path. For an input named `price.base`,
`charge(..order)` reads `order.price.base`. An absent field takes
its declared default or requires an explicit operand. A selected name
uses its default if the caller cannot read the underlying child field.
With `child(*):Price`, if only `Price.cost` is
readable, `charge(..box)` supplies the cost and keeps the default fee.
A caller with access to `Price.fee` supplies that field instead.
[Imported and local callers](../../core/tests/integration/packages/import_types.py)

A record range does not look up matching locals. For example,
`request(..packet, limit: limit)` uses the local `limit`
whether or not `packet` has a field of that name.

A procedure statement or test without `invoke` supplies live inputs.
A range in `f(..)` forwards inputs only. To write several results,
use a tuple, as in `low high = split(..)`. To create two locals use
`low high := split(..)`.

Use `invoke` to supply the physical frame in declaration order, including
vacant destinations for both exits. This also reaches Core providers
whose signatures are unavailable to the logical frontend. For a
visible signature, `..` can fill matching places. Labels immediately
after the range override them. For example,
`if try invoke byte_limits(.., code: status)` binds the refusal output
`code` to `status`. A storage marker matches one grouped role or
one individual role per member. Supply the complete frame name, such
as `%State` or `%lib.State`, in direct calls and joined workers.
Only declarations can select a state with a suffix.
For `echo(item, %State, answer)`, [`invoke echo(input, .., answer: echoed)?`](../../core/tests/integration/source_forms/frame_places/inputs.py)
forwards the caller’s bound `%State` and writes the answer to `echoed`.
In a complete frame, individual inputs also accept expressions,
windows and explicit modes alongside groups and capabilities.
An input can select an element or window of a computed sequence, as in
`invoke echo((values(k))[i], out)?`.
For example, `invoke score(%State, values[..1], edit total, seed +% 1, first)?`
lends the first element of `values`, edits `total` and writes `first`.
A Surface operand `%G` MUST name a frame bound in the caller’s
signature or captured from such a binding. The marker passes those
places in field order, including vacant destinations. An import alias
or reexport preserves the declaration. Another layout with the same
fields is a different declaration. Declaring a layout alone does not
bind its places. Neither an explicit marker nor `..` can assemble an unbound
frame by looking up its field names. To construct the frame in
its defining file, pass the individual places in order. To call a
worker that requires an imported frame, bind and forward the
original declaration. Exposing the fields does not let another
file reconstruct the supplier’s frame. If the frame name is
private, a public signature can carry the binding. For example,
when the supplier declares `pub proc get:Call`, a client can
declare `proc forward:Call` and use `invoke get(..)?` without
naming the private layout. An explicit marker can
pass a different bound group where individual places are allowed.
Check whether the caller may supply each original place before
copying any value. Ownership, visibility, occupancy and type
rules still apply.

For a generic call with an indexed place, the editor MUST keep the
individual roles and types selected for that invocation. This also
applies when a bound group supplies only result destinations. See the
[indexed calls](../../core/tests/integration/source_forms/frame_places/inputs.py).

An enclosing `%G.Input` lets a local function borrow the group in
that state. Borrowing an exposed member of an imported frame keeps
the same identity, including for a quoted word such as `` `true` ``.
The worker must return the borrowed slots in the declared state.
A stored function that copies an exposed word keeps that value
in the receiver. The captured member then denotes that field.

In a shared method, a marker MUST retain the captured places even
through a nested capture. Suppose the caller binds `%Rate` with
members `rate` and `unit`, and a local also named `rate` shadows
the first member. In `invoke debit(edit rows[rate], %Rate)` the
index uses the local. The marker still passes the captured members.
A reference input can lend one of those fields back to the method
for a result anchored to `self`. In a parallel invocation, the caller
copies scalar reads before launch. Workers can read the same scalar
while editing [disjoint places](../../core/tests/integration/source_forms/logical_calls/places.py).
A local function can also forward `%G` after one or two edited windows.
An exposed word such as `pos` can select a resident or a boundary.
For example, [`invoke mark(edit rows[..pos], edit rows[pos..], %G)?`](../../core/tests/integration/source_forms/logical_calls/windows.py)
lends both parts and the group to `mark`. Changes to `pos` in the
worker leave the selected resident or boundary in place on both exits.
The same positions apply to joined workers.
Count every member of a storage frame when aligning either end
of a range, labeled inputs and declared defaults. This works in
both directions. Given `proc bill(%Pair.Pending, view fee:word, out?:word)`
with a live cost and a vacant receipt in `Pair.Pending`,
`invoke bill(price, issued, .., out:total)?` binds both members
and forwards `fee`. A member keeps its declared identity and
occupancy even when the caller supplies individual places.
Given `fn sum<T:integer>(a b:T, k:word=6) -> out:T` and a bound
frame `Pair` with two members, `invoke sum(%Pair, out:x)?` supplies `a` and `b`,
uses 6 for `k` and infers the type of `x` from their types.
When a bound frame supplies individual parameters, each parameter
determines how the corresponding place is used. Scalar value
inputs MUST be read in argument order. In
`invoke sum(%Pair, change(edit left), out)?` the worker receives
the earlier value of `left`. To pass the updated value, evaluate
`k := change(edit left)` first and call `invoke sum(%Pair, k, out)?`.
The same rule applies in stored methods. Prepare both arms of
`invoke parallel` in source order before launch. If preparation fails,
neither worker starts and earlier edits remain visible.
After launch, a worker can refuse while its sibling still
writes. See [preparation and worker exits](#join-two-procedures).
Edits and loans follow the rules for naming the original places
individually. If an operand lends a snapshot, the loan cannot
escape the snapshot’s lifetime. A later edit of an active lender
can cause rejection. Passing a whole frame to a grouped parameter
preserves the member identities and access permissions.
[Worked example](../SYNTAX.md#pass-a-bound-storage-frame) and
[input positions and snapshots](../../core/tests/integration/source_forms/logical_calls/places.py).
A bare range forwards required places and uses declared defaults for optional inputs.
A record or literal range supplies live inputs by the same rules as in
a logical call, including nested projections, borrows and fresh typed
zeros. Supply the vacant destinations explicitly. For example,
`if try invoke read(..packet, value: n, code: reason)` selects inputs
from `packet` and binds each exit to its named destination.
Both an explicit field such as `packet.count` and a range can supply
a read or `val` scalar while a shared loan of that field is live.
Neither read takes apart the enclosing record.

Without a range, labels can name a suffix of the frame. Supply all
destinations and required inputs. Only a declared input default can
fill a skipped position. Labels must be unique and in declaration
order. Given `fn read(x:word, scale:word=2) -> value:word ! code:word`,
`if try invoke read(x, value: n, code: reason)` supplies the same
frame as `if try invoke read(x, 2, n, reason)`. On success `n` is
live. On refusal `reason` is live.
[Both exits](../../core/tests/integration/source_forms/frame_places.py)

In an indented logical procedure, a standalone operation can separate its places by whitespace. For example, `select.eq tag mode 0 cold hot` has the same operands as `select.eq(tag, mode, 0, cold, hot)`. `select.nz tag mode hot cold` expresses the same eager selection with the nonzero arm first. The whitespace rule also applies to `invoke send header .. written ?`. Explicit type arguments stay with the target. Given `fn stamp<T>(edit n:word)`, `stamp<u8[(2 + 3)]> edit n` passes `n` for editing. For a worker `width<T>()` returning a word, write `invoke width<u8[(2 + 3)]> n ?` to bind `n`. A selector or byte window stays attached to its place. An explicit successor stays after the last operand. Parentheses group expression arguments and empty argument lists. Static rows apply this syntax to the authored operands before substituting their values. If the selected word turns a compact operation into a `let`, `using` or indexed `edit` declaration, its authored punctuation is retained.

In a call statement or a `try` condition without parentheses, `edit` or `move` before a place name marks that operand alone. For example, `advance edit dst count` means `advance(edit dst, count)`. Keep a label attached to the mode, as in `advance dst:edit total by:n`. Write `if try choose move first move second n` to transfer both owners. Keep a borrow attached to its place as `&src`. Bindings named `edit` or `move` cannot change the operand count. To pass either name as a separate place before another name, use a comma, as in `invoke pair(n, edit, saved)?`. Use `take` to declare a parameter and `move` to mark its operand. [Scoped modes and ownership on both exits](../../core/tests/integration/source_forms/frame_places.py)

Binding a worker input MUST preserve the operand boundaries of a compact
operation. When a private fragment defaults a worker's group qualifier to
the name of its `place key` input, `add n key.x {key}` reads the
grouped input `key.x` and the captured place `{key}` separately.
A worker group named `edit` or `move` MUST leave an unquoted
mode before a place intact. The same name before a dot selects
a group member in any argument position. After `..` it selects the entire group, even
when another place follows. A quoted name cannot introduce a mode.

In a standalone operation or a `try` condition, an unquoted Core
instruction keeps its primitive meaning when the visible declarations
change. This includes [storage verbs](../../core/spec/SPEC.md#typed-storage-grammar-and-operations),
bank and protocol instructions, handler calls and layout queries.
Adding a procedure called `set` or exporting `nz` from `select`
cannot change `set(x, 2)` or `select.nz(x, flag, 9, 4)`. Quote a
conflicting procedure or one component of its path to select a logical
call, as in `` `set`(x, 2) `` or `` select.`nz`(x, flag, 9, 4) ``.
The quoted procedure must be visible. Explicit `invoke` selects a physical
procedure. A type application such as `set<T>(x)` still names a generic procedure.
Vive 1.x preserves this choice for existing programs when adding instructions.
[Colliding names](../../core/tests/integration/source_forms/logical_calls/arguments.py)

In an expression, the unquoted names `min`, `max`, `clz`, `ctz`, `sext`,
`sar`, `mulhi`, `static`, `sqrt`, `fma`, `maskof` and `nameof` denote
built-in operations. A new declaration cannot change `min(a,b)`.
To call a visible procedure or constructor of that name, write
`` `min`(a,b) `` or qualify it, as in `ops.min(a,b)`. A type application
such as `min<T>(a,b)` still names a declaration. A static row preserves
the choice even when a fragment takes the list from its caller. In `` static for op in [max, `max`] ``, `op(a,b)` computes
the maximum in the first row and calls the declaration in the second.
[Value operations](../../core/tests/integration/source_forms/logical_calls/scalars.py)

`lane.avg(n, 3, 8)` and the other packed operations
keep their meaning when a module or local receiver has the same name.
For example, with `lane` imported, a fragment can use
`` static for pick in [lane, `lane`] ``. Then `pick.add(a,b,8)`
adds packed bytes in the first row and calls the imported `add` in the second.
A whole target can also occupy one row. After `import "word-table.vive"`,
write `` static for op in [`word-table`.`read-tag`] `` and call `op(value)`.
A dot within a protected component stays inside that name during expansion.
The operation name itself captures no place in a local function.
A scalar's eligible `T.from_bits(n)` constructor also takes precedence
over a module export, including in a static integer expression or
when `T` is a scalar type parameter. A
local place shadows a type. In a fragment, literal constructors use
the definition's scope and supplied operands use the caller's scope.
Quote the whole procedure or either component to select it, as in
`` `f32.from_bits`(n) `` or `` lane.`avg`(n, 3, 8) ``.
For a method whose spelling matches an instruction, use a quoted
selector in a statement or outcome test, as in `` select.`nz`(n) ``.
[Qualified calls](../../core/tests/integration/source_forms/logical_calls/members.py)

In an indented procedure, each word input to a parenthesized storage
instruction accepts a word expression. For example,
`slots.move(rows, i, rows, i + 1)?` computes its destination index.
Quote a hyphenated place in backticks, including a fresh destination of
an instruction, an `invoke` or an indexed `edit`. In a word input,
`x-y` subtracts `y`. A subtraction cannot name a destination.
The caller evaluates word inputs once in their written order. Each
keeps the value read before later edits. A failed input reaches the
enclosing handler and preserves completed edits. In `if try`, only
refusal of the instruction takes the false branch.
A word input follows the same conversions as a `word` parameter.
For example, `set(dst, octet)` reads a `u8` as a word.

The destination supplies the seed type in `array.fill(items, Pair(7, 9))`
and `buffer.repeat(rows, n, Pair(7, 9))?`. The caller reads the count
before the seed and evaluates the seed once even for zero elements.
The instruction copies that value. A named seed stays live. When a
fresh seed requires disposal, the caller releases it on both exits.
[Ordered storage inputs](../../core/tests/integration/source_forms/logical_calls/places.py)

The final input to `view.write` takes the view's element type.
For `slice.find_byte` and `slice.rfind_byte` it takes `u8`.
The caller evaluates this input once, after any index. Quote a
hyphenated name in this position. A named value stays live. In
`if try slice.find_byte(at, part, u8(n))`, a failed conversion propagates
and an absent byte takes the false branch.
[Typed view writes and octet searches](../../core/tests/integration/source_forms/logical_calls/packed.py)

A read-only byte-view input can be a range such as `src[first..stop]`.
Slice length, reads, equality and searches, span length and loads,
and the sources of `buffer.copy_from_slice` and `buffer.extend_from_slice`
accept ranges too. Word queries can introduce their result.
Indices are relative to the range. Its bounds are read once before
later inputs. Failure to open it reaches the enclosing handler.
A shared range keeps its lender borrowed through the last use of any
reference from `slice.get`. Two shared byte ranges can overlap even
when their parent is mutable. A buffer cannot copy from its own live slice.

A byte layout's extent is a word constant in expressions. In
`bytes.write(dst, Header.tag, Header.extent + n)?`, the selector
names the field. A layout written in a fragment resolves in the
fragment's scope, even if a caller imports the same layout and
has a place of the same name. A supplied layout resolves in the argument's
scope. Field and layout selectors retain their names even when a
fragment input, a private local or a caller place has the same name.
For example, if both an imported layout and a grouped record input are
named `stock.bid`, `bytes.write data stock.bid.byte 77 ?` selects the
layout field. `bytes.read answer data stock.bid.byte u8 ?` reads at
the offset held in the record field. The same rules apply if a
fragment receives `stock` as a syntax input and writes `{scope}.bid.byte`.
In `bytes.read(out, data, offset, u16be)?`, a fragment must receive
the caller’s `offset`. It need not receive a place named `u16be`.
A local place can shadow the layout in a value expression. [Layout names](../../core/tests/integration/source_forms/logical_calls/packed.py)

Primitive places use bare names. A prefix such as `move q` requires a
visible procedure signature. It cannot select a place named `moveq`.
For example, `set(out, moveq)` reads `moveq`, and `set(out, move q)`
is an error even when `moveq` is in scope.

In a logical call or constructor, spaces can separate a group of names, literals and paths such as `rows[i].value`. For example, `Point(x y)` initializes two fields, `max(p.x p.y)` reads the larger one and `if try ordered(a b)` tests a call with two operands. Commas separate these groups from other arguments, as in `update(edit dst, x y, count + 1)`. An operator keeps its expression together, so `max(x -y, 0)` compares the difference with zero. The reader uses the static row syntax after substituting values, so a template can supply an argument mode. The callee’s signature then checks the operand count. [Call examples](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A bare name in a vacant formal position can introduce a local at that call. If a call in a nested block introduces a scalar, its storage begins vacant on every visit to that call, even when another arm assigns the same name. An existing place must satisfy the vacancy requirement on entry. The callee’s signature determines which exits can read the result. Its type comes from the visible frame, including explicitly substituted type arguments. When a generic result type is still undetermined, supply a place type or the type arguments. An anchored result names its caller’s actual root.

The same vacancy rule applies to fresh scalar residents inferred by
`buffer.take`, `slots.take`, `cell.take`, `compact.next` and `compact.next_back`.
In `while try buffer.take(rows, item)`, a fresh scalar `item` starts vacant
each time the condition runs. A predeclared `item` must already be vacant.
An owner taken on one visit must be settled or transferred before the next.

A fresh scoped position can come from a choice of calls. For example,
`pos := if front then start(src) else back(src, 1)` infers the same
`@src` on both arms even if the producers name that input differently.
Both arms must [agree on the actual views](../../core/spec/SPEC.md#branches-and-calls),
including their order for a paired position. This applies even when an
imported provider hides all the position’s fields. If the view is a cut or
a borrowed field, bind it once before the choice. A private expression
body that forwards a scoped position retains these views in its
inferred result.

An unnamed expression result can reuse its place on reentry when it is unanchored and its type permits forgetting. The caller evaluates the operands and clears the result place before invoking the producer. The checked clear requires all loans from the previous value to have ended.

In `invoke`, an unbound `_` supplies a fresh scalar destination on
either exit. A [repeated call](../../core/spec/examples/discarded-on-both-exits.vive)
can ignore an output common to both exits and a separate refusal code. The caller observes
the status and keeps the edits on both exits. A slot named `_` remains
an ordinary place. [Core eligibility](../../core/spec/SPEC.md#staging-and-discarding-results)

<a id="discarded-match-results"></a>

Each `_` in a result or field list discards one eligible value without binding a name.
In `_ middle _ := triple(x)` and `unpack row _ middle _`, the first and last
slots keep their separate types and only `middle` becomes a local.
Use `_ middle _ = triple(x)` to write an existing `middle`.
For a child returning a pair, `_ last = await child` consumes its
observation and writes the second result to `last`.
Tuple expressions still run in order, including those at discarded positions.
In `_ middle _ := match tag` or `_ middle _ = match tag`, all
[yielding arms](#match-values) determine common storage for discarded slots.
A discard MUST NOT select a worker using type information from another arm.
This includes `_ := match ...` with just one result, in either arm order.
A type suggested by an outer `if` is not enough if a nested worker
still needs the other match arm to choose its type.
This applies to fresh arrays inside a conditional even when the
conditional has a known array layout. A method reached through a
`place` alias uses the captured element type, just as a direct call
does. Choosing the method MUST NOT read its index again.
An exposed child such as `box.row` and its full path `box.inner.row`
supply the same receiver when `inner` exposes `row`.
Inside `with edit packet as Full(held)?`, the field `packet.row`
and its binding `held` refer to the same opened payload when `Full`
declares `row`. A `yield` inside the opening retains those bindings
and field selections even when a later arm supplies the result type.
A receiver passed to a shared formal supplies the referent type, just
as in the corresponding explicit function call.
Forwarded inputs supply evidence from the same places as the call.
For `..price`, an exposed field uses its stored parent. A bare `..`
inside a fragment uses that fragment's supplied roles, never a caller
local that happens to share a formal name. An omitted field supplied
by a syntax input can itself contain a method call. Its worker MUST
be determined independently of other arms, even in `.(1, ..)` where
the receiving type identifies the field. A conditional within that
arm can supply the type, for example `if p then .(1, ..) else saved`
with `saved:Twin<u8>`. Passing the method result to an input
`b:T` with `T:integer` does not by itself supply a width or a literal
default. A forwarded selection such as `seed.bits[0]` supplies the
same type as the written selection.
Declared defaults belong to the selected case. Checking the type of
a captured element never reads its index again.
In `_:T := match ...`, each arm receives `T` directly: no other arm
can supply a narrower computing width. The same applies if every name
sharing the annotation is `_`. An explicit worker type still wins.
A worker fixed by its inputs, its receiver's associated types, a local
choice or a retained field keeps that type even when its discarded scalar
result widens. For example, `if p then buy() else true` can select
`buy<bool>()` before widening. This requires `bool` to satisfy the
worker's bounds. Neither a shift count nor the operands of a comparison
take their widths from the result. For a fresh product, compare the
worker's type arguments, not the whole product. In `Pair(id(x), 1)`,
`id<T>(v:T):T` can use the type of `x` while a peer supplies the width
of the second field. A peer MUST NOT change the default type of `id(1)`
from `word` to `u8` in the discarded position.
An array element or shared record parameter can give a worker a type
when the product stands alone. Each field still receives the final
element type at construction. For example, `[rate(), u8(1)]` does not
pin `rate<T>():T` to `u8` when another arm supplies an array of words.
Write `rate<u8>()` to preserve that selection. A scalar choice that
finishes selecting its worker locally keeps it inside any enclosing
product or choice. An anonymous `.(x)` can take its target from the
receiver. That target MUST NOT change a worker inside `x`, including
when it supplies a concrete record field or an integer type parameter.
Conversion between integer and floating types uses the completed
expression. Neither conversion supplies a width to a worker of the
other numeric family. A signed literal keeps its signed default in the
absence of other local evidence. Two borrowed results compare the types
they refer to. Only an enclosing calculation supplies the arithmetic
default in `(if p then amount() else true) ^ true` when `amount` has
an open integer result. The bare choice supplies no such default.
If one arm supplies a scalar value and another selects between scalar
loans, use both referent types when resolving a common width. An assignment selects the outer writable places before
an arm can shadow their names. A discard cannot be read and grants no
permission to forget an owner.
With a shared type, `_ n:word := tick()` evaluates the initializer once
and binds the value to `n`. [Match and group examples](../../core/tests/integration/source_forms/logical_calls/results.py)

Core checks which results are live on success and refusal. For example, after `invoke split(input, first, second) else short`, the `short` handler can read `first` only if the callee’s refusal frame includes it.

A `place` alias keeps its selected storage when an inner binding shadows
the original name. For `place pos = i`, `invoke mark(edit data[pos,1])?`
uses the outer `i` even inside a scope that declares another `i`. An
aliased packed window keeps the original descriptor’s cell width.
[Shadowed frame inputs](../../core/tests/integration/source_forms/logical_calls/windows.py)

In a logical procedure, the offset and count in a frame call such as `invoke put(packet[16,keys],packet[at,values -% prefix],revision)?` are word expressions. The caller evaluates the coordinates once in source order under its own arithmetic mode. If a later coordinate edits an earlier input, the earlier value is preserved. After evaluating the operands, the caller checks the requested windows. An expression or window failure takes the caller's current failure continuation. It preserves explicit edits and offered places, and releases fresh disposable owners. A call test or named refusal branch handles only an entered callee. This rule applies to result calls, `invoke` and `match try`. [Arithmetic and evaluation order](../../core/tests/integration/source_forms/logical_calls/native_data.py)

Use `owner.grow(data, n)?` to extend an owner with zero words.
Write a word with `owner.store(data, i, value)?` and read it with
`owner.load(value, data, i)?`. A refused load preserves the destination.
A refused store or growth preserves the owner and its contents.

In value position, `owner.new(n)` allocates `n` zero words.
`owner.from(a, b)` allocates one word per argument. Arguments evaluate
left to right before allocation. Each word keeps the value read at its
argument position, even if a later argument edits the same place.
Refusal leaves the destination vacant.
Assigning `data = owner.new(2)` while `data` holds an owner is invalid.
Both spellings keep their meaning if a module or receiver named `owner`
adds a matching procedure. Write `` owner.`from`(x) `` or
`` owner.`new`(n) `` to call that procedure.

For [key and ordering queries](../../core/spec/SPEC.md#keys-and-ordering),
write `ref.eq(same, &a, &b)`, `ref.hash(code, &a)` or
`ref.cmp(order, &a, &b)`. Each query can introduce a word result or
write to an existing one. Supply a named reference or borrow a place
for the query. Use `&row.id` for a field and `&xs[i]` for a slice element.
The query releases its temporary loans. A typed view read returns a
value, so bind the element before borrowing it, as in
[view sorting](../../core/std/view_sort.vive).

`buffer.put(dst, item)?`, `slots.put(dst, i, item)?`,
`prefix.put(cur, item)?`, `compact.keep(cur, item)?`, `cell.new(box, item)?` and
`slots.fill(out, ticket, item)` accept computed offers. The store is a place.
The slot index is evaluated once before the offer, even if making the
offer edits that index. The element type supplies context to the offer. Success transfers
it to the store. Refusal leaves a named offer live and disposes of a
computed one. Name any offer that requires explicit disposal.
A descriptor or numeric property computes a scalar. For example,
`buffer.put(dst, dst.len)?` appends the length before the put.
`buffer.put(dst, k.bits)?` and `buffer.put(dst, k.bits[0,64])?`
leave the word `k` live. To transfer `k` and reuse its vacant
place, write `buffer.put(dst, k)?`. A field of a named product,
including one named `len` or `bits`, transfers as a place. A field
selected from a computed product supplies a value under the usual
copy rules.
In `if try slots.put(dst, i, make())`, a failure of `make` propagates
to the enclosing handler. Only refusal by the put takes the false branch.
Inside a fragment, `buffer.put(dst, Metric(page.start))?` looks up
`Metric` in the fragment’s scope. If `page` selects `start` from a child
record, the offer reads the same field as `value := page.start`.

`buffer.take(stack)` removes the last item. `slots.take(table, i)`
evaluates `i` once and removes the item at that index. The result has
the element type of the editable store. A fragment can name its private
storage, including a record field. If the buffer is empty or the slot
is vacant or out of range, the take refuses. It leaves the store and
any earlier scalar result intact. Edits made while computing the index
remain visible. An owner needs a vacant destination.
In `if try slots.put(table, i, buffer.take(stack))`, an empty stack
triggers the enclosing handler. If the put refuses after the take, the
item has left the stack and the caller drops it.
Quote `take` to invoke a procedure with either reserved spelling.

`cell.new(box, item)?` can introduce `box:cell<T>` from `item:T`. For example,
`cell.new(box, [n, 9])?` infers `cell<word[2]>` when `n` is a word.
Success moves the offer into the cell. Allocation refusal leaves
`box` vacant and a named `item` live. `cell.take(box, restored)` moves
out the resident and frees the cell. The [box library](../../core/std/box.vive)
uses both operations.

`compact.open(cur, rows)` transfers a buffer into a compaction cursor.
`compact.next(cur)` takes the first unread item and opens a hole for
a keep. `compact.next_back(cur)` takes the last unread item without
opening a hole. Exhaustion refuses and preserves any prior scalar.
`compact.last(cur)` lends the last kept item, refusing if none was kept.
The source may be a cursor, a shared cursor reference or a readable
cursor field. End that loan before changing the cursor. The statement forms with
explicit destinations infer fresh place types from the source, including
on open and close. Quote the member to call a procedure with a reserved spelling.

In `if try compact.keep(cur, compact.next_back(cur))`, exhaustion
propagates. If there was an item but no hole, the keep takes the false
branch. The caller drops the item and the cursor retains the shorter tail.

`buffer.init<T>(cap)` creates an empty `buffer<T>` and
`slots.init<T>(cap)` creates `cap` vacant slots. Both evaluate the
capacity once and require a vacant destination. Refusal leaves it vacant.
A matching destination or argument type supplies `T` when omitted,
as in `using data:buffer<word> := buffer.init(src.len)`. Passing the
result to a shared parameter lends the fresh storage for that call.
The qualified spellings are reserved in value position. Quote the
member to call an export or method, as in `` buffer.`init`<word>(n) ``.

An `owner` field of a named record uses word indices. A shared record
allows reads. An editable owner also allows writes and arithmetic updates.
An out-of-bounds index refuses. The update saves the index before evaluating
the right operand.

Read a stored owner with `items[r][i]` or an owner field with
`rows[r].data[i]`. The read borrows the resident at `r` before evaluating
`i`. A vacant or out-of-bounds `r` refuses without evaluating `i`.
The word index cannot edit or consume the borrowed storage.

<!-- vive:check -->
```vive
record Row data:owner

pub fn pair(n:word):Row => Row(owner.from(n, n + 1))

pub fn read(row:&Row, i:word):word => row.data[i]

pub fn from_slot(items:&slots<owner>, r i:word):word => items[r][i]

pub fn bump(edit row:Row, i:word)
  row.data[i] +%= 1
```

For a `span` input, `head(xs[first..last])` and `invoke head(xs[first..last], x)?` lend the same half-open range of words. The source can be a span, a word owner or a reference to that owner. [Subspan example](../../core/tests/integration/source_forms/logical_calls/windows.py)

Write `for i in ..limit` to count from zero up to the exclusive upper bound `limit`. It expands to `for i in 0..limit`, so `for i in ..0` skips the body. A logical count loop evaluates its bounds once from left to right. In `for j in n..tick(edit n) +% 1`, suppose `n` is 5 and `tick` increments the slot and returns its old value. The loop captures 5, evaluates the upper bound as 6, and visits index 5 once. The slot `n` holds 6 inside the loop. [Source and native result](../../core/tests/integration/source_forms/logical_calls/scalars.py)

In a logical procedure, `for i, item in rows` captures the length of a named collection or field and visits each index from zero in order. With a typed collection, `for item in rows` leaves the index private. Both forms bind `item := rows[i]` at the start of the iteration. In `for i, item(width pitch) in rows`, the two selected names enter the loop body as aliases of `item.width` and `item.pitch`. Use `for item(..) in &rows` to open every direct field of each borrowed item. Changing the copy leaves the collection untouched. A later read sees earlier writes to the collection, and a refused read preserves them.

Use distinct names for the index and item binders. None can have the
name of an input collection. For a field or window such as `rows[i].data`
or `&rows[..count]`, this name is `rows`. A fresh binder can shadow
another outer name.

The binder `for place item in rows` introduces a lexical indexed place, with
`for i, place item in rows` also naming the index. A named collection or field
supplies the extent, and `over start..end` can select a range. The place
captures the iteration index, even when the body later assigns to `i`.
It resolves like `place item = rows[i]` at each read or write, with the same
bounds, projection and permission rules. Empty ranges and skipped accesses
perform no item read. Select fields with `place item(field ...)` or open all
fields with `place item(..)`. A place has the type of the indexed expression,
including for method lookup. A byte view supplies a `word` for raw octets
and unsigned cells, or the declared precision for floating cells. A typed
collection such as `buffer<u8>` keeps its element type.

A packed layout on the traversal also determines the place's cell type.
For example, `for place x place y in dst.u24be src.LE16` selects
three bytes in `dst` and two in `src` at each common cell index.
Each place checks its own index multiplication and extent when read
or written, including under wrapping arithmetic. A skipped item performs
neither calculation. Each layout's length counts complete cells.

The item forms `for set item in rows` and `for i, set item in rows` start each
iteration with `item = rows[i]`. Existing aliases of the item or its fields see
the assigned value. The assignment follows the usual scope, type and edit rules.
An empty traversal leaves the place as it was, so a later read still
requires a value on every incoming path. `set item(field ...)` and
`set item(..)` open the assigned item's fields in the loop body.

Append `where condition` after the inputs and any bounds to select
iterations. The loop binds the current index and items first, including
opened fields. It evaluates the condition once in that scope and runs
the body when the condition succeeds. For example,

```vive
for i, row place cell in rows dst.u32le where row.active
  cell = row.value
```

A skipped row still supplies its fresh items and assigns its `set` items.
The `place` named `cell` in this example checks the destination only on
a store. The condition has the same effects and refusal behavior as
an ordinary `if`, including tested calls such as `where try invoke find key value`.
The keyword follows the complete traversal header, so an input, index
or endpoint can itself be named `where`.

A traversal can bind several items at the same index. Write one space-separated
list of items and an equally long list of collection paths, as in
`for size stride in shape strides`. An optional `i,` before the items names
the index. Without `over`, the loop reads lengths in source order and
refuses at the first mismatch, before binding items or testing `where`.
This includes empty collections and those bound to lazy places.
Each path can select a field or a byte or typed window.
An input such as `&jobs[first,count]` borrows each selected resident.
Write `edit dst[first,count]` to open an exclusive window for a
`place` binder. An unmarked window is shared.
Each packed input uses its own cell width at the common index.

An indexed array or buffer such as `rows[i]` or `rows[i].data`
supplies its whole window. On a mutable native view, `edit rows[i].data`
opens an exclusive window. `rows[i].data.u16be` selects complete packed
cells. An indexed byte descriptor such as `Label::message[i]` supplies the row by value.
The row lookup runs once before any bounds. A named `place` keeps its
saved coordinates and permissions.

The loop opens each selected window once in input order, before
evaluating any `over` bounds. Each window must fit even if the loop
visits no indices. In a whole traversal the check for equal lengths
follows each selection. A refused selection or length mismatch skips
later selections. Window indices start at zero, so
`for i, a b in left[3,2] right[5,2]` visits `i` equal to 0 and 1.

The loop processes the bindings in order at each index. A bare item
receives a fresh value. A `set` or `place` marker applies to one item.
For example, `for x y place z in a b dst`
reads `a` and `b` before the body and checks `dst` at each use of `z`.
Completed stores and earlier `set` assignments survive refusal. A `place`
keeps the iteration index even if the body changes its named index.
[Executable cases](../../core/tests/integration/source_forms/logical_calls/traversal.py)

In both count loops and collection traversals, `first..=last` includes
`last`. At that index, falling through or executing `continue` exits
the loop without incrementing the private cursor. This holds even when
`last` is `word.max` or the body overwrites the visible index. Equal
bounds select one index with `..=` and none with `..`. Reversed bounds
select none.

Append `over first..limit` or `over first..=last` to a named collection
traversal to visit absolute indices. An omitted start is zero. The
interval supplies the extent for all inputs, even when their lengths
differ. Both bounds are evaluated once, start before limit. An empty
interval accesses no elements. There is no advance check of the whole
interval. A short collection refuses only on reaching a missing item.
For a packed field the index counts cells. The implicit byte offset
cannot wrap, even in a module with wrapping arithmetic.

Use `for item in &rows` or `for i, item in &rows` to bind `item := &rows[i]` instead. The element must be addressable. The ordinary rules for conflicting edits and loan lifetimes apply. Visiting an unoccupied slot refuses. [Native example](../../core/tests/integration/packages/queue/lib.vive)

Use `sizeof<T>()` and `alignof<T>()` for the inline size and alignment
of a type in bytes. Both expressions produce a `word` at specialization.
They accept one type argument and no values. With `` type `else` = u16 ``,
`sizeof<else>()` and `alignof<else>()` both yield 2. Quote the name to call a
declaration with this form, as in `` `sizeof`<T>() ``. [Core's layout rules](../../core/spec/SPEC.md#object-layout-and-allocation)
apply even when `T` has no `repr C`. For example, `sizeof<buffer<Row>>()`
measures the descriptor. Use `sizeof<Row>()` for the spacing of inline
rows, and include each allocation separately when accounting for owned
storage. A foreign owner can carry a disposer or other fields outside
the Vive value.

For `rows:bytes[]`, `sizeof<bytes>()` gives the inline size of one
row descriptor and `sizeof<bytes[]>()` gives the size of `rows`
itself. Neither query counts payload bytes or grants a loan.

The query `all_bits_valid<T>()` follows the same name resolution and
produces a `word` at specialization. It requires a C object representation
and infers `cObject` for the type parameters stored in its fields. It
returns 1 if every field accepts every bit pattern, and 0 if a boolean
or restricted integer occurs anywhere in the object. Typed writes
preserve padding. A positive answer gives no permission to borrow
the object as bytes. [Nested array example](../../core/tests/integration/objects/packets.vive)

On a named `view<T>` or `mutview<T>` place, `rows.stride` is the native object size of `T` in bytes, including padding. On plain `bytes` or `mutbytes`, the stride is 1. On a packed byte view, it is the width of one encoded field in bytes. In each case the stride is a `word` known after type specialization and available before opening the view. A record field named `stride` retains its ordinary meaning. [Borrowing a whole byte region](../../core/std/primitives.md#work-with-strided-rows)

For `src:owner` or `src:&owner`, `for value in src` reads each
word in index order. A transparent alias uses the same element
type and permissions. The allocation remains in place.

For a fixed byte layout such as `for i, value in data.u24be`, the count is `data.u24be.len` and the read is `data.u24be[i]`. The index counts complete cells from zero. Write `for value in data.u24be` to leave the index private. Both forms leave a trailing partial cell unread. A declared field with the same name takes precedence over a layout. [Worked example](../../core/tests/integration/source_forms/logical_calls/traversal.py)

In `for i, cell in data.u24be over start..stop`, `i` is the absolute
cell index. The loop evaluates both bounds once. It checks each
selected cell as the loop reaches it, so a break leaves the rest
unread. The [source correspondence check](../../core/tests/integration/tooling/SurfacePrograms.lean)
follows the same bound evaluation, index and read on both exits.

An advancing field write also captures the cursor before it evaluates the value. If `pos` is 1, `write lane[edit pos] u8(tick(edit pos))` writes byte 1 at offset 1, then advances the saved cursor to 2. The edit inside `tick` precedes the write. [Native case](../../core/tests/integration/source_forms/logical_calls/scalars.py)

### Update places and branch on a condition

An assignment `x = expr` requires a place in scope. A named output is already in scope, even when vacant. An unknown destination is an error, including in a tuple, a chain or a call assignment.

`x := expr` binds a local in the current block. Its initializer sees the enclosing names. In a nested block, `x := tick(edit x)` edits the outer `x` before binding the returned value to the inner `x`. To use one place across branches, declare `let x:T` in the enclosing block and assign `x` on each path that reaches a read. A fresh destination introduced by a physical call, primitive or packed read stays in its lexical block.

In a frame operation, a local can shadow another place. Tags, field
selectors, branch labels and tabulation layouts keep their written
names. In `match(c, Done, n, ->, selected, |, Missing, ->, absent)`,
only `c` and `n` name places, even if the block binds `Done` or `selected`.

A tuple assignment, binding or exit evaluates its operands left to right before publishing the row. If a later operand refuses, earlier disposable temporaries are released in reverse order. This also applies to an arm of a value match. For example, with a disposable record and a word input, `r x := Receipt(1), u8(n)` releases the receipt if `n` exceeds 255. A resource or an unconstrained type parameter has no assumed disposer. Chained assignment, such as `left = right = step(x)`, evaluates its expression once. On success it copies the same value to each place from right to left. The rightmost destination supplies the type for the expression. On refusal the chain performs no writes. Edits the callee made to explicit arguments remain visible. A bound fallible call such as `first, second = pair(x)` publishes a declared error output into the corresponding caller destination before propagating refusal. `return` and `fail` select the physical continuation. On a value return the named outputs receive the supplied values.

Append `or return` or `or fail` with the values for the chosen exit to handle refusal from one initializer, assignment, guard or match arm. An expression body can use the same clause, as in `fn safe():word => score(x:5) or return 0`. The fallback can refer to names already in scope. On success, new bindings and any `using` cleanup remain in the enclosing block. A later refusal takes the enclosing handler. Use `then` for an inline branch such as `if ready then return step() or return 0`. The clause starts at the first `or return` or `or fail` after any destination names. An argument named `or` and grouped declarations such as `let or fail:word` still name places. As with an explicit `fail`, `or fail` bypasses enclosing refusal handlers. Scheduled block cleanup still runs.

In a Surface tuple assignment, including a forwarded call or a value
match, each named place can receive at most one result on each exit.
Compare destinations in the caller's scope after fragment substitution
and alias resolution. Parentheses do not change the place. A whole
place and any of its fields overlap.
Sibling fields are distinct, and `_` may occur more than once.
The same place may receive results on mutually exclusive exits.
[Sibling, alias and refusal examples](../../core/tests/integration/source_forms/logical_calls/results.py)

A comma-separated assignment can mix local names and nested record fields.
In `limits.low, limits.high = ..source`, the last field names select
`source.low` and `source.high`. A `:=` binding introduces new names.
To assign several fields of an indexed element, name the resident in an
[edit block](#edit-one-indexed-resident) and assign its fields there.

Within a multiple assignment or binding, a single expression can use
`each [a b]` to supply one operand per destination. For example,
`x y := f32.from_bits(each [a b])` expands to
`x y := f32.from_bits(a), f32.from_bits(b)`. The cells are unsigned
integer literals or names with optional field selectors. Whitespace separates
the marker from `[` and each cell from the next. Inside parentheses,
columns and membership sets can span lines. Each column has as many cells
as there are destinations. Multiple columns pair their cells by position. The ordinary tuple rules govern
evaluation, refusal and publication.

For `each`, `all` or `any`, one [static selection](#s-frame-003)
can supply the entire column. It MUST produce at least two rows.
The expression after `=>` supplies one operand per row in selection
order. For example, `each [static for field in Point(..) => p.{field}]`
selects fields in declaration order. An `each` inside a selected
expression uses the same destination position and width as the enclosing
assignment. The ordinary evaluation and refusal rules apply to each
expression when reached, including nested predicates.
The [tuple proof](../../proofs/lean/ViveProofs/Parser/Layout/TupleColumns.lean)
shows that a successful read visits every destination in order, with
one complete expression each. Projection retains a subsequence of
the expanded tokens, including their sites.

`all [a b c]` and `any [a b c]` test cells of a column from left
to right. Whitespace separates the keyword from the column. A shared
field path and comparison apply to every cell. For instance,
`all [a b c].state == Link::Ready` tests whether all three links are ready.
The path can end with a receiver call taking no explicit arguments,
as in `any [first second].advance() == first`. Each call uses ordinary
method resolution and the written propagation marker. A comparison
takes a signed integer literal, a code member or a name with optional
field selectors. Names resolve in the enclosing scope. Only a Boolean
cell, field or method result can supply the condition directly.

The first false condition decides `all`. The first true condition
decides `any`. Each visited subject is evaluated before its bound.
An edit during a method call is visible to that comparison and to
subsequent calls and comparisons. A refusal propagates when its
operand is reached. A later indexed place or method is evaluated
only if the preceding tests leave the answer open.

The result is Boolean. Negation applies to the whole test.
`!any [x y] == 7` means both values differ from 7.
The test ends before a comma separating arguments or a result rule’s `=>`.
A following `&&` or `||` belongs to the surrounding expression.
For other operators, enclose the complete test in parentheses,
as in `(any [a b c]) == expected`. Places named `all` and `any` retain their
usual index and window syntax, such as `all[i]` and `any[start, count]`.
[Example](../../core/tests/integration/source_forms/column_predicates.vive) ·
[Method and bound](../../core/tests/integration/source_forms/column_methods.vive) ·
[Expansion proof](../../proofs/lean/ViveProofs/Parser/Layout/ColumnTest.lean)

A known-width result list may use one `..literal` or `..source` between its explicit prefix and suffix. This applies to tuple assignments and bindings, value returns on either continuation, and match arms returning values. The omitted width is the destination count minus the number of explicit values. A record place supplies the field named by each omitted destination. For example, `first, second, old = ..pair, first` stages `pair.first`, `pair.second` and the prior value of `first` before publishing the tuple. Each field expression has its usual copy requirements. A scalar literal supplies every omitted position, with the same typing and rounding as in a record constructor. `..0` initializes a typed zero. In a list that already has the declared width, multiple `..0` initializers each occupy one position. Expansion precedes ordinary operand evaluation, including refusal and snapshot handling.

The final group of named success results can have a signed integer literal as its initializer. The literal must fit each integer type in that group. At least one preceding group supplies the required prefix. An explicit success exit can supply the required prefix and any number of values from the final group. Each omitted trailing value takes the declared initializer. For `-> kind:word, width flags:word=0`, `return 7 32` supplies `7 32 0`. A full tuple supplies every value directly. A scalar call can supply a single required value. A tuple call forwards its whole result. A bare `return` publishes the assigned places and a refusal follows the declared failure exit. The initializer belongs to the procedure body. Its callers bind the complete result list.

To migrate a decoder with repeated zero detail fields, give the final group its zero at the declaration. In the example below, `return 5, 0, 0` or `return 5, ..0` becomes `return 5`. The full return on the other path still names both details.

```vive
places: word
fn decode tag -> kind, width flags=0
  if tag == 1 return 5
  return 7 32 1
```

Separate the required prefix and the initialized group with a comma. A type annotation also ends a group, so `kind:word width flags=0` has the same boundary. Use `..0` at the site when it initializes a typed aggregate. A constructor can group related fields into a nominal result when the caller works with that type.

For one destination, `count := ..row` infers the type of `row.count`.
`count = ..row` uses the type of the existing `count`.

Inside an indented logical body, a newline within parentheses separates
tokens in the same statement. A continuation can start at any column,
including the left margin. A static copy moves all tokens on each
physical line by the same amount, limited by its leading indentation.
This preserves [gaps and attachments](../../proofs/lean/ViveProofs/Parser/Layout/Template/Indent.lean).
The next statement follows the indentation at the start of the logical
row. Its end is the first newline after all parentheses close. Strings
and comments keep their ordinary lexical meaning.

A computed word or selected input such as `p.x` can span lines in
one logical row. Its first token gives the diagnostic site. Its last
token determines whether the next token touches it. For example,
`add(p.x ..)` still needs a space or comma before `..` when you
break the line after `p.`. The same rule applies to the result group
in `return x{(i)} y`. [Token boundary proof](../../proofs/lean/ViveProofs/Parser/Cursor.lean)

In a logical procedure, simple result names can form
a space-separated group, as in its header. `first second = pair(x)`
writes both results. `first second := pair(x 3)`
binds two block-local results from two inputs. Commas also separate names
and arguments.
An assignment or binding can use the same positional cells as a call
on its right side. `first second = second first` swaps two values.
Existing destinations keep their types. Copying a record and replacing
its previous value require `copy` and `forget`, respectively.
The same groups work in explicit returns on either exit, as in
`return 1 row.low row.high` and `fail start stop, length - start`.
If the first destination is a statement keyword, use commas throughout
its list, as in `read, write = flags(x)`.
`permit[i] = n` is an indexed write. A place named `permit` leaves
`permit[] invoke f(x)?` unchanged. Likewise, `return [a, b]` and
`fail [a, b]` provide array values even when those keywords name places.
Functions named `while` or `repeat` leave the loop headers
`while (busy)` and `repeat (count)` unchanged.

Indent statements under `scope` to give their locals and cleanup actions
a shorter lifetime. The next sibling sees the enclosing places and any writes
to them. Braces do not delimit blocks.
[Scoped bindings and cleanup](../../core/tests/integration/source_forms/logical_calls/results.py)

For one local, `x:T := expression` supplies the type of the new place. The
initializer can read an outer `x`. Put each jump label on its own line,
ending in `:`. On one line, `x: T := value` binds a local named `x`
with type `T`. Write `x = value` to update it. `x:T = value` is an
error even if `T` is also the name of a local.
[Label and binding example](../../core/tests/integration/source_forms/logical_calls/declarations.py)

For several locals, `a b:T := expression` evaluates one initializer
in the enclosing scope and binds `a` to its
value. Each remaining name receives a copy of `a`. The initializer
must supply one value, and its type must permit copying. For vacant
places, `let a b:T, c:U` declares both groups at once.

A template input or static column can supply the local name before a type
annotation. Parentheses in a count or index can span lines without changing
which names bind. In `key:word := read(key:8)`, the first `key` takes the
supplied name and the second names the callee's input.

In a statement match, a declaration after `=>` binds names the same
way as an indented declaration, even in a generated arm.

An integer input or call result can widen to a [containing integer
type](#fixed-integers-and-ranges) of the same signedness. To narrow a `word` to a `u32`, use
`x y:u32 := u32(n)` or `x y:u32 := u32(read(n))`. The initializer
checks the conversion once. On refusal neither local is initialized.
[Typed call example](../../core/tests/integration/source_forms/logical_calls/declarations.py)

In `invoke` and the trailing arguments of `edit.call`, `split.call`
and `ranges.call`, a read-only or `val` integer can widen at its
declared position. When the supplied inputs determine a generic integer
parameter, they select its type as in an expression call. In a full
`invoke`, an `edit` input of type `u16` can set the width of a read-only
`u8` input. A vacant result uses the specialization selected
after widening. In a complete call or storage handler, resolved place types
constrain a read-only literal
before it defaults to `word` or `i64`. The literal must fit the
selected type. A decimal literal rounds once to the selected floating
precision and defaults to `f64` if none is supplied. [Width examples](../../core/tests/integration/source_forms/logical_calls/scalars.py)
A bound frame supplies one place per member for type inference.
Edits and transfers keep the caller's place and type.
[Grouped example](../../core/tests/integration/source_forms/frame_places/inputs.py)

In a logical procedure, `a b := p(x)` binds both results in the
current lexical scope. In `a b := u16(x), u32(y)`, the expressions
supply the types. They evaluate from left to right with the enclosing
names still in scope. Each result gets a fresh place, subject to the
usual rules for moves, loans and cleanup. Duplicate names in the
same block are an error. [Example](../SYNTAX.md#read-both-exits-of-a-procedure)

A tuple update publishes its operands together. In
`a b = a, bump(edit a)`, the first operand copies the old value of
`a` before the call, even when `a` is a record.
For example, `a b = move b, move a` exchanges two owners without
copying either one. Each move vacates its source as it is evaluated.
An `if … then … else …` expression selects one operand. In
`x y = if test then a else b, c`, the second operand is always `c`.
To select all the operands together, use `x y = match test` with
`true` and `false` arms.

A returned tuple reads scalar operands in order and stages their values before publication. Suppose `pos` is 5 and `bump(edit pos)` returns its old value, then increments it. `return pos, bump(edit pos), pos` returns `(5, 5, 6)`, including when the first result is named `pos`. A private temporary holding a scalar call result is vacated when its value has been published, so the result place can be used again in the next loop iteration. [Tuple and nested-call cases](../../core/tests/integration/source_forms/logical_calls/results.py)

An individual loan opens in its destination slot. A partition that requires several grants publishes all its results together after the last cut. If a later operand of the same return propagates refusal, cleanup drops the earlier grants in reverse order, except those kept by the failure exit. An explicit recovery handler controls its own cleanup. Returning a result already in its named slot keeps the existing grant. For example, `return src[..cut], src[cut..]` lends two windows of `src` on success and leaves both result slots vacant on implicit refusal. [Borrowed results](#vc-005)

In a logical expression, `if test then a else b` evaluates the test once and evaluates only the selected arm. It may appear inside arithmetic, another condition or a call argument. A computed operand takes its usual propagation edge on refusal. Parentheses make the extent of the else arm explicit in larger expressions. Short-circuit guards, indented matches, word ranges and borrowed byte iteration use the same Core control flow. A default match case is written `_ =>`.

A record, variant or fixed array input gives both arms their expected type.
With an input `extra:Maybe<u8>`, `read_tag(if ready then .Some(7) else .Empty())`
constructs one `Maybe<u8>`. A scoped input retains the view passed by the
caller, even when that view is a later input with a different local name.
[Conditional inputs](../../core/tests/integration/source_forms/logical_calls/results.py)

Integer choices use the common type of their arms, as do `min` and `max`. A typed arm sets the width of a literal expression in the other arm. If both arms are literal expressions they take the destination type, or default to `i64` if either contains a negative literal and `word` otherwise. A floating choice preserves the arms' common precision and gives a decimal literal that precision. Selecting a float needs no ambient grant. For example, if `x` is an `i8`, `pick := if ready then x else -2` binds an `i8`. [Conditional cases](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A selected value must fit the choice’s domain, even in a static
comparison. With `type Band = range<20,40,u8>`, write
`u8(Band(21)) == (if true then 1 else 21)` to compare as bytes.
Without the conversion, the selected 1 falls outside `Band`.

An integer membership test evaluates its subject once. The subject
can have a built-in integer type or a declared integer domain. The
result is `bool`. To select bits, convert it first, as in
`word(x in 0..9).bits[0]`.

- In a list, each member is an integer constant. Write `x in [-128 0 127]`
  for the endpoints of `i8` and zero. A list of literals
  or static bindings can use spaces. Keep each minus sign next to
  its digits. A typed static binding stays one member in a generated
  procedure. After `static k := word(2)`, `[k -2]` contains 2 and −2.
  Write `[(k - 2)]` for the single member 0. An expression list MUST NOT
  start a member with a plain cell followed by a gap and a minus attached
  to digits. For example, adding `, 9` to `[5 -2]` gives an invalid
  list, not a subtraction. Write `[5, -2, 9]` for three members or
  `[(5 - 2), 9]` for two. `5-2` and `5 - 2` remain subtraction.
  [Generated set example](../../core/tests/integration/source_forms/logical_calls/families.py)
  Use commas for expressions. For example, `x in [u8(255) +% 1, 7]`
  tests for zero or seven. Each expression uses the same integer widths
  and overflow rules as a static initializer. Built-in `min` and `max`
  accept constant integer operands. A visible procedure with either
  name cannot supply a constant set member. Signed subjects require
  every member to fit their representation. Unsigned subjects accept
  any word value. Both accept `-0` as zero.
- `x in lo..hi` tests `lo ≤ x < hi`. `x in lo..=hi` includes the upper
  endpoint. Both evaluate `x`, `lo`, then `hi`. A reversed interval is
  empty. A literal bound can lie outside the subject’s declared interval.
  Arithmetic on literals takes the peer’s width, as in an ordinary
  comparison. Typed bounds follow the usual integer promotion rules.
  When one of two typed operands can receive both, it supplies the
  missing width of a calculation in the third. In `(255 +% 1) in u8(0)..=u16(0)`,
  the sum is 256, so the test is false. Swapping the types of the
  two zeros preserves the result.
  A typed operand can supply the target of an anonymous conversion
  in the subject or either bound. For `fn id<T>(x:T):T => x`,
  `id(.(n)) in 0..=u8(7)` selects `id<u8>`. The conversion can
  refuse before `id` starts. Bare integers supply no conversion
  target. A literal or quoted set supplies constant values, so its
  subject must determine its own type, as in `id(u8(n)) in [7]`.
  For `fn ask<T>(x:u8):T`, the input type leaves `T` open.
  `ask(.(n)) in 0..=word(7)` converts `n` to `u8` and selects
  `ask<word>`. Writing `u8(n)` explicitly makes the same choice.
  [Worker selection example](../../core/tests/integration/source_forms/logical_calls/scalars.py)
- A quoted set contains its decoded bytes, including UTF-8 bytes and
  escapes. For example, `tag in "WH"` accepts 87 or 72. Repeating a
  byte has no effect. An empty set, a negative subject or a value
  above 255 never matches.

A post-test loop uses `repeat` and `until predicate`. `repeat n` runs a counted loop.

An owning result may construct a named variant, as in `return Occupied(move entry, move value)`. A tuple of scalar expressions introduces its new word destinations at procedure scope. Both sides of a branch can therefore initialize the same pair. The checker requires each later read to be initialized on every incoming path. A call returning several values supplies their types from its signature.

An indented condition can end with a single control transfer on the same line.
For example, `if size == 0 continue` advances the enclosing loop and
`if pos == limit break` exits it. The condition is evaluated once. The same
form accepts `goto label`, `return` and `fail` with their ordinary operands
and targets. The transfer follows the condition. In `if !state.fail return 7`,
`fail` names a field and `return` begins the branch. A Boolean parameter
named `fail` can likewise supply the whole condition in `if fail return 7`.
A condition with a multiline body requires that body to start
at the indentation of a child statement.

Use `then` to put one complete statement in the branch. For example,
`if enabled then rows[i].total +%= delta` reads the index and updates
the element only when enabled. The statement has the same scope,
evaluation order and refusal behavior as a one-statement indented block.
A following `else` or `else if` starts at the same indentation as `if`.
A template MUST write its control words and branch separators directly.
It can take a complete condition or a block as an argument.
An `else` on the same line belongs to a value expression or to a
refusal edge, as in `if ready then invoke save(x) else refused`.
On the next line, write `else` followed by one statement, such as
`else data[pos] = value`. Each arm can also have its own indented block.
Use an indented body if the child needs its own block.
[Statement grammar](../../proofs/lean/ViveProofs/Parser/Layout/Emission/InlineSyntax.lean)

In an `if`, `while` or `until` condition, `try` runs the operation once and tests success. `!try` tests refusal. For example, `if try slots.has(cells, pos)` tests occupancy. A logical call such as `if try queue.push_reserved(move item)` supplies only live inputs. If the signature declares `! item`, the original owner is live on refusal. Fresh results are private temporaries, subject to the usual custody and cleanup rules. To name result places, use `invoke`. A scalar output introduced by a `while` or `until` test starts vacant on each visit. Read an output after the loop only if it is live on every exit. For instance, `while try invoke map_drain_next(..)` enters the body with the returned key and value. On refusal it exits the loop with the drain in its declared state. In `if try invoke adjust count input next then add sum next ?`, the call binds `next` before the body reads it. A refusal while computing an operand propagates to the enclosing handler. Core checks both continuations. A fault keeps its ordinary unwind behavior.

A logical statement match over an integer or a byte view requires at least one arm. A `static expand` inside a match repeats its indented arms in row order. See [`selected_default`](../../core/tests/integration/typed_lanes/maps.vive). The final `_` arm is optional. When the selector misses all arms, execution continues after the match with its current places. A result must be live on every path that reads it. A byte match accepts exact quoted byte strings. Matching includes the length and every byte, including embedded zeroes. The first equal arm executes. Empty views match `""`. The view may be mutable. Word and byte matches can give several literals the same arm.

An integer label may be an expression. The match captures its selector
once and evaluates each label only if all earlier arms missed. Use
`1 | 4` to match either literal and `(1 | 4)` to compute their bitwise
OR, which matches 5. The indentation of the match body determines
which lines introduce arms.
[Computed keys and effects](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A signed integer, named domain or integer type parameter can select
a match directly. Each key must fit the selector's type. A signed
literal may be negative, including in a group such as `-2 | -1`.
Integer limits work in the same groups, as in `i8.min | -1`. A shared
reference selects by its value. A Boolean match tests Boolean labels
in order. Both literals (`true` and `false`) or a final `_` cover every
value. A partial statement falls through on a miss. For numeric keys,
convert the selector explicitly, as in `match word(ready)`.
[Signed and nominal examples](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A variant match names each tag once. The compiler reports an unknown or
duplicate tag at its label and a missing tag at the start of the match.
[Payload scopes and diagnostics](../tests/component/test_matching.py)

A selector can be a call, as in `match choose(edit count, key)`. The declared result type determines the patterns. The call runs once and refusal skips every arm. [Variant selector](../../core/tests/integration/source_forms/logical_calls/results.py)

In a statement match, a complete statement after `=>` has the same meaning as that statement on an indented line. This includes space-separated operands, as in `Left(item) => unpack item n`. For example, `Tag => save(edit item)` propagates refusal and continues after the match on success. Write `Tag => return save(edit item)` to exit on success. [Arm layout](../../proofs/lean/ViveProofs/Parser/Layout/Rendering.lean)

<a id="match-values"></a>

A **value match** supplies a new local (`x := match tag`), a typed local (`x:T := match tag`), an existing place (`x = match tag`, `rows[i].rate = match tag`) or an exit (`return match tag`, `fail match tag`). Its selector and matching rules are the same as for a statement. An indexed assignment evaluates its coordinates once, before the selector. If an arm yields, the store updates the selected place, retaining changes the arm made to other fields. A transfer out of the match skips that store. An integer or byte match must end with `_`. A Boolean match covers `true` and `false`, with `_` allowed for the remainder. Cover every variant case or call exit.

A `static for` body can start with `return match tag`. Each arm can use
the current row.

Use `a b := match tag` to bind two results or `a b = match tag` to
update two known places. In either form, a discarded `_` result still
needs common storage and is evaluated in order. With multiple yielding
arms, worker types MUST be determined without consulting discarded
positions in other arms. The worker's inputs, explicit type arguments,
retained results, receiving places and independent defaults can supply
the same types. Otherwise the compiler rejects the match. Pin the
affected call, not just its peer, or assign separately in each arm of
a statement match. A discarded result can still affect conversion,
refusal, edits or dispatch. This rule applies even to a pure worker.
Each yielding arm supplies both values in order
or forwards a single call with both results. For example, an arm can
end in `yield move item, count`. A shared annotation in `a b:T := match tag`
selects one value of type `T` and copies it to `b`, just like an
ordinary [grouped initializer](#update-places-and-branch-on-a-condition).
`_ b:T := match tag` retains that value and uses the ordinary
single-result rules below. When no copy is retained, use the
[typed discard rule](#discarded-match-results) instead.

A value after `=>` supplies the arm's result. In an indented arm, use `yield value` to supply it or `yield match ...` to select it in a nested match. Each path must yield or transfer control. `yield fail` follows the enclosing refusal handler. Write `if done yield value` or `if stopped yield fail` for a conditional exit from the arm. `return` and `fail` take the function's own exits. The destination is resolved outside the match. A new name becomes visible after the match. An annotation or an existing place fixes the receiving type.

Infer each new binding from all the yielding arms. A known integer width or constructor type argument can fill a gap in another arm, including one with its own local bindings. Typed arithmetic keeps its width. For a single integer result, the same rule applies when assigning to a declared type, updating a place or yielding a return or failure payload. Use an integer type supplied by an arm if every independently typed arm can supply it by implicit conversion. Otherwise let the declared destination fill any gaps. An arm that exits without yielding contributes no type. A wider destination receives the completed value. For example, with `u8(n)` in the other arm, `255 +% 1` wraps to 0. Write `word(255) +% 1` to keep the result 256. If the arms leave the type of `.(...)` open, specify it. A later arm can also determine a generic call’s type argument. If changing that type would change an edit, a charge or a checked conversion, pin it on the call, as in `issue<word>(2)`.

If every arm lends an inferred result, the referents must have the same type. That position keeps the selected loan. To read values of different widths, give the destination a scalar type. If at least one arm supplies a scalar value, the other arms can supply scalar loans. The selected operand reads its referent and can widen the value. A tuple reads each such scalar before evaluating the next operand, even if the next call can fail. A call or `await` supplies the entire tuple at once. The match reads the required scalar loans before assigning the values supplied only on success. An output also supplied on refusal keeps its declared destination. For records and arrays, lend in every arm or explicitly copy a copyable referent with `dup`. Every yielding path must satisfy the same destination type and custody obligations. [Example](../SYNTAX.md#get-a-value-from-a-match)

Forwarding all the results of a generic call preserves its input modes.
For example, when two `&u8` loans supply `x:T` and `y:&T`, the call reads
`x` as a byte, borrows `y` and infers `T` as `u8`. If `y` lends a
`u16`, both argument orders infer `u16` and widen the byte.
For `text:bytes`, either `text.len` or `text.stride` supplies a word,
including in arithmetic passed to a call that forwards several results.

For a position with a declared integer destination, Boolean arms can determine an open worker result. If every independently typed peer supplies a Boolean and the remaining operands can take that type, select the Boolean worker and widen its result. For example, with a `word` destination and arms `pick()` and `if p then pick() else true`, both calls can select `pick<bool>()`. An integer constraint, arithmetic or an anonymous integer conversion still needs an integer width.

When a match assigns or returns multiple results, determine the integer widths from corresponding positions across arms. Where that position receives a value, use the referent of a scalar loan when resolving the arms, including a loan from a forwarded call. A forwarded call contributes the result types fixed by its own inputs. Its open type arguments can take their widths from the corresponding positions in other arms. Positions with the same open parameter of one call share a width. If the supplied scalar domains conflict and none admits every alternative, give fresh positions a common type explicitly. If no input, peer or receiving place determines an open result type, specify a type argument even when only one arm yields a value. In an assignment, a declared integer place can supply a missing width for a discarded position linked to it, including a type argument of a discarded record or array. Fixed fields from different arms can jointly determine the type of that product. The temporary allocated for `_` supplies no type of its own. To keep a loan in a fresh position, the arms must determine a compatible referent. If these sets overlap across calls, use the common supplied width of their union before defaulting literals or resolving conversions. A declared destination that requires the exact structure of a forwarded result can fix a type parameter. For example, a destination of type `Cell<u16>` for `Cell<T>` fixes an open `T` to `u16` in the other result positions of that worker. A destination of type `&u8` receiving a loan `&T` similarly fixes `T` to `u8`. A parameter fixed this way, by inputs, by explicit type arguments or by a named place on refusal contributes its result types without linking positions. Compute each selected operand at its width before widening it to the declared result type. The order of edits, reads and publication is the same as for an ordinary tuple. A forward that also writes a named place on refusal keeps that place and its declared width. An explicit `return` or `fail` inside an arm takes its own exit and supplies no type information to the match.

A forwarded call's inputs can equate two open parameters. For example,
passing `Pair<V,V>` to `split<T,U>(row:Pair<T,U>)` links its results
`T, U`. If the first result is discarded, the second can still determine
both widths. A first position that would change that selection still
requires an explicit type argument. Supplying `Pair<V,W>` does not
link `V` and `W` merely because both accept the same integer literals.

The link can pass through a field. Supplying `Pair<V,Cell<V>>` to
the same `split` makes the second result `Cell<T>`. If a retained
`Cell<u8>` fixes that field, the first result is computed with `u8`
even when its discarded position also receives a `word` from another
arm. Widen only after the call. With `Pair<V,Cell<W>>`, that field
fixes only `W`. Pin `V` separately if it would depend on a discarded
peer. For example, `separate<word>(edit paid)` can fix `V` and leave
`W` for the retained result.

A single parameter can also be fixed by a nested input. Passing
`Pair<V,Cell<V>>` to `fixed<T>(row:Pair<T,Cell<u8>>)` fixes `V` to
`u8` and therefore fixes `T` to `u8`. Passing `Pair<V,Cell<W>>`
fixes `W` to `u8` but leaves `T` linked to `V`. A wider peer at a
discarded result cannot select `V` in the second call.

A scalar expression can fix the workers in that expression before
its result widens. It does not settle a worker in a different field
of the same constructor. For example, in `Wrap(k +% 1, .(1, ..))`
the first field cannot pin a method supplied by `..` in the second.
If the width of that method would depend on a discarded match's other
arm, name its type argument where the method is supplied.

Reordering disjoint arms MUST keep the specialization. Suppose one
worker returns `T, T, Cell<U>`, another returns `T, U, Cell<U>` and
a third arm yields `u8(1), true, Cell(4)`. Both workers have open
integer parameters. The first links the two scalar positions, so the
second position takes `u8`. The second worker links that position
to the field of `Cell`. Both calls therefore select `<u8,u8>`.
If the third arm instead starts with `.(n)` and no typed peer
or destination supplies a numeric type, name it, for example
`u8(n)`. Give explicit type arguments and compatible peers to
select wider workers. See the [linked result example](../../core/tests/integration/source_forms/logical_calls/results.py).

In a match that infers a tuple, each record or array position first contributes its independently determined fields. These can fix type arguments shared with other results of a forwarded call. A type parameter in a written type argument, operand or receiving place belongs to the enclosing declaration even if a worker parameter has the same name. Each scalar occurrence of a fixed argument can widen independently. Linked scalar positions can also determine a field left open by the arms, before literals take their default types. When their supplied domains conflict, the receiving positions must agree on a fallback type. Otherwise specify a worker type argument. A discarded record or array must have a common storage type. Its fields cannot select a worker in another arm. A declared scalar can supply a missing conversion type even when a discarded field contains an untyped literal. Resolving that conversion preserves the types supplied by other fields of the product. A slice, view or container such as a buffer can likewise determine its element type. Records, arrays, slices, views and containers need a common type at each result position, including loans to them and positions discarded with `_`. Use explicit type arguments when the common fields are underdetermined. If different arms need different types for a discarded result, put each assignment inside a statement match. [Tuple and field example](../../core/tests/integration/source_forms/logical_calls/results.py)

A field or indexed element contributes its stored type even when the arm
constructs the record or array. This also applies inside a conditional
in a tuple, in either arm order.
For `record Cell<T> amount:T` and an identity function `id<T>`,
yielding `Cell(id(255 +% 1)).amount` or `[id(255 +% 1)][0]` opposite
`u8(7)` produces the word 256. A generic accessor
`fn read<T>(v:Cell<T>):T => v.amount` can receive that peer's width.
`read(Cell(id(255 +% 1)))` then selects `id<u8>` and yields 0.
[Worker selection in a match](../../core/tests/integration/source_forms/logical_calls/constructors.py)

A tuple can read from a fresh owner in any arm. For example, if
`lend` returns a reference to its input,
`yield lend(owner.from(17))[0], rates[i]` reads 17 first. The
temporary owner is released when the arm yields the two values or
the lookup of `rates[i]` refuses.
[Tuple example](../../core/tests/integration/source_forms/logical_calls/results.py)

A guard can test several predicates in order, as in `guard start <= end, end <= src.len else short`. The first false predicate takes the named refusal edge. Effects from earlier predicates remain observable. A failure while evaluating a predicate follows its own continuation. For example, `2 | 5 | 6 => return 1` selects one result for three color-space identifiers, and `"Blob" | "Boolean" => return 1` classifies either type name. The subject is evaluated once, the first matching arm runs once, and the default occupies its own arm.

Conditions in `if`, `while`, `until`, `where` and `guard` require `bool`, as do operands of `!`, `&&` and `||`. A shared `&bool` supplies its value when the operand is evaluated. A scalar receiver reads an explicit loan expression at the same point as a named loan, [before any later operand edits its origin](../../core/tests/integration/source_forms/logical_calls/native_values.py). Write `n != 0` or `n == 0` to test an integer. Each reached operand is evaluated once. A predicate or a choice between two Booleans infers `bool` in an untyped local. A structural integer that admits 0 and 1 can receive a Boolean as 0 for false or 1 for true. This applies to predicates, places and a call’s sole fresh result on success. To use a Boolean in a nominal integer domain, write a conversion such as `Code(ready)` or `Code(x > 0)`. `if !ready()` negates the returned Boolean and propagates refusal. `if !try ready()` tests for refusal.

`guard i < limit` propagates refusal when the test fails. An active
[refusal handler](#release-owners-on-refusal) can recover into success.
`guard i < limit else exhausted` sends failure to a local label.
`guard i < limit -> inside, exhausted` names both successors. Checked
assignment publishes its destination after the right-hand side succeeds,
including when the destination occurs in the expression.

### Select word arithmetic and floating precision

In call position, `word`, `u8`, `i8`, `u16`, `i16`, `u32`, `i32`,
`u64`, `i64`, `f32` and `f64` denote built-in conversions. An unqualified
function or closure cannot use one of these names. A qualified function
keeps its full name. A parameter or result named `word` is legal, and
`word(word)` converts its value. Names are case-sensitive.

Declare the default type for unannotated places with `places: Type`.
Write the directive in the family or loop. For example,
`places: Lane` assigns the selected type `Lane` to unannotated
places. `places x:Lane` assigns it to `x`. Select the arithmetic
policy separately, as in `arithmetic checked`.

A vacant local such as `let count` uses the applicable `places`
type or defaults to `word`. In `let left right:u8`, both places
have type `u8`. In `let left, right:u8`, `left` uses its own default.

Parentheses in a `family` or `fragment` header and in the arguments to
`instantiate` or `expand` allow line breaks. The indented definition starts after
the closing parenthesis. Within a template or namespace, a continuation
inside parentheses can start at any column. Its first word remains an operand
even if it spells a file directive. A leading `|` in the group is the
bitwise operator and the following names retain their bindings.
A private column inside an argument such as `Fee_{i}::Rate` MUST
keep its binding when the argument continues on another line or
supplies a syntax input to a helper.
Close each group even in an unused template. An unfinished group reports
`S_SYNTAX` at its opening row. In an assembly body, only source
selectors and fragment calls open groups. This holds for instructions
supplied by the caller or the fragment. A literal such as `.byte '(`
leaves the next declaration visible.

`instantiate Name args` emits the declarations of a family. Its functions
use the mode in effect at their definition sites. Instantiation leaves the
caller's arithmetic policy unchanged. An operand called `wrapping` is an
ordinary argument. [Source examples](../../core/tests/integration/source_forms/logical_calls/families.py)

Logical procedures use checked word arithmetic by default. A file can select `arithmetic wrapping` or `arithmetic checked` for logical procedure bodies in its scope. The setting applies to unary minus, addition, subtraction, multiplication and shifts, including compound assignments. At width `w`, wrapping operations reduce the result modulo `2^w` and shift counts modulo `w`. The same policy applies to procedure-local static arithmetic and computed set members. In a `[wrapping]` procedure, `static step := u8.max + 2` yields 1. A restricted range must first convert to an unrestricted representation to wrap. Declaration-time constants use checked arithmetic by default. The explicit wrapping operator forms retain their meaning in either setting. Division by zero, byte bounds, call outcomes and ownership keep their existing checking rules. An imported procedure follows the setting in its own source file.

A logical procedure can update a writable local, field, indexed element or field of an element with a numeric operator. For example, `total *= scale + 1` multiplies `total` by the entire sum. It evaluates the indices once from left to right, reads the selected value, evaluates the right operand, then writes the result at the saved indices under the ordinary type and arithmetic rules. A refused read skips the right operand. Refusal preserves earlier effects and does not publish the replacement. Whitespace calls begin with a named operation and separate operands. In a static body, `invoke {op} {value} out ?` substitutes the target and operand before call resolution. [Update grammar](../../proofs/lean/ViveProofs/Parser/Layout/Emission/Update.lean)

A numeric update MUST include its operator and `=` in the statement.
A template argument or static row can select the place and the right
operand. [Example with selected places](../../core/tests/integration/source_forms/logical_calls/families.py)

The statements `place++` and `place--` apply the compound assignment
`place += 1` and `place -= 1`, respectively. The two signs are adjacent.
Each statement evaluates the place once and uses the current arithmetic mode.

A call assignment such as `slots[i] .= advance(step)` saves the indices and supplies the selected value as the first argument of the direct call. It assigns the result back to that place on success. Edits made while evaluating later arguments survive a refusal. [Source locations for saved indices and operands](../../proofs/lean/ViveProofs/Parser/Layout/Updates.lean)

A header can pin the body to `[checked]`, `[wrapping]` or `[trap]` immediately after its name, type parameters and optional `cold`. For example, `pub fn next [wrapping] (n:word):word => n + 1` returns zero for the largest word. The override applies to that procedure, including its lexical closures, and leaves subsequent procedures alone. It has no ABI effect. The [batch editor](../EDITING.md) preserves the resolved mode when moving a procedure between files.

`arithmetic trap` and `[trap]` use the same integer widths and checks as checked arithmetic. Overflow, a zero divisor, an invalid shift or a failed integer conversion causes a [Core fault](../../core/spec/SPEC.md#vc-001). Explicit wrapping operators still wrap. The policy applies to the operation after its operands are evaluated. Calls use their own policies. Bounds checks, guards and ordinary callee refusals still follow the enclosing refusal handler. A fault bypasses that handler and unwinds the call stack. Earlier writes to borrowed storage remain visible.

A logical frame can use `+`, `-`, `*`, `/` and unary `-` on places declared `f32` or `f64`. Both binary operands have the same precision. Each operation evaluates at that precision, including intermediate results. Write `sqrt(x)` for the square root and `fma(a, b, c)` to compute the exact product of `a` and `b` plus `c` with one rounding. Each argument is evaluated once from left to right. The inputs and result have one floating precision. Decimal operands take that precision, or default to `f64` if no operand or receiving place specifies it. Assignment between floating places copies the bit pattern, including the sign of zero. The `.bits` property on a floating place returns its representation as a word. For an unsigned word, the numeric constructor invokes the conversion for its lexical arithmetic policy. A floating value may be returned directly, including from a single-expression body. A tuple assigned to declared floating places snapshots its right-hand operands before publishing.

Outside `static` and ambient formulas, the operands of `+`, `-`, `*` and
`/` determine whether the operation uses floating arithmetic. A
`min`, `max`, conditional value or unconstrained generic result
inferred from whole literals can take a floating peer’s precision.
With `fn id<T>(x:T):T => x`, `min(7, 7) / 2` and `7 / id(2)`
have only whole operands. Both give the integer 3 and need a
conversion to enter an `f32` result.
For that result, `min(7.0, 7) / 2` and `.(7) / 2` give 3.5.
`.(7 / 2)` converts the integer quotient and gives 3.0.

A parameter `T:float` accepts `f32` or `f64`. A public or private function
can combine several floating parameters with other type parameters.
Arithmetic, comparisons and extrema on `T` use the caller’s precision.
A transparent alias such as `type Sample<T> = T` keeps that precision.
Decimal literals and each step of a closed `static` expression round
at the selected width. When inferring a generic call, constructor or
array, a declared destination or a typed operand fixes the precision
before a decimal computation defaults to `f64`. That operand may itself
be a computed value whose precision comes from the caller's floating
type parameter. A nested generic result inferred from literals can take
the same precision. With no other context, a decimal with a point or
exponent supplies the `f64` default for whole decimal literals of the
same type. A `:float` bound and whole numbers alone leave the precision
open, even when an alias names the result or several calls share a
parameter. Inference preserves evaluation order.

Given `fn first<A,B>(r:Pair<A,B>):A`, the second field cannot choose
the numeric family or precision of an independent first field. In
`f32(first(Pair(9.5,true)))`, `A` is `f32`. In
`f32(first(Pair(9,37.5)))`, the unconstrained `A` is `word`.
For a stored `r:Pair<f64,bool>`, `f32(first(r))` converts the result
of the `f64` call. If `fn make<F:float>(n:word):Pair<F,bool>` returns
an open first field, `f32(first(make(9)))` selects `F=f32` through it.

`T.from_bits(raw)` imports an exact encoding. At binary32 it refuses
a word with nonzero upper bits. `T(x)` converts an integer or float
to the selected precision. Under strict arithmetic, the type of `x`
can itself be a parameter with bound `integer` or `float`. An integer
rounds once, even in a nominal interval without a bit width.
A float of the same precision keeps its bits.

In a logical function, an explicit integer conversion `I(x)` accepts
a float. It truncates a finite value toward zero and checks the resulting
integer against the bounds of `I`. This includes named domains and
specializations of `I:integer` and `F:float`. Both zeros and magnitudes
below one become zero, which must also fit. NaNs, infinities and
out-of-range results refuse. Under `[trap]` a failed conversion faults.
The operand is evaluated once. The conversion reads its encoding and
neither uses the host rounding mode nor changes floating exception flags.
Use an explicit conversion for each floating value assigned to an integer field.
[Integer conversions](../../core/tests/integration/ieee_bits/float_int_issuer.vive)

A `with ambient` block uses the native thread’s floating-point environment for `sqrt`, `fma`, binary `+`, `-`, `*`, `/` and the six comparisons on concrete `f32` or `f64` operands. Grant ambient authority to the file that contains the block. Each operator invokes a private leaf in source expression order. Nested control flow inherits the mode. Leaving the block restores the enclosing mode, and calls use the callee’s lexical mode. Conversions, unary negation, explicit `fp.*` and integer arithmetic each follow their own operation rules. Disable contraction in the target compiler when separate rounding matters. [Operators and grant](../../core/design/ieee/README.md) · [Nested example](../../core/tests/integration/ambient_f32/policy.vive)

`f32(x)` and `f64(x)` convert the value of a word, fixed integer, integer range or concrete float. A transparent alias of the destination precision also names the conversion. The source integer type determines its signedness. Converting to the same floating precision copies every bit. The operand is evaluated once. A bare decimal rounds directly at the requested precision during compilation. A floating expression without a fixed precision takes the conversion target, including a static expression or a generic call with an open result type. A typed operand fixes the precision of its arithmetic. Integer arithmetic keeps its own domain. Ordinary conversion rounds to nearest with ties to even, including the magnitude of the most negative signed integer. Under ambient policy a runtime conversion between different types invokes the corresponding native leaf with the module's grant and observes the current floating environment. [Typed conversions](../../core/tests/integration/ieee_bits/check.py)

The built-in `min` and `max` accept two or more operands. Each call with
additional operands expands from the left. For example, `min(a b c d)`
expands to `min(min(min(a b), c), d)`. Each binary call uses the ordinary
promotion and selection rules below. A refusal stops evaluation before
the next operand. A fragment can use `min` and accept a syntax argument
such as `` `min` `` for the caller's procedure. Each declaration is
resolved in the scope that supplies its name.

Integer `min(a,b)`, `max(a,b)` and `if test then a else b` use the
common integer type of `a` and `b`. A bare literal must fit that type.
Two literal operands can take the receiver's type. Without a receiver
they use `i64` if either is negative, otherwise `word`. A typed
operand fixes the width of a literal expression in the other position.
This includes nested selections whose values are all literal expressions.
For `x:u8`, `min(255 +% 1, 2, x)` evaluates the sum at eight bits
and selects 0. A call to `` `min`(a,b) `` keeps the declared result type.
The selected value can widen afterward. For `x:u8`, `max(x, 255) +% 1`
always yields 0. A conditional evaluates only the selected arm.

When no integer arm supplies a common type, an `if` can use a declared
integer destination that admits the full domain of every arm by implicit
conversion. With `a:range<0,31,u8>` and `b:range<16,99,u8>`,
`v:u8 := if p then &a else &b` copies the chosen value. A Boolean arm
requires a domain that admits both 0 and 1. A nested choice with a
common operand type keeps that type before widening.
When two inner scalar loans lack a common supplied value type,
a bare numeral or open call in the outer choice leaves the width
unresolved. Declare an integer destination or supply a typed peer.
A match yielding `if p then a else b` accounts for both ranges when
choosing a width for another arm. Given `fn issue<T>(edit fee:word,x:T):T`,
suppose the other arm yields `issue(edit fee, .(n))` and the match
result is declared `u16`. The call uses `u16` in either order of the
nested arms. To select a narrower worker and its checked input, write
the type argument on the call.
A proposed width must also admit every nested alternative. In an
inferred match, a later typed arm can supply the common width. In
`if p then b else (if q then true else 17)`, the range of `b`
excludes 0. It cannot supply the other arm's width even though
it admits 17. With the same `u16` destination, `issue` still uses `u16`.
[Conditional snapshots](../../core/tests/integration/source_forms/logical_calls/scalars.py)

An extremum evaluates both operands once, in source order.
A later operand can give a type to an anonymous conversion inside a generic
result. If `first` returns the first field of `Row<A,B>`, then
`max(first(Row(.(x), u8(1))), 16777217.0, f32(1.0))` converts `x` to
`f32` and rounds the decimal to 16777216. The tag field keeps its `u8` type.
For `p:bool`, `max(max(p, !p), 7, u8(x))` selects at `u8`. A Boolean
operand, including a field or array element, leaves the integer width
open. It supplies 0 or 1 when the domain admits both. Replacing `u8(x)`
with `.(x)` requires an integer destination or a typed integer operand.
A separately bound `q := max(p, 7)` has already defaulted to `word`,
so `max(q, .(x))` has a typed peer.
For `p:bool` and `x:u8`, `min(p,-1,x)` requires `-1` to fit in `u8`.
Use `min(p,-1,i64(x))` to select a signed result. For `x:i8`,
`min(p,-129,x)` needs a wider range, as in `min(p,-129,i16(x))`.
In `max(.(x), p <<% 8, u8(9))` the last operand selects eight bits,
so the wrapping count of 8 reduces to zero. Even a typed shift count
cannot fix the width of the shifted value. Nor can that value fix
the width of the count. For an identity function `id`, both
`1 <<% ~id(.(x))` and `1 <<% -id(.(x))` lack a conversion target.
`k:u8 := ~(if p then p else id(.(x)))` supplies a width before the shift.
The selected width also reaches a literal field through nested generic calls.
For example, `min(first(id(.(255 +% 1, u8(1)))), p, u8(2))`
wraps the sum at eight bits and selects 0.

Floating comparisons require operands of the same precision. Under ordinary
arithmetic, signed zeros compare equal. If either operand is a quiet or
signaling NaN, only `!=` is true. Thus `!(a < b)` and `a >= b` differ
for an unordered pair.

`min(a,b)` selects `b` exactly when `b < a`, and `max(a,b)` selects
`b` exactly when `a < b`. A float operand or destination supplies the
precision of decimal literals. Ties and unordered pairs preserve the first
operand's exact bits. Quote or qualify the name to call a declared
procedure, as in `` `max`(a,b) `` or `ops.min(a,b)`. Ordinary
comparisons and extrema operate on encoded bits and leave floating-point
flags unchanged. In ambient arithmetic, comparisons and the private
`min_first` and `max_first` leaves observe the caller's environment.
[Ordinary comparisons](../../core/tests/integration/ieee_bits/order.vive) ·
[Ambient comparisons and flags](../../core/tests/integration/ambient_f32/wide.c)

Append `ambient` to a file's word policy to select the same floating
operators for subsequent logical bodies. The complete policies are
`arithmetic checked`, `arithmetic wrapping`, `arithmetic checked ambient`
and `arithmetic wrapping ambient`. A procedure pin such as
`[wrapping ambient]` sets both choices for that body and its lexical
closures. Use `[checked]` or `[wrapping]` to select ordinary floating
arithmetic in a procedure, or write another file directive to change
the policy for subsequent procedures. A declaration family uses its
defining policy, and its caller resumes the prior policy after the
instantiation. A fragment uses its expansion site's policy. The editor
pins the complete policy when moving a procedure between files. The
native grant still belongs to the module that emits the ambient operation.
[Family example](../../core/tests/integration/packages/ambient/formulas.vive)

In a logical expression, write a floating decimal with a fractional part or exponent, such as `0.98` or `5.89e-3`. A floating destination, operand or parameter selects the precision. An unannotated floating decimal local defaults to `f64`. A whole base-ten literal also takes a concrete `f32` or `f64` precision from its target, peer operand, known parameter or typed column. Hexadecimal words and arithmetic with only integer operands follow the integer rules. An ambient formula uses its declared precision even for a whole base-ten literal. The compiler rounds the exact decimal once at that precision to nearest with ties to even. Underflow is gradual, overflow yields signed infinity and `-0.0` preserves its sign. The native caller’s rounding mode applies to subsequent ambient operations. [Floating literals](../../core/design/ieee/README.md) · [Literal cases](../../core/tests/integration/ieee_bits/check.py)

A typed floating operand can also set the precision of a generic call
used as another operand. With `fn id<T>(y:T):T => y` and `x:f32`,
both `id(0.1) + x` and `fma(id(0.1), x, 1)` round the literal
directly to binary32. In `id(id(0.1) * 2) + x`, the nested
argument and its product also use binary32. An explicit argument for the result’s type
parameter fixes the call’s precision. A typed input also fixes it when
the input and result share that parameter. For example, `u8(id(x + 0.5))`
adds at binary32, calls `id<f32>`, then converts its result to `u8`.
[Inferred precision](../../core/tests/integration/ieee_bits/literals.py)

Use `static(expr)` in a logical procedure to evaluate a floating
expression at compile time. Use whole or fractional decimal literals,
parentheses, unary minus, binary `+`, `-`, `*` and `/`, `sqrt(x)` and
`fma(a, b, c)`. Each literal or operation rounds to the context's
precision, nearest with ties to even. A fused multiply-add rounds once.
For example, `static(7 / 2)` yields 3.5 and `static(sqrt(2))` yields
the nearest value to the square root of two. The expression
`static((16777216 + 1) - 16777216)` yields zero in `f32` and one in
`f64`. The expression cannot read a variable or invoke a declared
procedure or constructor.
The result has the same native behavior as a literal. It raises no
host floating-point exceptions and adds no rounding-mode requirement.
Ordinary and ambient operations around it retain their own policies.

### Construct a native object at its address

With a [region grant](../../core/design/packages.md#keep-one-value-at-a-stable-address),
`extern region fn … = initialize via producer` constructs the result at
the supplied address. Edits and borrows of result fields inside the
producer refer to that storage. The producer borrows one seed and returns a
fresh mobile value with an implicit disposer. The location must be
vacant, exclusive and disjoint from the seed. Success returns the
disposer. On refusal or fault there is no resident to dispose of.

### Edit a native object at its address

`edit region<T>[address] as item -> result?` evaluates the address once.
Keep each identifier in the selected store or region type in one token.
The caller grants exclusive access to an initialized, aligned `T` for the
duration of the block. The declaring module must have a native region grant.
The compiler lifts the body to a worker taking `edit item:T` and the
enclosing places it uses. A private `extern region fn … = edit via` adapter
passes the original storage pointer to that worker. Named outputs, captures
and refusals follow the indexed edit rules. The original owner retains
its payload across both ordinary exits. A terminal fault destroys
the live payload and installs an empty value at the same address
before the fault propagates. A worker that can fault requires a
[structural empty value](../../core/design/packages.md#edit-a-live-resident).

Both edit forms have the same control flow. To compute a fresh output,
name it after `->`. To leave the enclosing function, use `return` or `fail`.
[Live pin example](../../core/tests/integration/packages/native_services/client.vive)

### Edit one indexed resident

The head `edit rows[i] as item -> score?` opens the selected item
for exclusive editing. The collection supplies its element type. Name the
whole item with `as item`, its direct fields with `as item(..)`, or selected
fields with `as item(a b)`. Write named outputs after `->` if the call has
results. Referenced enclosing places are captured as in a local function.
Direct paths and aliases into the same disjoint sibling of an enclosing
record share one capture. The storage root uses the same binding as an
indexed read. If a fragment declares a collection named `read`, then
`edit read[i] as item?` selects its own collection even when the caller
also has a `read`. A fragment-local name, including a name with
a static suffix, can bind the resident. The name stays private to that
expansion. Field visibility and the ordinary edit permissions still apply.

Evaluate the index once before dispatch. A missing, vacant or out-of-range
position refuses before the block runs. `yield value` supplies the named
output and continues after the block. Multiple outputs take positional
values in declaration order. Falling through succeeds with the outputs
already live. `yield fail` refuses the edit. Local refusal follows the
`?` or `else label` in the head.

`return` and `fail` take the enclosing function's or closure's own exits.
They can cross several nested edits. Each edit closes its scopes and
restores its resident before the caller publishes the selected exit.
If an arm returns a captured owner with `return move job`, a local yield
can leave `job` live or move it into a named output with `yield move job`.
When those exits are the only moves of `job`, a missing resident or
local refusal leaves it live. Completed edits to a live capture persist.
When an edit can leave the function, any borrowed payloads it carries
must share [one exact view](../../core/spec/SPEC.md#positions-tied-to-one-or-two-views).
A nested value match has its own `yield` destination.
The resident retains completed edits on both exits. Fresh outputs
become available on success. The ordinary
[indexed editor](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child)
checks the places and exits. [Syntax](../SYNTAX.md#update-a-stored-record)
and [checked example](../../core/tests/integration/source_forms/logical_calls/places.py).

### Open records and borrow their fields

An opaque record can name a sibling file that implements additional operations on its fields. In `row.vive`, write `pub opaque record Row open in edit-row.vive value:word`. In `edit-row.vive`, use `pub import row (Row)` to re-export the type. The sibling can publish operations that construct, open or edit `Row`. Importing `row.vive` alone loads just the original implementation. The grant applies to declarations authored in the named sibling of the same package, including a local anchored position, when the record is in the compilation scope. It imports neither file. Imported declaration families, clients of either file and equally named files elsewhere retain ordinary caller permissions. The stem must be a `CORE-NAME`. [Package example](../../core/tests/integration/packages/import_files.py) · [Core visibility rules](../../core/spec/SPEC.md#named-frames-and-private-representations)

To share a private procedure with one sibling, add `open in` after
the procedure name and any type parameters. For example, `row.vive`
can declare `fn adjust open in edit-row.vive (x:word):word => x +% 1`.
To call `adjust(x)`, the sibling must import `row.vive` directly
or transitively. The two headers must originate in the named files.
An ordinary local or public binding takes precedence. If the lookup
needs a grant and two imported helpers grant the same name, the
call is ambiguous.

<a id="transparent-type-aliases"></a>

Every parameter of a transparent `type` alias **MUST** occur in its
target after recursively expanding transparent aliases. A nominal type
retains its name and arguments. Its stored fields do not determine
whether an alias parameter occurs. This rule applies at declaration,
including to unused, private and imported aliases.
For example, `type Tag<I> = word` is invalid. An operation can take
`word` and request a type argument explicitly. For a distinct tag,
declare a record or variant such as `record Tag<I> value:word derive copy forget`.
[Core storage](../../core/spec/SPEC.md#vc-007) · [Update a draft](../../docs/migration.md)

With `type Fixed = T` and `type Both<T> = Pair<Fixed,T>`, the first
argument of `Pair` stays the type named by `Fixed`. Only the second
takes the argument supplied to `Both`. A [reference alias](../tests/component/test_module_lexical.py)
such as `type Loan<T> = &Both<T>` preserves the shared loan and the
types of the fields reached through it.

Use `pub` to export a type name. For example, `pub opaque Handle` exports a [nominal host type](../../core/spec/SPEC.md#vc-004) with no source fields or type parameters. A body can use records, resources, variants and transparent aliases declared later in the file. An alias preserves the target’s permissions and constructor defaults. The declaration separately controls access to its representation. With `pub opaque record Meter read stamp:word secret:word`, a caller can read `stamp` but cannot write fields, inspect `secret`, construct a meter or unpack one. For a `pub resource`, the defining file controls construction and settlement. Clients can construct and match a `pub variant`, only match a `pub sealed variant`, and do neither with a `pub opaque variant`.

A record or resource header with no fields may introduce an indented block. Keep layout and origin modifiers on the header. Each field line must contain one or more complete typed groups. Put the `derive` clause on the header or on the last line of the block. The next unindented declaration ends the block. A declaration keyword at the start of a field line must carry its own type, as in `record:word`. Field order, permissions and layout are the same as if the lines appeared in order on one header.

Choose a record's permissions independently of its layout. For example,
`pub record Point repr C x y:word derive copy forget` requests C layout
and both value permissions. Every field must admit each request. The
declaration order and optional alignment determine the physical layout.

A record, resource or variant case can give a field group a signed
integer, a typed primitive integer literal or an integer-valued built-in
scalar member as its default.
The value must fit the resolved type of every field in
the group, following the rule for an input default. A generic declaration
must resolve every defaulted field to a known integer domain at the
declaration. Given `type Narrow = i8`, `delta:Narrow = -1` has
the signed eight-bit domain. A field of unconstrained type `T` needs a
caller-supplied value. For example, with
`record Span repr C first:word stride:word=1 count:word derive copy forget`, write
`Span(start, count: n)` to supply the required fields and use a unit
stride. A positional prefix can precede named fields in declaration
order, even when every field is required. Every field left out must
have a default. `T()` and contextual
`.()` work when every field has a default.

With `T(..)`, required fields come from visible places and optional
fields use their declared defaults. `T(..row)` takes each field from
`row` if present and applies defaults for missing fields. A named
override takes precedence. `T(..0)` supplies explicit zeros.
Imported types preserve their constructor defaults. Emitting a type,
static table or code family declaration as Core text also preserves its
public visibility. Constructor defaults and explicit
`derive zero` initializers remain independent. Deriving an empty value
leaves existing procedure names available. The generated constructor may
be used through the type's zero initializer only. It adds no procedure
name to the lexical scope of the defining file or its callers.

In a record, resource or variant case, the declaring file's preceding `places: T`
supplies the type of an unannotated final field group on the header or
an indented line. For example, with `places: word`, `record Span tag:u8
base count` expands as `record Span tag:u8 base count:word`. An explicit
annotation supplies the type of its whole group. To share a generic
field type, write `places<T>: T` before `record Pair<T> left right`.
Named defaults in
`signature:` and `places name:T` apply to procedures only.

A record, resource, host type, variant, packed layout or type alias can
quote its name. For example, ``record `slot-box`<T> value:T`` declares the type
of ``item:`slot-box`<word>``. Backticks can also enclose a type
parameter or a single name in an imported type path. Quoting preserves
the name’s identity, scope and permissions. Built-in type names remain
reserved.

A typed or selected field can use a quoted name. For example,
``record Row `else`:word`` declares the field read by `` row.`else` ``.
If `src.value` is a grouped input of type `&Row`, `` &src.value.`else` ``
borrows the same field from that input.
Quotes also work on typed variant payloads and packed fields.

Quote hyphenated names after `paired`, `anchored Type via` and
`dispose via`. Other field names allow either spelling. For example,
``paired `left` right`` retains the origins in that order. Backticks
around a `dispose via` worker preserve its defining scope. The symbols
after `allocator c` and `dispose c` may be quoted and must still be valid
C names. Quoting grants no authority to call a provider.

In a family, write `dispose`, the optional `clobbers_fp` qualifier
and the choice of `via` or `c` in the declaration. A supplied operand
selects one complete worker or C symbol. It keeps the caller's scope
even on an opaque resource.

A place record can share an explicit type across consecutive fields. In `record Address repr C base count next:word tag:u8`, the first three fields are words in the order written. The same form works in resource declarations. It uses no place defaults and preserves constructor arguments and native layout. Leading `read` and `order` markers apply to every field in that group. A readable field of an imported private type is also readable through an indexed element. Such a projection preserves the declared type arguments and grants no right to write, construct or unpack the record. After the first bare field name, a marker or layout keyword such as `read` or `paired` names another field in the group. Quote a marker at the start of a group or `derive` anywhere in a group to use it as a field name. For example, ``record Flags read `read` `derive` end:word`` declares three readable word fields. A selection such as ``flags(`derive` end):Flags`` uses the same field names. A field named `else` can be read as `page.else` or borrowed as `&page.else`, including within a longer path. [Core field names and grouping](../../core/spec/SPEC.md#records-and-recursive-storage)

In a record, resource or variant case, `..Fields:u8` declares a group of byte fields at that position. Name an earlier or imported static table or code family and supply the type. The labels come from the first table column or the family’s member names, in declaration order. The collection must be unambiguous and each label must be a valid field name. A template selects a literal name from its defining file or its own generated siblings. In `..{Keys}:u8` an argument for `Keys` selects the collection where the argument was supplied. Ordinary field markers, scope and uniqueness rules apply. Reordering the labels changes both the positional constructor and the native layout. [Pixel encoder](../../core/examples/byte_pixels.vive)

A typed child in a place record may name projections of its direct fields. Parenthesized field selections and `derive zero(...)` entries can span lines. The next field or declaration starts after the group closes. In `record Page repr C bounds(start limit):Span tag:u8 derive copy forget`, `page.limit` and `page.bounds.limit` identify the same storage. Write `bounds(*):Span` to select the direct fields of `Span` readable where `Page` is declared. A newly readable field can conflict with another name on `Page`. Renaming an unreadable field leaves the selection unchanged. Each caller still needs permission for the full path. Use an explicit list when the parent should expose a fixed set of names. The named child must resolve to a product that declares each listed field. The selected names must be unique across the parent's stored fields and selections, including unused selections. Reads, edits and escaping loans use the full path, including through an indexed parent. Constructing or enumerating a `Page` uses the stored fields `bounds` and `tag` in declaration order. When a call or constructor takes `..page` as its source, a target input named `limit` selects `page.bounds.limit`. A constructible public parent exports these selections. An opaque parent's `read bounds` grants access to `page.bounds` without exporting the short name `page.limit`. Its clients can use `page.bounds.limit` or forward `..page.bounds` when `limit` is readable. Moving `limit` to another child redirects existing reads, writes and loans even if the stored fields and native layout stay the same. A compatible revision must preserve the child each public selection names. [Pinning `Page.type`](../../core/design/packages.md#pin-a-public-promise) checks that mapping. [Package case](../../core/tests/integration/packages/import_types.py) · [Executable cases](../../core/tests/integration/source_forms/logical_calls/members.py)

A borrow can be bound or returned as a value. In `needle := &key`, the frontend infers the reference type from the local place. In `return &visit.key`, the declared result supplies the reference type and the Core checker verifies its loan origin. A field read such as `tag := bucket.hash` reads the scalar value. A writable field can receive that value directly. For example, `p.serial = other.serial` reads through `other:&Packet` and updates `edit p:Packet`. To assign a borrow such as `dst.loan = &src.value` to an anchored record, the source must satisfy the field’s declared origin. Field visibility and the right to duplicate the value come from the record declaration. An explicit local reference type can supply the field type when the declaration lives in an imported module. A private record anchored to an immutable view can own several positions on that exact view alongside ordinary stored state. The checker validates each field’s origin on both construction and destructuring.

Given `opaque record Row anchored bytes at:word data:bytes`, a function
with inputs `src:bytes, row:Row@src` can read `row.data.u16be[@row.at]`.
The offset is in bytes within the stored window. The window keeps its
original backing even if the record is nested inside another position.
See [positions tied to views](../../core/spec/SPEC.md#positions-tied-to-one-or-two-views).

An inferred local keeps a shared reference. With `src:&i16`,
`held := src` lends the same place. Naming a returned reference
preserves its lender. Inferred tuple elements, value matches, fragment
captures and private results follow the same rule. A choice between
two references to the same type keeps both possible lenders and
evaluates only the selected arm. With a scalar value on one arm and
a reference to that scalar on the other, the choice supplies the
scalar in either order. The referent can supply a conversion target
to the other arm, even inside a generic function. With `T:integer`,
`x:T`, `y:i64` and `hold` returning its input loan,
`saved:T := if p then &x else hold(.(y))` reads `x` or checks that
`y` fits `T` and copies it. For a nominal value and a loan, explicitly
lend the value with `&` or copy the referent if its type permits copying.

When a destination has scalar type `T` and the source has type `&T`,
the assignment reads the referent. With `src:&i16`, `saved:i16 := src`
takes a snapshot. After the last use of the loan, an edit to the
original place leaves `saved` unchanged. `fn snapshot<T>(r:&T):T => r`
requests the copy through its result type. A scalar read preserves
the referent’s written type arguments for later generic calls.
An integer local, logical result or read-only argument
can widen the copied value when its domain contains every value of `T`.
A scalar value input reads `&place` at that operand. The place can
be a name, a field or an indexed element. A generic read or `val`
input infers the scalar type from a shared loan. With `n:&u8` and
`fn sum<I:integer>(a b:I):I => a +% b`, `sum(n, 1)` and
`sum(&n, 1)` use `u8`. In `sum(n, u16(1))`, the sum uses `u16`.
A reference input keeps the loan live through the call, including
when it supplies the referent type for a nested call. Reading a
value leaves any other live loan in force.
[Read before a later edit](../../core/tests/integration/source_forms/logical_calls/scalars.py)

In an expression call, a detached physical input takes the same
snapshot. For a physical method taking two Boolean values,
`fee(&bit, flip(edit bit))` supplies the earlier value first.
A complete physical `invoke` binds the declared frame slots.
An explicit edit or move names the caller’s place.

A call that returns a fresh shared scalar reference can supply
its referent in these positions, including a scalar destination,
generic field or array element. With `fn hold<T>(x:&T):&T@x => &x`
and `v:u8`, `sum(hold(&v), 1)` wraps in `u8` before widening
to a `word` result. Use `sum<word>(hold(&v), 1)` to add in `word`.
With shared inputs `x y:&u8`, `sum(if flag then x else y, 1)`
adds in `u8`. It also adds in `u8` when the arms call `hold(x)`
and `hold(y)`. Only the selected arm is evaluated.
A reference destination receives the loan. For example,
`r := if flag then hold(x) else hold(y)` keeps the selected loan.
Core checks its possible lenders when the loan escapes.
For example, `field(&box)` can lend a field through a shared reference
to a record. Selecting that call or `&spare` with `if` or `match`
protects both lenders until the last use. The same rule protects an
array when a call returns `&xs[i]` or `xs[i..]` through `xs:T[]`. A temporary
shared reference or slice can end without changing which storage the result borrows.
[Lending through a field](../../core/tests/integration/source_forms/logical_calls/scalars.py) · [Lending through a slice](../../core/tests/integration/source_forms/logical_calls/windows.py)

When both arms of an `if` lend scalars, an inferred binding or a
reference input keeps the loan. The stored types MUST agree. For
`a:u8` and `b:u16`, both `v := if flag then &a else &b` and
`hold(if flag then &a else &b)` fail. The diagnostic names both
types and explains how to read or lend a copy.
Write `v:u16 := if flag then &a else &b` to read a value.
To lend a copy, write `hold(if flag then u16(a) else b)`.
Editing either local later leaves the copy unchanged.

With local words `x` and `y`,
`r := if flag then hold(&x) else hold(&y)` also keeps a reference.
Only the reached arm runs. An explicit `&` operand or borrowed method
receiver opens the loan there, including any bounds check, unless it
shares the selection of an indexed resident for editing. A bare value
supplied to a shared reference input lends the value read at that
operand. If a later operand edits the source, a returned loan can
borrow the saved copy. The same rule applies to scalars, records and
arrays. [Selected lenders](../../core/tests/integration/source_forms/logical_calls/scalars.py)
After the last use of a returned loan and its descendants, the caller
can edit the lender and bind a new loan to the same local name.
A shared reference input and a slice can borrow the same unchanged
array. A bare array field passed to a shared reference input lends
its evaluated value. Use `&row.items` to borrow the field itself.
A repeated shared reference or slice can reborrow at entry too.
Each arm can introduce its own intermediate shared references or slices.
For example, one callee may take a word reference and then a record
reference, and the other may take the same types in reverse order.
Each call still evaluates its arguments in the written order. A shared
argument can itself be a choice, such as
`r := hold(if flag then hold(&x) else &y)`. Each call infers its
type arguments from its own operands. The possible lenders of `r`
come from the caller's arguments even when the two callees name
their inputs differently.
In `hold(hold(&x))`, `x` remains a lender even after the intermediate
reference ends. If `larger(a b:&word):&word@a|b`
returns a loan of either input, `r := if flag then &x else larger(&x,&y)`
retains both possible lenders through the last read of `r`.
An `integer` or `float` bound supplies `forget` for that type parameter,
including its uses in arrays and products that derive `forget`.
For example, given `fn advance<T:integer>(x:T):T => x +% 1` and
`x y:T`, the choice `r := if flag then &x else hold(advance(y))`
keeps the computed number alive through the last read of `r`.
When `if` or `match` selects a reference into fresh owned values,
all arms supplying that result MUST acquire the same storage
types in the same order. When an input borrows a fresh array
or buffer as a slice, the owner keeps its array or buffer type.
A slice parameter can supply a missing element type through a call
that lends the whole array or buffer. Its extent and any element
type already fixed by an input stay unchanged.
For example, one arm can lend an element through a `u8[]` input
and another through `&buffer<u8>` if both acquire a `buffer<u8>`.
Extra reborrows leave the acquisition order unchanged. If a shared
reader lends a copy of an array field, opening a slice of its result
borrows that copy. The arm releases the fresh record unless
another surviving loan needs it.
When a match result position takes a scalar value, the selected arm
reads a loan in that position before evaluating the next operand.
The arm releases the owners of those snapshots on exit. A loan yielded to `_` still evaluates at its
operand. Its temporary owners are released on that arm's exit.
Owners backing surviving loans stay live across the join.
When a match binds `held` to `&left` or `&right`, editing either
before the last read reports `held` and its possible binding sites.
Only the selected arm acquires owners. Each scope releases them
in reverse order. Bind the owners before the choice if the types
or order differ. Creating the owners first can allocate or refuse
on a path the choice would skip. To keep acquisition conditional,
finish using the loan inside its arm. If a worker supplies several
results and a loan into a fresh owner must survive, select and bind
that owner first. Call the worker on the selected owner.
[Selected local and indexed loans](../../core/tests/integration/source_forms/logical_calls/scalars.py)
An explicit conversion such as `u8(src)` checks the copied value.
Built-in numeric names are reserved on functions, closures and physical
procedures. A place can still use such a name. In `u8(u8)` the argument
is the value of the place named `u8`.
An arithmetic operator, comparison or membership test reads each shared
scalar operand at its own type. For example, with `x:&i8`, `x +% 1`
wraps at eight bits even when an `i16` receives the result. A shift
takes its width from the data operand. A numeric conversion checks or
converts the value read through the loan. With `x:&i8`, the
conditional `if b then x else -1` also has type `i8`.
Only the selected arm is read.
A reference parameter receives the original loan.
An ordinary scalar input `n:i16` can lend `&n` to `read`.
Creating the shared reference preserves the value of `n`.
The address of that scalar input cannot escape as a borrowed result.

The same conversion rules apply when a logical call produces one fresh
integer reference on success and leaves its slot vacant on refusal.
For a call returning `&i16`, `r := get(&box)` binds the reference.
`x:i32 := get(&box)` copies and widens the integer. An assignment
to a record field uses the field's declared type.
[Native and source checks](../../core/tests/integration/source_forms/logical_calls/arguments.py)

If `key` has type `&T` or a transparent alias for `&T`, `&key`
reborrows the same `T` and retains `key` as its immediate parent.
It neither copies `T` nor takes ownership of the original reference.
A branch can assign `&left` or `&right` to a common reference
while both parents stay live.

A public alias can refer to a record declared in a transitively imported file. Field lookup follows the alias to the defining record in the caller’s import closure. The package loader uses the same scope when replaying the retained declaration. [Import cases](../../core/tests/integration/packages/interop_codes.py)

A typed view supports nested paths such as `rows[i].entries[j].stamp`. On a read, each enclosing element is read before the next index. If an inner index can edit that element, the selected value comes from its earlier snapshot. On a write such as `rows[i].entries[j].stamp = next`, evaluate every destination index once from left to right, then evaluate the right-hand side. The compiler checks the current row and writes only the selected endpoint. If the right-hand side names a slot of the endpoint’s type, including through a type alias, the store reads its representation and leaves the slot live. This write does not require `copy`. Each index must be in bounds and the complete row must have a valid representation, including its sibling fields. A failed operand or check skips the store. Earlier operand effects remain visible. Allowing the same index on both sides preserves the result of the earlier read. [Projection examples](../../core/tests/integration/object_views/README.md) · [Core rules](../../core/spec/SPEC.md#vc-007)

Import `view_sort_unstable` from `std.view_sort` and call `view_sort_unstable(rows)` to order a borrowed `mutview<T>` by its declared comparison. Swaps exchange whole values in place. A refusal can occur after earlier swaps. [Storage rules](../../core/spec/SPEC.md#vc-007) · [Example](../../core/tests/integration/object_views/access.vive)

An inline array supports `batch.entries[i].row.on = batch.entries[j].row.on`. The destination index precedes the right-hand side. The checked update reads and copies the element, releases its read loan, edits the field and exchanges the value with the resident. Copy and forget permissions are required. `batch.entries[i] = item` leaves a copyable local live. `batch.entries[i] = move item` transfers it. [Indexed array cases](../../core/tests/integration/object_views/README.md)

A logical buffer element supports the same field paths through a checked callback. In `groups[index].samples[i] = mark_group(edit groups, edit index)` the two indices are evaluated before the call. The editor opens the current resident at the saved index, checks the inner index and writes the selected sample. Other changes the call made to the group persist. On a read, evaluating an inner index that edits the group uses a snapshot of the enclosing array. A stored buffer field can be reached through its owning record. [Buffer examples](../../core/tests/integration/objects/storage.vive) · [Callback rules](../../core/spec/SPEC.md#vc-004)

An inner index that edits only separate scalar places can read the
original storage, including a noncopyable resident. In
`rows[pos][step(edit pos)]`, the first lookup selects a row before
`step` can change `pos`. If that lookup refuses, `step` does not run.
If the second lookup refuses, the edit to `pos` remains. The same
rule covers a packed read from an array of octets. An exclusive view
allows writes to the storage it borrows, even when the procedure keeps
the view itself unchanged. When a later operand could change the
selected value, a snapshot requires copy permission.

A call can edit one resident per store. For example, `insert(edit store[i].values, edit store[i].edits, item)` selects two fields of one resident. `pair(edit a[i].left, edit b[j].right)` selects a field from each of two stores. Arguments evaluate from left to right. The first selection of each store captures its index. An omitted endpoint reads the length from that same resident. A tested call checks the captured store and index before entry. An inner binding that shadows a name used by a place alias does not change either selection. A single selection may compute the index. Repeated selections of that store MUST use the same index name or equal integer literals. The ordinary rules for conflicting accesses still apply.

A caller can lend a window alongside the indexed edit. In
`set_hi(dst[..n], edit rows[j].values)`, `dst` names storage in the
caller even if the editable parameter is also named `dst`.

An indexed edit can call a function or a masked procedure. A [local function](#capturing-places-in-a-function)
uses the captures bound where the function was declared. Its edits to them
survive ordinary refusal. Failed selection skips the body. The same function
can handle `edit.call`, `split.call` or `ranges.call`. For
`if try edit.call(mark, rows, i)` an invalid index takes the refusal branch.
For `if try mark(edit rows[i])` it takes the enclosing failure route. The callee
must keep the selected resident on both exits. Its refusal can return or
consume offered inputs but cannot supply a fresh result. For
`proc write(edit cell:u8, view flag:word, token:owner, out) ok(=,out:u8) err(cell,flag)`,
`if try invoke write(edit rows[i], flag, token, out)` binds `out` on success.
An ordinary refusal keeps any edit to the byte and consumes `token`.
Selection can fail before calling `write`, leaving its named offers with the caller.
An indexed call or a mutable child window can pass a named frame along
with the selected place. A grant can precede the selected place.
Omit the grants to infer them, or write the complete cut on an
`invoke`. Selectors occupy no storage positions. For `proc put(@tx, edit part:mutslice<word>, view n:word) ok(=) err(=)`,
`invoke put(edit values[..], .., @tx)?` passes the child and forwards `n`.
Omit `, @tx` for the same call with an inferred grant. A protocol state such as
`@txn:fresh` keeps its name even inside a procedure with a type parameter named `fresh`.
[Both exits and a failed selection](../../core/tests/integration/source_forms/logical_calls/places.py)

A `place` can select a resident from an exclusive child. In
`place row = right[0]` with `right:mutslice<Row>`, the index is relative
to the child. A call such as `append(edit row.values, &row.count)`
selects the row once and lends its disjoint mutable and shared fields.
[Child-place example](../../core/tests/integration/source_forms/logical_calls/windows.py)

Selected operands can include windows of the same element. In
`mark(rows[i][..cut], edit rows[i][cut..], step(edit i))`
the read and the edit refer to one row, selected before `step`.
The same rule applies to cuts of an array field in a fixed array,
buffer, slot store or mutable view.
For example, `stamp(rows[i].data[..a], step(edit i), edit rows[i].data[a..b], rows[i].data[b..])`
selects `rows[i].data` once before `step`. Each written bound is
evaluated in argument order. A scalar read
preceding an edit observes the earlier value, including in `invoke`. The shared
and edited windows MUST be disjoint. Both exits recover the row
at its captured index. See the [indexed call tests](../../core/tests/integration/source_forms/logical_calls/windows.py).

A path may select several residents, as in `swap(edit books[i].pages[j].image next)`.
With `books:mutview<Book>`, a tested edit checks both indices before
entering the callee. A bad index follows the caller's failure path.
Vive captures the coordinates from the outside in. Arguments sharing
`books[i]` select that book once. This also applies to windows of disjoint
fields on a typed view when a window under that book is edited. In
`stamp(books[i].cover[..], next(edit i), edit books[i].pages[j].data[..])`,
the third argument uses the first book, then evaluates `j`. The same call
can lend disjoint fields of the book and its pages. Each selection must obey the
rules for editing its container. The callee cannot receive overlapping
edits to a parent and its child.

In a logical procedure, a complete frame accepts an expression for
a read-only scalar input or an explicit shared loan such as `&rows[i]`.
A bare numeric literal takes the parameter's scalar type, including
transparent aliases. An integer uses the same `INT` spelling as in
an expression and must fit the parameter's domain. For example,
`0b10` and `0x0_2` both supply two. Even an `edit` word input can
receive a literal if Core verifies that the worker never writes it.
A decimal rounds at the declared floating-point precision. For a
Boolean input use `true` or `false`. To pass a place of either name,
quote it with backticks. [Literal inputs](../../core/tests/integration/source_forms/frame_places/inputs.py)

For example, `if try vector_swap(edit values,
i, i + 7)` computes the second index before invoking the swap. Expressions
and bounds evaluate in their written order. If an operand refuses, the
enclosing failure handler runs.
Once the call starts, `if try` selects the branch for its exit.
[Computed inputs](../../core/tests/integration/source_forms/logical_calls/arguments.py)

In an ordinary whole-frame call inside a logical procedure, a subscript
with one coordinate can select a resident or one of its fields for editing. For example, `if try invoke insert(store[i].values,
store[i].edits, item, count)` binds the output `count` on success.
A chain of subscripts follows the same selection rules. An optional
`edit` or `move` marker on a frame argument MUST agree with the
receiving formal. `take` also denotes a move in this position.
The same selection applies to an unmarked physical storage parameter.
In `proc bump(cell:word,out?:word)`, `invoke bump(rows[i],dst)?`
lends that cell to the worker. The [result call](../../core/tests/integration/source_forms/logical_calls/places.py)
`dst = bump(edit rows[i])` also lends the cell. Each ordinary exit
MUST leave the selected cell live. An invalid or conflicting edit
cannot use a value copy instead. A direct argument captures its
index at that argument. Given `place cell = rows[i]`, passing
`cell` or forwarding it with `..` keeps the index from the binding.

A cut can still lead to an existing cell. In `rows[..1][i].bits`,
if `bits` names a stored field, each cut MUST fit its parent and
`i` MUST fit the final cut. For example, index 1 fails even on a
two-row parent. The cut keeps its normal access and representation
requirements. The cell must be writable and have the type the
worker requires.

A computed operand still supplies a value. Examples include
`steps[i].bits` when `steps` holds integers, a packed read such
as `data.u16be[i]`, and a subscript on a fresh array.
To pass a separate word, bind `prior := rows[i]` before the call
and use `invoke bump(prior,dst)?`. To read a word at this argument,
write `invoke bump(word(rows[i]),dst)?`. If that read fails,
later arguments do not run. For example, editing `rows[0,count][i]`
in a local array first opens the cut. If `count` exceeds the
array length, later arguments do not run. If the cut opens,
the caller evaluates the remaining arguments before testing
the captured index against the cut.

For example, `if try invoke stamp(edit rows[1,count])` selects a mutable
window. If the window does not fit, the caller's failure handler runs.
The caller supplies all frame positions, including any names supplied
by `..`. The callee’s signature must be visible. In `if try`,
`match try` and `invoke`, an invalid index, a vacant resident or a
window outside the selected item takes the caller's current failure
edge. The caller keeps named offers and all completed argument edits.
Only a callee that starts can take the tested call's refusal edge.
A two-coordinate selection still denotes a window. Indexed edits are
unavailable in parallel, isolated and permission-limited calls.
[Two stores and both exits](../../core/tests/integration/objects/packets.vive)
· [Single-store correspondence](../../core/tests/integration/objects/storage.vive)

After evaluating the arguments, private workers open the residents in order of first selection with [`edit.call`](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child). A failed selection restores the earlier residents without calling the callee. Once the callee runs, each resident retains its edits on either ordinary exit. Other inputs may be taken on success if refusal returns them. Fresh outputs are available only on success.

When `rows` is a typed view and `data` is a fixed array of `T`,
`rows[i].data[..]` borrows the array in place. A cut such as
`rows[i].data[j..]` or `rows[i].data[j,n]` is relative to that field.
The inferred type is `view<T>`, or `mutview<T>` with `edit` and a mutable parent.
An array of `u8` also accepts a declared `bytes` or `mutbytes` destination.
Each subscript in the path is evaluated once, from left to right.
Core checks and opens each in-place projection before evaluating the
next subscript, cut or call argument. A call or parallel launch
can borrow several fields through the same view. Each edited field
MUST be disjoint from every other borrowed field within a row. The indices may
differ or have effects. Each selection still checks its entire row.
A write through the window remains
visible on refusal and fault. A bare `edit rows[i].data` uses the row
snapshot and has no writeback on fault. If an ordinary call also
lends windows of that row, both edits use the snapshot.
For example, `stamp(rows[i].data.u16be[..a], edit rows[i].data.u16be[a..b],
rows[i].data.u16be[b..], edit rows[i].n, mode)` counts two-byte
cells in `data` and edits `n` on the same row.
An uncut projection such as `edit rows[i].data.u16be` lends the
whole field, including trailing bytes. It follows the same snapshot
rule when another operand edits `rows[i].n`. For `data:u8[5]`,
`data.u16be` exposes five bytes and `data.u16be[..]` exposes four.
Both have two complete cells.
[Both forms and their exits](../../core/tests/integration/object_views/access.vive)

In a call that edits the row snapshot, the caller saves the index at
its first use and opens the row after evaluating the arguments.
For a shared input of type `&word`, compare these calls.

- `paint(rows[i].a, bump(edit i), edit rows[i].b)` reads `a`
  immediately, so a bad index skips `bump`. The edit uses the new `i`.
- `paint(&rows[i].a, bump(edit i), edit rows[i].b)` selects one
  row for both fields. It runs `bump` before checking the saved index.
  The receiver in `rows[i].a.paint(bump(edit i), edit rows[i].b)`
  shares that selection too.

The [same distinction](../../core/tests/integration/source_forms/logical_calls/places.py)
between a scalar value and an explicit loan applies in `invoke`.
Reading a bound can require access to the row sooner. For example, in
`if try invoke paint(edit rows[i].data.u16be[..], bump(edit i), edit rows[i].score, out)`
the omitted endpoint reads the length of the selected field. An invalid
`i` skips `bump`. With `[0,2]`, both coordinates are literals, so
`bump` runs before the caller checks the saved index. In both cases
a bad row takes the caller's failure path. The
[window example](../../core/tests/integration/source_forms/logical_calls/windows.py)
also shows the edits retained on an entered refusal.

A `cell<T>` has a single resident. `&box[0]` lends it and
`visit(edit box[0])` edits it. An index other than zero refuses.
Both ordinary exits preserve the allocation and any edits already made.
To open a variant arm at an indexed place, pass that place to a helper
as an edit and open the variant there. A chain such as
`edit box[0][i]` can select an occupied slot in a
`cell<slots<T>>`. [Example](../../core/tests/integration/objects/storage.vive)

For a receiver of type `cell<T>` or a shared reference to it, including
through a type alias, `box.field` selects `box[0].field` when `T`
exposes that field. If `T` declares `child(score):Child`, `box.score`
selects `box[0].child.score` with the same access permissions.
A selection on the receiver itself takes precedence. The names `len`,
`capacity` and `tag` retain their descriptor meaning. Use `box[0].len`
to name a resident field `len`. A parameter selecting `box.field` binds the
resident field. Opening `box(..)` binds the resident’s visible stored
fields under the usual wildcard rules. In the example it binds
`child`, so the body can use `child.score`. Named parameters, results and
explicit selections take priority in either declaration order.

For an array or buffer payload, a range on the cell selects the same
range on `box[0]` with the caller's shared or edit permission. Both
forms check the range at the same point in evaluation. A single
subscript `box[i]` addresses the cell. A row initializer in a local
`bytes[]` table lends the full shared window of a stored octet
sequence. For a cell containing such a sequence, the row opens
`box[0][..]`. [Checked fields and windows](../../core/tests/integration/source_forms/logical_calls/native_data.py)

A subscript on `slots<T>` selects an occupied index. Borrow its item
or a field with `&jobs[i].body`, or update a field with
`jobs[i].count += 1`. An inner subscript can select a fixed array,
buffer, cell or sparse store. A chain of owning collections such as
`pages[i].items[j].count` lends each resident in turn, even when
its other fields cannot be copied. A vacant or out-of-range index refuses.
In a logical body, `dup`, `case` and the storage `take` and `borrow`
operations can introduce fresh local destinations. Their types come
from the source value, the visible case fields or the element type.
Existing destinations keep their types. The usual permission, loan
and occupancy rules apply on each exit.

A storage place exposes its element count as `.len`. Growable buffers and sparse slots also expose `.capacity` in elements. The receiver's checked type chooses the operation. A type alias such as `type Backing<T> = slots<T>` therefore has both properties. A record with fields named `len` or `capacity` reads its declared fields. After moving `b.left.spare`, the disjoint fields `b.left.len` and `b.left.capacity` remain available. A mutable slice child reports its own window length. The same property expression applies to a borrowed buffer or sparse store and to a store opened from a record. A nested selection such as `drain.entries.cells.len` measures the resident store. An expression such as `&entry.state.key` borrows the original key. Inside `with edit`, a nested path starts at the opened field. Core checks visibility and loan origin for the entire path.

`pack(tree, ..)` and `unpack(tree, ..)` use the record's field names as the local places in declaration order. Explicit operands before and after the range supply their corresponding places. When unpacking a local record or an open record from a direct import, a fresh destination acquires its field’s type. A provider can export an alias of an open record declared earlier in that provider. An existing destination retains its place, including a declared borrow origin.

A named variant payload can share a type within a case, including names in backticks. In `variant Offset<T> = Reset | Shift first last:T`, the two `Shift` fields have type `T`. The type never crosses a case boundary. A case uses the same field defaults as a record. With `variant Delay = Short ticks:u16=5 | Long ticks:u16=9`, `Delay.Long()` supplies 9 even though both cases call their field `ticks`. `Delay.Long(..0)` supplies zero. [Constructor and match example](../../core/tests/integration/typed_modules/offsets.vive)

A record or variant constructor expression uses the same field order. With `Sample(17, .., 2)`, the explicit operands supply the first and last fields. The compiler looks up each intervening field by name in the current scope. In `Sample(17, ..row, 2)`, those field names come from the receiving `Sample` and their values come from `row`. Write a scalar literal after the dots, as in `Sample(17, ..0, 2)`, to supply that literal to each intervening field. A constructor takes at most one range. The expanded operands keep their ordinary types, evaluation order and copy requirements. Write `move` explicitly for a field that transfers ownership. A literal range cannot repeat a call or other computation.

Write `.(first, .., last)` when the destination determines the record type.
For example, `fn bounds(low high:word) -> span:Span = .(..)` fills a `Span`
from its field names. A declared field or a concrete procedure input can
also supply the type of a nested constructor. Use the record name when
introducing a local whose type comes from its initializer.

For an expected `Report`, a bare `Value(n)` can construct its
`Value` case. If a procedure or closure named `Value` is also
visible at the call site, the compiler MUST diagnose the bare call
as ambiguous. Use `.Value(n)` for the case or `` `Value`(n) ``
to call the lexical declaration. The leading dot MUST select only
a case of the expected variant. It requires a destination or another
source of the expected type and can select a case that shares the
name of a built-in operation. For a bare name in a fragment or its
default, check for a procedure in the definition’s scope. For a
name supplied by the caller, check in the caller’s scope.
[Variant arguments and branches](../../core/tests/integration/source_forms/logical_calls/constructors.py)
Each payload has its own expected type. For example, in
`fn wrapped(n:N):Result<N,E> => Result.Ok(Ok(n))` the outer `Result.Ok` constructs
the result. The inner `Ok` resolves in the context of `N`.
Use `invoke` to select a procedure explicitly.
A qualified case such as `Offset.Shift(first, last)` also names the
family and can introduce a local with `:=`. If `Offset` also names a
place with a resolved `Shift` method, the compiler MUST diagnose
`Offset.Shift(...)` as ambiguous. Write `r:Offset := .Shift(first, last)`
to construct the case. Give the place a distinct name to call its method.
The family uses the same
visible type names and aliases as an annotation. For example, after
`import remote as r`, write `r.Pick.Fresh(n)`. An unknown qualifier
is an error at the call. [Imported variants](../../core/tests/integration/packages/interop_calls.py)
A matching destination supplies any required borrow origin and
type arguments through the expanded qualifier. Callable names and
record constructors keep their ordinary precedence. A qualifier grants
no access to private or sealed constructors. `Offset::Shift` reads
the case's ordinal. Explicit type arguments follow the case name, as
in `Offset.Reset<u16>()`.

Named records and qualified cases can infer their type arguments. With
`record Pair<T> repr C left right:T derive copy forget` and `n:u16`, `p := Pair(7, n)` creates
a `Pair<u16>`. The constructor uses explicit type arguments when
present. Otherwise a declared destination can determine the type,
including through a transparent alias. Given
`record Point repr C n:word derive copy forget` and
`type Fixed = Pair<Point>`, `p:Fixed := Pair(.(4), .(8))` uses the
`Point` named in the alias even inside a procedure with a type parameter
named `Point`. Without a destination, Vive expands names, ranges and
defaults. If a parameter appears only as a complete field type, typed
integer fields select a common supplied type by identity or lossless
widening, as in a generic call. With `x:u8`, `Pair(x, u16(1))` infers
`Pair<u16>`. Use `Pair<u8>(x, .(n))` to check that `n` also fits in
a byte. For other parameters, declared places supply structural type
information first. Computed fields supply the remaining types.
When a parameter occurs more than once, match every occurrence through
the declared field shapes before defaulting literal expressions. This
also applies to procedure inputs. For example, let `Twice<T>` have one
field of type `Item<T,T>`. With `x:u8`, `Twice(Item(255 +% 1,x))`
selects `Twice<u8>`. If `first<T>(head:T, tail:T[1]):T` returns `head`,
then `first(Item(255 +% 1,x.bits), [.(x,1)])` returns an
`Item<u8,word>`. Both sums wrap to zero. If known arguments fix only the
first field of `Item`, its second field can still take a signed or
floating literal default from either occurrence. An independent parameter
can also take its own default. For example, if `Bill<A,B>` has one
field of type `Trio<A,A,B>`, then `Bill(Trio(255 +% 1,x,1))`
selects `Bill<u8,word>`. The sum wraps to zero.
A peer can also determine `A` while leaving `B` open. In a
`Trio<A,B,word>` paired with `Slot<A>`, `Trio(255 +% 1,255 +% 1,x.bits)`
and `Slot(x)` give the first sum type `u8` and the second `word`.
A bare generic field or inferred array element can read a shared
scalar. With `src:&u8`, `Pair(src, u16(1))` infers `Pair<u16>`
and `[src, u16(1)]` infers `u16[2]`. Each read happens in operand
order, so a later edit cannot change an earlier field.
A contextual constructor `.(value)` uses the resulting field type.
A formal input of type `Pair<A,B>` supplies the family even when both
parameters are open. With `x:u8` and `y:u16`, `price := fee(.(x,y))`
constructs a `Pair<u8,u16>` without annotating `price`. Similarly,
`first(.(x))` with a formal `T[1]` constructs a one-element array.
A formal `Pair<u8,T>` fixes the first field in `fee(Pair(255 +% 1,y))`,
so the sum wraps to zero. A variant input `Payment<T>` supplies the
family for `.Card(y)` or an unambiguous `Card(y)`. A bare parameter
`T` alone supplies no constructor family.
[Constructor inputs](../../core/tests/integration/source_forms/logical_calls/arguments.py)
Numeric literals and bracket lists of literals take that type or
supply their ordinary types if the parameter is still unknown. `Pair(7, 8)`
infers `Pair<word>`, and `Pair(7, u16(8))` infers `Pair<u16>`.
Bindings at each step must agree. If a parameter is absent
from all fields or the types conflict, supply the full type list or
declare the destination type. Inference evaluates no field. The
resulting field types determine the conversions.

A projected field or element supplies its resolved type. Given
`type Row<I> = Box<I>`, the value field of a `Row<u16>` supplies
`u16` to a generic call. When this fixes an integer result,
surrounding literal arithmetic uses that width before a wider
destination receives the completed value.
[Examples and refusals](../../core/tests/integration/source_forms/logical_calls/constructors.py)

For a destination of type `T[n]`, `[v0, v1, ...]` and `.(v0, v1, ...)`
take exactly `n` positional expressions, in increasing index order. A
nested field, parameter, result or concrete alias can supply the
element type and length. Without an expected type, a nonempty bracket
list infers its length from the number of elements. Vive infers a
common integer type as it does for generic fields. For other elements,
declared places take priority over computed values. Numeric
literals and `.(...)` use the resulting type.
With `record Cell repr C value:word derive copy forget`, `[Cell(3), .(7)]` has
type `Cell[2]`. With `n:u16`, `row := [7 n]` and `row := [u8(7) n]`
each infer `u16[2]`. Both `[row, [1 2]]` and `[[7 n], [1 2]]` have type
`u16[2][2]`. A list of literals still needs the exact element count
at each depth. Specify an array type to resolve conflicting types.
In brackets, a comma may follow each expression.
An operator continues the preceding expression, so write
`[x, -y]` for two elements. Shared byte rows form a local `bytes[]`
descriptor table, with or without a declared type.

For other elements, a `T[]` destination supplies the type for a nonempty
list of values. The list constructs a local array of the written length
and lends it to the slice. For example, `xs:u16[] := [3 5]` and
`pick([3 5])` with a `u16[]` parameter both lend a `u16[2]`.
In `pick(if flag then [3 5] else [7 9])`, the parameter supplies
the element type. Choices can nest. Only the selected list evaluates
its elements. If every arm is a list of the same length, one array
holds the selected elements. Use this form when they need disposal.
A choice between `.(...)` constructors takes the type of a concrete
record or fixed array parameter.
For `bytes` and shared packed byte formats, the list supplies octets.
With `row:bytes<u16be> := [1 7]`, `row[0]` reads 263.
In `bytes<…>` and `mutbytes<…>`, a built-in scalar format always selects
that layout, even in a shared signature or with a same-named type in scope.
The [packed callers](../../core/tests/integration/source_forms/logical_calls/packed.py)
exercise this layout. Shared call inputs of type
`view<T>` or `&T[n]` apply the same conversions and length rules as
for a named array. No loan of the array may outlive the call frame
that constructs it. If the array needs disposal, a local binding's
scope releases it on either exit. A list argument follows the
[same cleanup rule as other fresh owners](#lend-a-fresh-owner).

Each array operand uses the ordinary field conversion, copy or explicit
move. For an array of two bytes, `[.(a), .(b)]` converts both
operands to `u8`. The constructor packs the array
after all operands succeed. Refusal skips later operands and preserves
earlier edits. Use `..0` as the initializer of the whole array to fill
it with typed zeros. For a type parameter `T:float`, `..0` supplies
positive zero at the caller’s precision. With `T:integer`, the caller’s
domain must admit zero. Both rules apply to fields inside a product.
[Generic array initializer](../../core/tests/integration/source_forms/logical_calls/constructors.py)

<a id="contextual-construction"></a>

If `T` is the expected type, `.(value)` MUST have the same effect
as the constructor `T(value)`. This lets a field supply a private
numeric type that the caller cannot name. Both forms perform the
conversion at the operand’s source site under the caller’s arithmetic
policy. Without an expected type, name the constructor. For a floating
type, use `T.from_bits(raw)` to interpret a bit pattern.

A shared numeric input with a known referent supplies that type. With
`fn read<T>(x:&T):T => x`, `read<word>(.(v))` converts `v` to
`word` before lending the result. A failed conversion skips `read`.
For `y:u8`, both `read<u16>(y +% 1)` and `read<word>(y +% 1)`
wrap at eight bits before widening and lending the result.
In expression calls and logical `invoke`, `T(v)`, `.(v)` and
`v.bits` lend the computed scalar. The snapshot is independent of
`v` even when its type and bits are unchanged. Use `&v` to lend
the original place.

In `.(x) < f32(y)`, the right operand supplies `f32`. Name an
operand type in `.(x) < .(y)` or `.(x) < 0` because neither
comparison supplies a conversion target.

An anonymous numeric conversion MUST have a destination or a peer
that determines the same operand type. A literal with a decimal point
or exponent selects floating point. Its precision defaults to `f64`
only if no peer or destination supplies one. Integer literals of
either sign or any radix cannot select a conversion target. This
rule applies through choices, arrays, fresh constructors and generic
calls. Repeating the conversion does not give it a type. An independent
type argument, a shift count and the Boolean result of a comparison
cannot select its target. A numeric selector such as `.bits` requires
the type of the value it reads. A field or index selection fixes
the type of its producer before the read, even for a fresh record or
array. The selected value can supply a type to a peer, including
the arms of a conditional operand in an arithmetic expression
or in `min` or `max`.
Other literals keep their usual defaults.
[Executable cases](../../core/tests/integration/source_forms/logical_calls/constructors.py)

Write an explicit conversion for each field that needs narrowing.
For `variant Token = End | Letter byte:u8`, `.Letter(.(n))` converts
`n` to the case's byte when the destination is a `Token`.

<!-- vive:check -->
```vive
domain Small = 0..=3
record Tiny n:Small derive copy forget
pub fn small(n:word):word
  t := Tiny(.(n))
  return word(t.n)
```

Here `Tiny(.(n))` has the same effect as `Tiny(Small(n))`.
With checked arithmetic, `small(3)` returns 3 and `small(4)` refuses.

Each integer field receives the value of its initializer after evaluation.
For example, if `base` has type `i8`, `base +% 1` wraps in eight bits before
conversion to the field's type. A literal expression takes its type from
the field. A conditional supplies its selected arm. An out-of-range
result takes the enclosing refusal edge before the next initializer
runs. The constructor drops fresh owners from earlier initializers on
refusal and transfers explicitly moved local places when it packs the
record or injects the variant arm. Ordinary callable resolution still takes priority.
[Executable examples](../../core/tests/integration/source_forms/logical_calls/constructors.py)

With a known destination type, `..0` can also initialize the whole
place. The fill descends into fixed arrays and visible
records whose fields can each be initialized this way.
An integer initialized to zero must admit that value.
Booleans receive `false` and floats receive positive zero. An array
copies one initialized element if its type allows both copying and
forgetting. Otherwise it initializes each element independently in
index order. A refused initializer drops the completed elements.
A helper taking `edit rows[i]` can modify a selected owner within the
fixed array. An invalid index refuses before the helper runs. On
either return edge the array retains the element with all edits the
helper made. For a `buffer<T>` or `slots<T>`, the
initializer creates a fresh empty store with the ordinary checked
zero-capacity operation. It needs no value of `T`.

On a variant, `derive zero` makes a typed `..0` initialize the first
case. As on an opaque record, named integer overrides in the grant
apply in field order. For example, `variant Level = Active n:range<1,9> | Off derive zero(n: 1)`
uses `Active(1)` for a typed `..0`. Every other field must admit its own
typed empty value, even if it declares a constructor default.
The initializer selects the case
directly, even when a callable has the same name. Importing the
initializer does not grant access to a private representation.

A private product can declare `derive zero` for a fresh empty value,
including when it has a disposer. In `derive zero(mask: word.max)` the
mask starts at the largest word. Overrides use integer literals or
integer type constants, must fit their field types and follow field order.
All other fields use their own typed fill. A typed `..0` uses that empty
value even through an alias or import. A type argument fixed by an alias
keeps its declared meaning when a caller introduces a parameter of the
same name. A bare argument in the caller can name a parameter. To keep
an argument fixed, write the concrete type or use an unshadowed alias.
A peer named in `open in` can use the initializer without access to
private child types. The ordinary constructor keeps its field defaults.
Writing `T(..0)` explicitly fills each field and requires access to
the constructor. A custom allocator, scoped borrow,
alternative or other owner without a fill requires explicit construction.
If any subsequent operand refuses, the constructor drops its unnamed
owners in reverse order. Named moves take effect at the final pack. [Worked example](../SYNTAX.md#construct-records-from-named-inputs)

`with edit record` opens typed record fields as places. A direct import supplies the fields of public records and variants. Private records and resources can be opened in their defining module. A previously declared local type alias supplies the underlying fields with its type arguments substituted. Normal completion and refusal reassemble the record from its current fields.

When an opening detaches fields, the whole place stays reserved through
the block, even for a variant case with no fields. This applies to
`with edit`, `with move` and each enclosing record opened along the path.
Assignments, call results and explicit exits cannot replace a reserved
place through any alias. Update its fields or keep the new value in a
separate place of the intended type. To refill a moved field, open its
parent explicitly and assign the field after the inner opening closes.
To reassemble a record and then consume it, use `with edit` and consume
the whole after the block.
[Nested edit, variant and move examples](../../core/tests/integration/source_forms/logical_calls/places.py)

An opened record or variant keeps its place in the `using` order on a
fault. The caller releases its remaining owned fields in reverse declaration
order. A record with `dispose c` or `dispose via` stays live during
`with edit`. Its disposer receives the edited words even if a helper
faults. When the opening binds a word to an existing slot, earlier
aliases and closures of that slot see the current field.
The [page pin example](../../core/tests/integration/allocators/pins.vive)
exchanges page numbers before the fault.

An optional `as` pattern binds the fields in declaration order. In `with edit tree as ..`, the block uses the declared field names. A name before or after `..` binds that position explicitly. For example, `as resident ..` gives the first field the local name `resident` and uses the declared names for the rest. The same pattern applies to `with move`.

`set row(total: count, step)` assigns the selected members of a writable
record place. Each item names a distinct field and optionally supplies an
expression after `:`. A bare field uses the corresponding name from the
caller's scope. The receiver can include member selections and subscripts.
Evaluate its indices once in source order before the first right side. Then
evaluate each value and publish it using the ordinary typed assignment for
that field. A later value can read an earlier write. On refusal, the caller
sees all writes that reached publication.

In a member write, `.(value)` converts to the type of that field.
Given `value:u8` and `next last:u16`,
`set row(value: .(x), next: row.value +% 1, last: .(last))` first checks and writes
`x`. The second initializer reads the new byte, adds one in its own width
and widens the result. If `last` falls outside its field's range, both earlier
writes remain visible and `row.last` keeps its previous value.
[Indexed update example](../../core/tests/integration/source_forms/logical_calls/constructors.py)

A path such as `with edit frame.body as Data(items)?` opens each enclosing
record in turn. At a variant, the pattern selects an arm and names its
payloads in declaration order. Separate names with commas, use `..` to
bind intervening fields by name, and write `()` for an empty arm. A miss
propagates refusal with the variant intact. On a hit, `edit` restores
the selected arm from its current payloads on both ordinary exits.
`move` restores it on refusal and consumes it on success. A fault,
including an arithmetic trap, never restores the consumed value.
On a fault, a plain `using` registration skips a vacant place. If you
refill it after the opening closes, the new value has that place's
priority. Taken fields still live in other slots follow their own
registrations or Core's reverse slot order.
Enclosing records close from innermost to outermost and require live fields.
The usual visibility rules apply to both taking an arm apart and
putting it back. [Example](../SYNTAX.md#edit-an-arm-of-a-nested-variant)

A block can direct propagated failures to a shared local handler with `on fail goto label`. The handler observes the current values and previously published writes. An inner scope unwinds records opened after the handler was installed. An explicit refusal edge still chooses its own label. `with move` opens the same fields for a consuming operation and reassembles the record from its current fields on refusal. Core verifies each field’s liveness, type and borrow authority.

`retry` defines a block whose operations can resume at its entry on refusal with `or retry`.

A move can name an opened field by its path or its local binding. After
opening both `row` and `row.box`, `move row.box.data` transfers the
opened slot. A constructor takes that slot after evaluating its other
operands, so a refusal can still restore the original product. Moving
a field of an unopened record requires it to be the sole field.
[Nested example](../../core/tests/integration/source_forms/opened_moves.vive)

### Scoped disposal

In a logical `fn`, `using name := expression` binds a local and
registers its disposal after initialization succeeds. Use
`using name:Type := expression` to supply the type.
`using _ := expression` registers the result for disposal without naming it.
`using name = expression` assigns to an existing place before registering it. `using name` registers an initialized
place. An indented body gives any of these forms its own scope.
Without a body, the enclosing block sets the lifetime.
On leaving the scope, Vive runs the registered drops in reverse order.
A return evaluates its results first.
An explicit `fail` also closes active scopes. `break`, `continue` and
`or retry` close only the scopes the transfer leaves.

An escaping fault also closes plain `using` registrations, including
those in suspended callers. Suppose you acquire `one` and `two`, then
register `using two` and `using one`. If both remain in the caller, a
fault releases `one` before `two`. Moving the operation into a helper
preserves that order. Each callee settles the values transferred to it
first. A fault skips `using on fail` handlers. Any owners still live
after the registered drops undergo [Core fault cleanup](../../core/spec/SPEC.md#disposal-and-fault-cleanup).

A `place` alias can register an owned field separately. The field keeps
its own release priority and drop scope even if you open its
enclosing record for edit. In the
[borrowing example](../../core/tests/integration/foreign_callback/rounding.vive),
`using first` names `pair.first`. The helper borrows `&pair`, so the
caller still holds both fields. A fault releases `first` at its inner
registration, then releases the remaining fields of `pair`. On success
the caller refills `first` before dropping the whole record.

```vive
fn pair(page:word) -> found:word
  using first := claim(page)
  on fail return first.page
  using second := claim(page)
  return second.page
```

Here [`claim`](../../core/tests/integration/allocators/pins.vive)
acquires a pin. If the second call refuses, the handler can still read
`first`. If both succeed, `second` is dropped before `first`.
A propagated refusal runs only the drops and record restorations
registered since the selected handler. An abrupt fault uses the
[Core fault rules](../../core/spec/SPEC.md#disposal-and-fault-cleanup).
After the active registrations, remaining live owners follow the original
checked frame from last to first. That frame lists expanded signature slots
followed by local places in the order the frontend allocated them. Opening
an owner for edit keeps its place in this sequence. Compiler optimizations
must preserve the observed release order.

Core checks each generated `drop`. Keep the place live and disposable
at that point, and end any conflicting loans. Use a refusal handler
instead when success moves the owner elsewhere. An explicit jump to
a named label uses its written edge and must satisfy the destination's
ownership obligations.

`using on fail` accepts the same bindings, assignments and initialized
places as `using`. It installs `on fail drop(name)` after successful
initialization. An indented body sets the handler’s scope. The ordinary
refusal handler rules apply. On success the caller still owns the
place and can transfer it.

### Transfer a fresh owner

Pass a constructor or single-result call directly to a `take` parameter
when the caller has no use for a returned owner.

```vive
pub fn push_slice<T>(edit rows:Vector<Vector<T>>, src:T[])
  push(edit rows, from_slice(src))
```

In this [library function](../../core/std/owned_vector.vive), the new row
belongs to the caller until the push starts. If evaluating a later
operand or selecting an indexed resident fails, the caller disposes of
the fresh owners it already holds, in reverse order. Once the call
starts, its refusal signature determines which of those owners come
back. The caller drops those before invoking its failure handler. Core
checks the required disposals. To recover an item on refusal, bind it
to a local and pass `move item`.

### Lend a fresh owner

A shared `&T` input can borrow a freshly constructed owner of type `T`.
If a later operand refuses, the caller drops fresh owners in reverse
order before running its failure handler. An entered call can return
a loan on success or refusal.

```vive
fn first(data:&owner):word => data[0]
pub fn inspect(n:word):word => first(owner.from(n))
```

Each result keeps the temporary owners of its declared lenders, even
through nested calls. Other borrowed temporaries are released once the
call publishes its results. In [`saved_code`](../../core/tests/integration/place_values/values.vive),
the returned word reference keeps the field snapshot alive and the
caller releases the fresh owner. `count_lent` releases an owner on each
loop test that reads it.

A bound loan keeps its lenders until scope exit. In `match try`, each
arm keeps the lenders of its own payload. In the same file, `limited`
reads the first input on success and the second on refusal. Its
`invoke` counterpart supplies both result places, so both lenders stay
in the caller’s scope. A loan cannot escape its lender’s scope.
In `choose_lent`, each successful arm retains one fresh owner.
The second call also creates an owner that backs only its refusal
result. At the end of an `if` arm, the caller releases its temporary
owners that cannot back the result. In `read_lent`, the arm reads
`smaller(…)[0]` and releases both inputs. In `lend_copy`, it also
stores the element in a fresh owner. Only that owner backs `p`.
If only one arm needs to keep a fresh owner, bind it before the choice.

A scoped result can name the shared view created for a value or list.
A shared scalar input supplies the type for a literal or predicate.
A typed peer or result can supply the precision for a generic input.
For example, with `fn sample<T:float>(pick:&bool, x:&T, y:T):T`,
`value:f32 := sample(!flag,16777217.0,0.0)` lends a Boolean and
the binary32 value 16777216. For integers,
`read(511)` supplies a `u16` to `fn read(x:&u16)`. The caller
stores the value before taking the reference. If you pass a bare scalar
and a later input edits it, the implicit reference lends its earlier value.
A typed argument can also supply the width through a parameter. With
`fn shared<T:integer>(a:&T, b:T):word => word(a +% b)`, `shared(2, u8(255))`
lends a `u8` and returns 1.
The [`marked_code` caller](../../core/tests/integration/place_values/values.vive)
unpacks a paired result anchored to a field snapshot and a list.
To pass a directly anchored position with its view to another call, bind
`view := &item` or `view:word[] := [n]` and use `view` in both calls.
A second `&item` is a different descriptor.

### Release owners on refusal

| Event in a logical procedure | Where control goes | What happens to cleanup |
| --- | --- | --- |
| False bare `guard` or ordinary propagated refusal | The active `on fail` chain, then the refusal exit unless a handler transfers control | Runs applicable `using on fail` and ordinary registrations as scopes are left |
| Refusal evaluating an earlier argument | Propagates before the callee starts; later operands do not run | Earlier edits remain; the enclosing propagation rules apply |
| Callee refusal caught by `match try` | The `err` arm receives the declared refusal values | The caller has not propagated merely by entering the arm |
| Explicit `fail`, including an inline `or fail` | Directly to the procedure's refusal exit | Skips `on fail` and `using on fail`; closes ordinary registrations |
| Worker fault | Unwinds frames without passing through a refusal handler | Closes ordinary registrations, not refusal-only handlers |

Ordinary `using` registrations close in reverse order on every scope
exit, including success. Neither propagation nor cleanup rolls back
writes. See [the Reference and native observations](../../core/tests/integration/source_forms/propagate.py).

A direct call can inherit the absence of refusal through local helpers
and through a dependency whose checked interface excludes refusal. The checker can then admit a live output across the
call. This requires a fixed implementation and a complete set of operands.
A checked window can still refuse before entry. See the
[Core rule](../../core/spec/SPEC.md#vc-003) and [example](../../core/tests/integration/source_forms/propagate.vive).

<a id="framed-refusal-cleanup"></a>
In a logical procedure, `on fail` installs a handler for subsequent
propagated refusals in the current lexical scope. Its body can be a
statement or an indented block. Install each handler after acquiring the
owner it releases. For example, [the mutex constructor](../../core/std/native/mutex.vive)
uses `on fail mutex_free(handle)` to release a new handle if initialization
refuses.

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
exit when the chain ends. An explicit `fail` skips the handler chain
and exits the procedure, running the [scoped drops](#scoped-disposal).
Use a `guard` when a failed condition should run the handlers.
The success path above releases both owners and returns
12. Core checks the live places along each of these edges.
[Allocation and cleanup fixture](../../core/tests/integration/source_forms/propagate.vive)

In a logical body `drop(x, y)` and `drop x, y` perform the same ordered disposals. The same rule applies to `clear`. A parenthesized call to a declared procedure of that name retains its usual call meaning.

### Share named integer codes

Code families and static tables are private to their defining file.
Write `pub codes`, `pub static codes` or `pub static table` to
publish the declaration. A requested lookup has its family's visibility.
A catalog header in a family or loop MUST spell its keywords
directly, including `c`, `lookup`, `by` and `columns`.
Each copy binds its own names and member expressions. Use the same
bindings in column names, types, defaults and named overrides. For example,
with `tag=A`, `bits=8` and `fee=7`, the schema
`columns label{tag}:bytes=.. cents:u{bits}={fee}` becomes
`columns labelA:bytes=.. cents:u8=7`. The row `One label{tag}: "a"`
sets `labelA` to `"a"` and keeps the default 7 for `cents`. Write the
`order by name` directive literally before the member rows.
A line beginning with a literal `static for` still opens a loop. Use
`static {for}` to supply the catalog kind from a binder named `for`.
If a binder shadows the column name, write `` lookup read_color by `label` ``
to use the column named `label`.
Generating rows from a private table keeps the source table private.
After `import palette as p`, use `p.Color::Blue` for the member,
`p.Color::width[i]` for a column and `static for n in p.Sizes` for
table rows. The same qualified names work in array counts, field
spreads, code columns, `match`, `maskof` and `nameof`.

Write heading keywords such as `lookup`, `by` and `columns` directly.
A family can supply the catalog name or lookup key. Quoting a bound
name keeps its binding, including in ``static codes `Labels` ``.
A hyphenated name requires backticks, as in ``codes `paint-colors` = Blue``.
Adding `c` derives the macro name `VIVE_CODES_PAINT_COLORS`.

For a short enumeration, put the members after `=` on the same row. For example, `codes Phase = Idle Wait=7 Resume` assigns 0, 7 and 8. Spaces around a member’s `=` are optional. For a longer list, write `codes Phase` and indent one or more rows of members. A dedent or the end of the file closes the declaration.

<a id="s-frame-003"></a>
**S-FRAME-003 - Named integer codes.** A `codes` declaration assigns a word to each member. By default the values start at zero and increase by one. The following logical procedure returns 2.

```text
codes Color c VIVE_CODES_COLOR
  Red Green
  Blue

pub fn blue():word => Color::Blue
```

Malformed members, duplicate names or values, invalid column cells and
unresolved record spreads receive `S_SYNTAX` at the declaring row.
An imported row keeps its source file. A duplicate member is named as
declared, such as `Color::Blue`, even when an importer writes
`p.Color::Blue`.

An indented member row can contain several names. For example, `import Blue as Sky` declares four members. Template keywords also denote literal names here. Use `static codes` to generate rows. Blank lines and comments introduce no names. Family and member names start with an ASCII letter or underscore and can then include digits. Member names and values are unique within a family. Each family belongs to its defining module. Requested C macro names must be distinct across linked declarations.

Use `Color::Blue` in an indented procedure, a grouped match arm or a family argument. The two colons select the integer value. A single dot in `row.Blue` selects a field. The stored value uses the enclosing field’s declared representation. Appending members preserves the earlier values. Reordering can change implicit values seen by callers and stored records.

Use a qualified member such as `Color::Red` in comparisons, arithmetic,
template arguments and type dimensions. Adding a tag to an imported
family leaves local names, field paths, labels and calls unchanged.
The two colons in `::` form one token. Keep them together.

In `tag in Color::[Red Blue]`, each name belongs to `Color`.
Use `Color::*` for the whole family. A mixed list can combine
individually qualified members and other integer constants, as in
`tag in [Color::Red, Status::Ready, 42]`. Use commas throughout a
list containing an individually qualified member.

A catalog selected in a membership test MUST keep its defining
scope. In `Color_{kind}::*`, the test uses every member of the
selected family. Pin the catalog’s `codes` to preserve its members
and assignments through an upgrade.

See the [procedure](../SYNTAX.md#choose-a-code-family-for-one-procedure)
and [file](../SYNTAX.md#share-code-names-across-procedures) examples.

In a word match, `match tag as Color` resolves bare arm labels such
as `Red | Blue` in that family. An unknown member is an error. Numeric
literals, qualified codes and the final `_` retain their meaning. The
subject and arm bodies use their enclosing scopes. Each nested match
chooses its own scope. The subject can still hold any word.

`maskof(Color, Red, Blue)` sets the bits at the assigned code values
of `Red` and `Blue`. With just the family name, `maskof(Color)`
includes every member. In `maskof(Color, Red, Blue: enabled)`, the
`Red` bit is set unconditionally. The `Blue` bit is set if `enabled`
is true. Member names resolve in the selected family. The expression
after each colon uses the ordinary value scope.

A mask with a conditional member supplies a word to integer arithmetic,
including in a `static` initializer and through a stored `static` mask.
For `codes Flags = Low=0`, `u8(255) +% maskof(Flags, Low:on)`
is 256 when `on` is true. Converting the mask to `u8` before
addition makes the sum wrap to 0.

Converting an unconditional mask also sets its width.
`u8(255) +% word(maskof(Flags, Low))` yields 256.
`u8(255) +% u8(maskof(Flags))` wraps to 0.

A qualified member passed to a helper MUST retain its catalog.
If a mask selects rows in a published `static codes` declaration,
its `codes` promise preserves the resulting members and cells.
[Review a selected catalog member](../../core/design/packages.md#follow-a-selected-catalog-member)

In a logical body, `Color::Blue.mask` and `maskof(Color, Blue)`
set the same bit. Both require a code below 64. The projection is an
integer literal whose width comes from context. In arithmetic inside
a final `.(...)` conversion, the call can give the calculation
the width of a `word`.

<!-- vive:check -->
```vive
codes Color = Blue=2
pub fn by_member():u8 => .(Color::Blue.mask +% 252)
pub fn by_call():u8 => .(maskof(Color, Blue) +% 252)
```

Both masks have value 4. In `by_member` the addition wraps at eight
bits and returns 0. In `by_call` it produces the word 256, so
conversion to `u8` refuses. A package approval can show a numeric
mask. In source, `maskof` requires a catalog.

`Color::Blue` still denotes the assigned code, including when
it indexes a column named `mask` as in `Color::mask[Color::Blue]`.

A repeated member sets one bit if any occurrence includes it. Each
condition runs once in source order, even when an earlier occurrence
set the bit. Refusal stops evaluation at that condition and follows
the usual refusal continuation. Each selected code must be below 64,
even with a false condition or wrapping arithmetic.

In an indented logical procedure or fixed array count, `Family::*.len` is
the number of declared members as a word literal. It includes projected
members and counts sparse tags once each. `Family::len` selects a member
named `len`. The complete family `Family::*` also supplies a membership test.

A visible place named `Family` keeps its own `Family.len` and
`Family.field[i]`. Opening fields with `place row(..)` cannot redirect
`Family::*.len`, `Family::field[i]` or `Family::Member.field`. A fragment
uses its defining file's catalogs unless the caller supplies the name
through a syntax input.

The [computed table directive](../../core/spec/SPEC.md#computed-tables) accepts a decimal count or `Family::*.len`. In this directive the family name is resolved at compile time. `tabulate Family::*.len` evaluates the procedure for consecutive indices starting at zero. It takes the table element type from the fresh result. Outside that interval the ordinary body determines the outcome. [Inline C and C++ callers](../../core/design/packages.md#tabulate-an-indexed-value) can share the compiled table.

In an indented logical procedure, `nameof(Family, tag)` evaluates the word expression `tag` once. It borrows the exact member spelling as immutable `bytes` from the visible family. A value with no member takes the ordinary refusal path. The spelling is independent of any `bytes` column used for lookup.

Reading `nameof(row.detail.kind)` does not load or transfer the field.
A visible variant also supplies a code family, even when a caller
never constructs a value of the variant type.

For `variant Answer = Empty | Data value:word`,
`Answer::Empty` is 0, `Answer::Data` is 1 and `Answer::*.len` is 2. Read
`answer.tag` for the active ordinal. This preserves the value and any
payload, even through a shared reference or an indexed field. The
read has the visibility rules of matching. A product field called
`tag` remains an ordinary field. Ordinals follow declaration order,
so changing that order can change stored codes. Declaring another
code family with the variant's name is an error, even if one is
private. If your wire values differ from the ordinals, give their
family a distinct name, such as `codes WireAnswer = Empty=7 Data=12`.
Use `Answer::Data` with `answer.tag` and `WireAnswer::Data` on the wire.

Backticks protect a family or member name in a reference. For
``variant Rate = Free | `unit-cost` n:word``, the ordinal
`` Rate::`unit-cost` `` is 1 and its `.mask` is 2.
The same spelling works in ``x in Rate::[Free, `unit-cost`]``.
`nameof(Rate, 1)` yields the bytes of `unit-cost`, without delimiters.
A catalog selected from a row keeps its defining scope in length,
member, `nameof` and `maskof` queries, even when another module
defines a catalog with the same name.
Quoting also works in `match i as Rate`. In that match,
the arm label `` `unit-cost` `` selects 1. A qualifier such as
`` prices.`rate-kind` `` keeps the lookup in the imported family.
With a fragment local named `Rate`, `match Rate as Rate` reads the
local as its subject and resolves arm labels in the family.

Use `static for member in Answer` or `static for (member, value) in Answer`
to generate code for each alternative. Parenthesized selectors and tuple rows
can span lines. For a code family without columns, the pair binds the assigned
value, including any gaps.

A fixed array count can combine integer literals, visible member values,
unsigned column cells and family lengths with `+`, `-`, `*`, `/`, `%` and parentheses. The calculation
uses exact integers with ordinary precedence. Division truncates toward
zero. Divisors must be nonzero and the final length must be positive.
Write the digits of a literal together, including inside parentheses.
Each literal may name a primitive integer type and must fit that type.
For example, `u8[u8(255)+1]` holds 256 octets.
`u8[0x10]` and `u8[1_6]` each hold 16 octets.
`u32[Color::*.len*Answer::*.len]` has six elements and
`u32[Color::Blue]` has two. Parentheses let an array count span
lines in an alias, field or case. In a type, `Color::*.len` denotes
the family size. A family input such as `&u8[Color::Blue+1]` uses the caller’s
`Color` and keeps the arithmetic inside the borrowed type. Fixed counts
apply to every local function parameter
and result, including those after a default input. The comma in
`fn(x:word=1):array<word,1+2>` belongs to the result type.
In a call such as `probe(i: rows[Color.len + Color::Red])`,
a visible place named `Color` supplies the length. `Color::count` requires
a member named `count`.

A count such as `Shape::Pair.cells` reads the column in the same
scope as `Shape::Pair`. Here the input has two octets. A floating or
byte string column cannot supply a count. The
[count proof](../../proofs/lean/ViveProofs/Parser/Layout/Static/Members.lean)
relates the selected cells and the complete expression to the computed integer.

<!-- vive:check -->
```vive
codes Shape columns cells:u8
  Pair 2
pub fn last(v:u8[Shape::Pair.cells]):word => word(v[1])
```

Write `Name=value` or `Name = value` on one line to specify a wire value. Use an [integer literal](#s-lex-001) or a nonnegative integer-valued property of a built-in scalar. For example, [`Last=word.max`](../../python/examples/cpython/lib.vive) assigns the largest word. An explicit value can be smaller than the preceding one. Each bare name takes the next value. All values in a family must be distinct and fit in 64 bits, including the successor of an explicit value. `tag in Family::*` tests membership in the full set. `tag in Family::[First, Last]` means `tag in [Family::First, Family::Last]`. Every listed name must belong to the visible family. Names may repeat. `tag in Family::[]` requires a visible family and always returns false after evaluating the subject. A consecutive set uses one closed interval. The last member can be the largest value of the subject type, including `i8.max` and `word.max`. A sparse set lists its values in declaration order.

```text
codes Event c VIVE_CODES_EVENT
  Start=0x20 Pause Resume
  Stop=0xff

fn known tag:word -> yes:word = tag in Event::*
fn boundary tag:word -> yes:word = tag in Event::[Start, Stop]
```

`known` accepts 32, 33, 34 and 255. `boundary` accepts only 32 and 255. `VIVE_CODES_EVENT(ITEM)` supplies these values in declaration order. If a wire value is sparse, use it as a key in a map or switch. The linked [family resolver](../../proofs/lean/ViveProofs/Imports/Visibility.lean) looks up the provider selected by each lexical binding. An alias preserves the provider’s assigned tags. [Admission and assignment](../../proofs/lean/ViveProofs/Codes/Header.lean) · [Membership](../../proofs/lean/ViveProofs/Codes/Membership.lean) · [Archive round trip](../../proofs/lean/ViveProofs/Codes/Archive.lean)

A static row inside a logical procedure supplies whole names and parts of names. With `name` bound to `Red`, `Color::{name}` selects `Color::Red` and `shade_{name}(x)` calls `shade_Red(x)`. Nested rows can use qualified names from an outer row. Protect each path component as you would in an expression. For example, ``[Rate::`unit-cost`, Rate::`unit-cost`.mask]`` supplies the ordinal and then the mask. A row containing ``values[Rate::`unit-cost`]`` selects the indexed place when the row is used. [Static calls](../../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller)

A `static table` names literal rows for reuse in `static for`, `static expand` and `static codes`. An indented line starts one or more comma-separated rows. A row consists of space-separated cells or a parenthesized tuple. The tuple may span lines at any indentation. The first row establishes the width, and each selector binds that many fields. Use `_` for a field you want to skip. The compiler keeps repeated rows in source order. A named table MUST resolve qualified code operands when the table is declared, including in indices. Each operand uses its own lexical scope. Local catalogs MUST precede the table. In an imported template, a sibling catalog issued by the same instance takes precedence over the provider’s catalog only after its declaration. A column selection MUST name a member, as in `Rate::At.cost`. This applies to both literal and generated tables. An imported declaration cannot leave a code operand for the client to resolve. Bare names and dotted paths remain label data. An inline list retains the lexical scope of each operand, including each index of a path or dimension of an array. An unsigned column MUST supply a `word` operand in a named table, an inline list or a static expression. Its declared width limits the stored value. If `Rate::At.cost` holds 255 in a `u8` column, `Rate::At.cost +% u8(1)` yields 256. In a path such as `items[Rate::At.cost]`, the same cell supplies the index 255.

A literal or generated table follows the naming rules for templates.
Quote a hyphenated name wherever you declare, import or select it.
The quotes preserve its spelling. `Rows` and `` `Rows` `` name the same table.
Write `static table` in the declaration. An input can supply the table name.

```vive
static table `score-weights`
  base 2
  extra 3, base 1

fn score base extra:word -> result:word
  result = 0
  static for value factor in `score-weights`
    result +%= value *% factor
```

Here `base` and `extra` name the inputs of `score`. A second procedure can select the same rows with its own `base` and `extra`. An earlier declaration, a direct or transitive import, or an archived package header can supply a table. Its rows live in source metadata. To publish numeric codes or a spelling lookup, project the selected rows into a `static codes` declaration. [Imported example](../../core/tests/integration/packages/interop_templates.py)

Write operators in expressions and updates. A static row MAY select
a callable or supply its arguments. A row cell, template input or
default MUST NOT consist of an operator or separator, even in
backticks. Backticks escape an identifier such as `` `if` ``.

A literal with a leading minus, such as `-1` or `-0.0`, is one
`syntax` operand. A public default such as `syntax n=-1` keeps
its written spelling in the declaration. With `syntax n=-0.0` or
`syntax n=-0`, `f32(..n)` and `f32(n)` both give negative zero.
Parentheses around a supplied numeral preserve its sign and radix,
including when it occurs in a list or after `..`.

Write a negative integer as one cell, as in `-1`. A primitive integer cell such as `i8(-128)`
keeps its type through generated rows and fragment arguments. For a supplied
negative integer `n`, `[sample(n) sample n]` has three operands. Only the first calls a procedure.
With `static n=-5`, `range<n,0,i16>` has lower bound −5 and `v:i8 := .(..n)`
initializes `v` to −5. To negate a negative bound with `-n`, use a typed cell such as `i8(-5)`.
A generated tuple preserves token gaps on each physical line.
In `(i8(-128), -1)`, keep `i8(` and the bare `-1` intact.
Whitespace after either opening parenthesis, after the typed
value’s minus sign or after the comma leaves the cells unchanged.
The reader checks its bounds even in an unused table. For
`static for x in [u8(255)]`, `x +% 1` wraps to zero.

Append `=` to a static table header to generate its rows with the
selectors available to `static codes`. Each emitted line
has the ordinary table row syntax. For example, the following table
produces `(read_base, 2)`, `(read_extra, 3)` and `(read_base, 1)`
in order. A consumer resolves each reader name in its own scope.

```vive
static table Readers =
  static for field scale in Contributions
    (read_{field}, scale)
```

A generated table can select earlier collections in its own file and
collections from its imports. When a declaration selects generated rows
from another source file, the provider must precede the consumer in the
dependency order. Packages retain the resulting literal rows.

A static list in a procedure or a `static codes` declaration can continue on later lines inside its brackets. Row expansion finishes before call parsing, so each interpolated procedure name sees the row that supplied it. [Multiline example](../../core/tests/integration/source_forms/logical_calls/native_templates.py)

Inside a logical procedure, `static for name in Color` binds one name at a time from a visible code family. Expansion follows declaration order, including when the assigned integers are sparse or decrease. For the first row of `Color` above, `Color::{name}` selects `Color::Red`. The call `shade_{name}(sample)` selects `shade_Red(sample)`. A literal list can select a subset.

A top-level loop accepts single names and tuples. It can select an earlier family from the same file, an imported literal family or a resolved family in a package header. A dependency can export generated code families, tables and nominal types. Each is available through an import qualifier or explicit selection. Within an import cycle, generated names from another file become available to procedure bodies after declaration expansion. Each row generates declarations, and the incoming arithmetic mode resumes after the loop. [Static code iteration](../../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller)

File imports order declaration expansion within a package module. Siblings
in an import cycle form one group. A group that imports no other siblings
has depth zero. Each other group has depth one greater than the deepest
group it imports. Expansion starts at depth zero. Groups at the same depth
publish their generated names together, regardless of manifest order.

For a code family with columns, `static for (member, event, cost, text) in Action` binds the member first, then all three attributes of the same row in schema order. The tuple needs one distinct parameter per field, including the member. Unsigned fields yield word literals, floating fields yield their IEEE bit words, and byte fields yield quoted byte literals. `static for member in Action` selects only the member. Imported package headers provide the same rows to expansion. [Column example](../../core/design/packages.md#attach-attributes-to-named-codes) · [Row reader](../../proofs/lean/ViveProofs/Parser/Family/Table.lean)

Inside a named tuple loop, calls accept both whitespace operands and parenthesized operands. For example, `invoke pair total value tmp ?` passes the current row’s `value` to `pair`. A bracketed table starts with `in [` after the binder.

Write `codes Color c` to request the conventional C macro. Insert an
underscore before an uppercase letter after a lowercase letter or
digit, and between two uppercase letters when the second begins a
lowercase word. Replace hyphens with underscores, capitalize the name and
prefix it with `VIVE_CODES_`. For example, `HTTP2Code` becomes
`VIVE_CODES_HTTP2_CODE`. A symbol that collides or fails the ordinary
macro checks needs an explicit name.

The optional `c VIVE_CODES_COLOR` emits an X-macro in the package’s C header. Its name must begin with `VIVE_CODES_`, contain a suffix and exclude consecutive underscores. For this family, `VIVE_CODES_COLOR(ITEM)` expands to `ITEM(Red, 0) ITEM(Green, 1) ITEM(Blue, 2)`. The generated macro and the Vive expressions use the same order. The family is available through file imports and archived package dependencies. [C and C++ example](../../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller) · [Archive client](../../core/tests/integration/packages/interop_codes.py)

An optional trailing `lookup read_color` declares `fn read_color name:bytes -> tag:word` in the current namespace. It returns the assigned value of a complete, case-sensitive name. An empty input, a partial name, an embedded zero byte or another unknown spelling refuses with the result vacant. A requested lookup compares literal words for small vocabularies. When the compiler can reduce dependent probes within the current storage budget, it selects one candidate using a directory and packed rows, then compares the complete name against a byte table. The sorted bucket search uses four tables. Each private table fits the 65,536-element limit. [Lookup strategy](../../core/Vive/Surface/Frame/Family/Lookup.lean) · [Single-candidate placement](../../core/Vive/Surface/Frame/Family/Lookup/Single.lean) · [Search bodies](../../core/std/code_lookup.vive)

### Attach columns to a code family

Under `columns`, each data row gives a name and one value per varying attribute. The row’s tag is its zero-based position. Put a sparse wire identifier in a numeric column. For example, with the `Event` declaration above, `Action::Begin` is 0 and `Action::event[Action::Begin]` is 32.

```text
codes Action c VIVE_CODES_ACTION lookup action
  columns event:u8<Event> cost:u16 label:bytes
  Begin Start 40 "begin stream"
  End   Stop  12 "end stream"

fn event_for name:bytes -> code:word
  row = action(name)
  return Action::event[row]
```

A named member supplies its index to a declared column of its own family.
`Action::Begin.cost` reads `Action::cost[Action::Begin]` and yields 40.
The same rule applies to floating-point and byte columns. A member's
family identifies the column even if a local place shares that family's
name. A quoted suffix selects a declared column.
`Family::Member.mask` denotes the member's bit mask.
`` Family::Member.`mask` `` reads the column named `mask` at that member.
Use `Family::mask[index]` when the index is a value.

An attributed row can start with a nonempty parenthesized group of names.
Both the name list and a parenthesized byte cell can span lines.
A dedent ends the catalog only outside those groups.
`(Begin Resume) Start 40` expands to `Begin Start 40` followed by
`Resume Start 40`. Each name receives its own row number in the written
order. Lookup, static iteration and the C macro use the expanded rows.
Member names are distinct within their family. A selected lookup column
requires a distinct key for each expanded row.

In an ordinary `codes` declaration, indent every body row past the
header. A one-line `columns` schema and the member rows can use
different amounts of indentation. A declaration at the header's margin
closes the catalog.

In a `static codes` declaration, indent fields beneath a bare `columns` to
group a wide schema across lines. The fields follow source order. Dedenting
to the `columns` margin starts the entries or an `order by name` directive.

Column names are distinct identifiers. An unsigned column may name a visible code family after its width, as in `event:u8<Event>`. Every cell in that column must be a bare member of `Event`. The usual import rules apply. Without a family annotation, a cell accepts an integer literal, a full-width packed literal, a qualified member such as `Event::Start`, or an integer-valued property of a built-in scalar type. In a cell or default, `Event::[]` supplies zero and requires a visible `Event` family. For example, the [little-endian cell layouts](../../core/std/byte_layouts.vive) use `u16.max` for a 16-bit mask. Scalar properties also work in unsigned column defaults and in numeric tables with a column schema. The value must be nonnegative and fit the declared `u8`, `u16`, `u32` or `u64` width. `word` denotes `u64` in code and numeric table columns, including `word<Event>` and `word<Event.mask>`.

With `event:u8<Event> = ..`, each omitted cell selects the member of
`Event` with the same name as its row. A grouped row `(Start Resume)`
selects `Event::Start` and `Event::Resume` separately. Both must exist
and fit the column width. An explicit cell overrides this default.

Use `flags:u16<Event.mask>=0` to select one bit by member name. A `Start` cell stores `1 << Event::Start`, so an ordinal of zero sets the lowest bit. A `0` cell stores the empty mask. The family must be visible and the selected bit must fit the declared width.

Give a column a default with `event:u8<Event> = Start` or `cost:u16=40`. A positional row supplies columns in declaration order. After the last required column, it may stop or give remaining overrides in declaration order as `name: value`. A row with fewer cells than the position of the last required column supplies each required cell in order. In a row with named overrides, place each `name: value` at the defaulted column’s position among the required cells. For `columns event:u8<Event> = Start cost:u16 label:bytes = ""`, the row `Begin 40` takes the default event and label, and `Begin 40 label: "ready"` overrides the label. The rows `End Stop 12`, `End event: Stop 12` and `End Stop 12 ""` all supply the same three values. `End Stop 12 label: "done"` names the final override. A row may name a defaulted column once. The compiler restores the full row before checking types, resolving names or selecting a lookup key.

An indented `static codes` declaration takes the same header options
and optional column schema as `codes`. Use literal rows, bindings,
guards and nested `static for` loops in a `static codes` or
`static table Name =` declaration. Each selected block emits rows in
order. A statement fragment cannot supply rows with `expand`. To
share the generator, put the declaration in a family and pass it
the collection. [Text rows](../../core/design/packages.md#derive-a-lookup-from-several-code-families)

An expression in a static initializer or guard keeps the supplier of
each catalog selector, including references to earlier parameters in
a default. A primitive integer keeps its type through defaults and
static expressions. Code assignments, attributes, numeric table entries,
layout values, `tabulate` counts and physical instructions use the
supplied integer's digits. A literal static table retains the type even
when another cell is a label such as `codes`. Each integer must fit
its own type and the value must fit the declared destination.
A count cannot join digits across whitespace.
Parentheses around an untyped numeral preserve its value.

An index in a static row can use one nonnegative primitive integer literal.
The value MUST fit its declared type. For example, `items[u8(3)]` supplies
`items[3]`. If a typed binding supplies the index, the same rule applies.
For `k=Q.Rate` and `m=Q.Rate::At`, `items[k::At.amount]` and
`items[m.amount]` read the named column. Each selector uses the catalog
in the file that supplied its input.

A family, namespace or declaration loop can emit either projection. The
header and column schema take the enclosing bindings. Member selectors
read the collections visible at the outermost expansion site. A selector
written in the family resolves in its defining file. An
argument keeps its caller’s scope. Each selected name keeps that origin
through nested loops and integer column references. An inner row
shadows enclosing bindings only inside its block. Interpolation in a
member name takes the current row’s value. Later declarations can select
the resulting collection.

A loop can bind members or tuples from the same families as a top-level declaration loop, or from an explicit list on its header line. Without columns, each expanded row uses ordinary code numbering. For example, `member=value` inside `static for member value in Color` copies each name and its assigned integer, including gaps. Use braces to combine a binding with part of a name, as in `Hue{kind}::{member}`. Tuple bindings use the same attribute representations as procedure loops. Families used to evaluate a tuple must already be visible in the file. In both `codes` and `static codes`, the catalog name in `cost:u8<Event>` or `Event::Start` resolves where it was written. A sibling from the same instance takes precedence. To use a caller’s catalog, accept it as a template input and write `cost:u8<Book>` or `Book::Start`. In a byte cell such as `(..Event.text Book::Start.text)`, each piece uses the file that supplied its catalog name. With a bare cell, the annotation supplies the catalog even when the member name came from the caller.

Use `static name := value`, `static if` and `static else` among projected rows
with the same constant expressions as a procedure. Write one
identifier for `name`. Inside a template it MUST be a local distinct
from every formal parameter. A static argument can supply the value
on the right of `:=`. A binding is in
scope for the following rows of its block. An `else` belongs to the
preceding `if` at the same indentation. Only the selected body emits
rows or evaluates nested directives. The resulting members determine
the ordinals, lookup and C header. A changed input can cause a previously
excluded member to enter the catalog. These rules also apply when the
input comes from a compiled package.
[Derived catalog](../SYNTAX.md#derive-a-catalog)

In a projected row, `(alias_{member} member)` names two entries with the same cells. A parenthesized name list may span physical lines. The current iteration binds its operands. Names in the list stay literal even if they spell `expand` or `fragment`. In a catalog without columns, an assignment inside the list can have whitespace around `=`, as in `(First = 2 Done)`. The compiler substitutes the loop bindings and expands each group before sorting. Place `order by name` before the first member row, after any schema, to sort the expanded rows lexically by member name before the compiler assigns values. Duplicate names are errors. Name lookup, lookup by a byte column, static iteration and the C header all use this final order. [Combining code families](../../core/design/packages.md#derive-a-lookup-from-several-code-families)

A parenthesized byte cell joins its pieces after static substitution. A quoted
piece supplies its literal bytes, and `..` supplies the exact member name. For example, the row
`(input output) ("missing " .. " field")` supplies `"missing input field"` and
`"missing output field"` in a column declared `message:bytes`. A loop may
supply a quoted piece such as `reason` in `("transfer " reason " failed")`.
Each piece has the ordinary byte-literal escaping rules, so a `\x` escape
takes both digits from its own quoted literal.

Quote each hyphenated component of a catalog path in column types,
field groups and cells. For example, write `` u8<`my-data`.Flags.mask> ``,
`` ..`my-data`.Keys:u8 `` and `` `my-data`.Flags::Start ``.
For a hyphenated variant case, use a qualified cell such as
`` Flags::`in-use`.mask `` in an ordinary unsigned column.
In a template, quoting the first component keeps it literal when a bare
input has the same name. A byte cell such as
`` (`Keys`::Start.text ..Keys.text) `` can therefore join bytes from
the defining file and the caller in the order written.

In a `static codes` row, write `..Family.field` inside the parentheses
to insert all the byte values in that column. The source family must
be visible to a static loop at this declaration, and `field` must have
type `bytes`. The compiler joins the decoded cells in their final row
order, including any `order by name` applied in the source family.
Include separators in the contributing cells. To insert one cell, use
`Family::Member.field`. The member is selected by its assigned row
number and the field must have type `bytes`. Both pieces can use loop
bindings, as in `(Kind::tag.annotation ..Arg{kind}.label)`. The resulting cell is a literal for
indexing, lookup and export. [Example](../SYNTAX.md#read-code-columns) · [Splice order](../../proofs/lean/ViveProofs/Parser/Family/Projection/Splice.lean)

Write `Family::column[row]` in a logical procedure to read an attribute by index.
The family follows the same visibility rules as a qualified member.
A local place named `Family` keeps its dotted field selection. The index
is evaluated once. An out-of-range read refuses.

Each unsigned column generates a `Family.column` table in source row order. The procedure `event_for` returns 255 on `"End"` and refuses on an unknown name. A `bytes` column takes a [text or byte literal](#s-lex-001), including embedded zero and hexadecimal escapes. Indexing borrows the selected literal as immutable `bytes`. The result accepts the usual byte selectors and windows directly, as in `Action::label[row].len`, `Action::End.label[0]` or `Action::label[row][1..]`. The row is selected before the next coordinate is evaluated. Underscores are part of names. `A_B::cost[row]`, `A::B_cost[row]` and `A_B_cost[row]` select three distinct declarations. The exported header records the exact bytes. A C macro row carries the member name, dense index and all attributes in schema order. A byte attribute supplies a C string literal there. [C++ example](../../core/design/packages.md#attach-attributes-to-named-codes)

Write `codes Action c VIVE_CODES_ACTION lookup action by label` to select the `label:bytes` column as the lookup key. With this header, `event_for` returns 255 on `"end stream"`. Each key must be nonempty and distinct after decoding the literal. UTF-8 text and escapes contribute their exact bytes, including zero and values outside UTF-8. Lookup compares the complete sequence and returns the row number. A miss refuses with the output vacant. Other byte columns can contain empty or repeated labels. [All-input lookup theorem](../../proofs/lean/ViveProofs/Codes/Lookup.lean) · [Column keys](../../proofs/lean/ViveProofs/Codes/Lookup/Labels.lean)

In a declaration `family` or `static for`, a numeric table can take
its name, column names, widths and row values from the template. The
optional offsets name and width can also come from bindings. Write
the `table`, `columns` and `offsets` keywords directly. Each
expanded declaration must satisfy the ordinary numeric table rules.

Each code or numeric table declares its own column types.
Adjacent names share the next written type in that schema, so its last
name must have a type. In `columns count:u16 low high:u32`, `low`
and `high` both have type `u32`. Numeric table rows fill every column. A
numeric column takes a width or a floating type. Family annotations
and defaults belong to `codes`. A default applies only to its named column.
For example, `columns count:u16 mode:u8<Mode>=Slow` takes `count` from
the row and defaults `mode` to `Mode::Slow`.
Imports and archives expose the resolved schema.
Index a numeric column with `table::label[i]`. The table name and
column label remain separate identifiers. For example, `A_B::x[i]`
and `A::B_x[i]` select different columns. Neither creates a source
binding named `A_B_x`. In one file, a code family and a numeric table
can share a name if their column labels are distinct. Each declaration
has its own visibility. With a local array named `Rates`, `Rates[i]` reads
its element. `Rates::cost[i]` still reads the column and supplies its
value type to a generic constructor.

Quote a hyphenated name when declaring a column table or a flat `f32`
or `f64` table. Quote it again in imports and lookups. For example,
`` `Rate-2`::amount[i] `` and `Rate_2::amount[i]` select distinct tables.
Integer-width table headers and their offset names use Core’s physical
spelling.

A floating column uses `f32` or `f64`. Each cell in a code family or
numeric table accepts a decimal such as `16`, `-0.0` or `1e3`, or
an integer ratio such as `1/3` or `-22/7`. Write the numerator and
denominator in decimal with no spaces around the slash. Both allow
digit separators. Only the numerator can take a minus sign, and the
denominator must be positive.

The compiler rounds the exact value once to the column's precision,
to nearest with ties to even. For example, `-0/7` gives negative zero.
A Surface index expression returns the float. A Core table read sees
its bits in a `u32` or `u64` word. C99 and C++17 macros expose the
same numeric constant, including signed zero and signed infinity.
[Column cells](../../proofs/lean/ViveProofs/CodeColumns/Cells.lean) · [Floating tables](../../proofs/lean/ViveProofs/CodeColumns/Projection.lean)

The [column elaboration theorem](../../proofs/lean/ViveProofs/CodeColumns/Document.lean) characterizes successful reading of a schema and every cell. The [projection lemmas](../../proofs/lean/ViveProofs/CodeColumns/Projection.lean) identify each numeric table entry and byte payload in the emitted declarations. Re-reading the [normalized attribute header](../../proofs/lean/ViveProofs/CodeColumns/Archive.lean) restores the original name index. The [header reader](../../proofs/lean/ViveProofs/Codes/CHeader.lean) checks the actual emitted X-macro against the original declaration. It proves callback order, tag and argument spelling. For a numeric float, the parsed hexadecimal coefficient and signed exponent denote the exact source value and recover its bits. For a byte label, printable characters and three-digit octal escapes recover the exact input bytes. A certificate for both the lookup and header equates a search hit with the corresponding macro row. The host supplies preprocessing, math-header constants and C evaluation.

For a signed decimal in a floating column, the [rounding proof](../../proofs/lean/ViveProofs/Arithmetic/Floating/Decimal/Columns.lean) starts at the literal’s digits and exponent. It identifies the single binary32 or binary64 result of rounding the exact decimal ratio to nearest, ties to even, and connects those bits to the value written in the C header.

### Expand declarations at compile time

A top-level `fragment Name(parameters)` defines a reusable sequence of source lines. An indented `expand Name(arguments)` inserts them at the call site before locals and control flow are elaborated. Parameters and arguments follow the declaration-family substitution rules. A fragment can use the caller's places, labels, arithmetic mode and refusal continuation. A file can expand its own fragments or a public fragment under a qualified or selected name. A fragment can expand another visible fragment. Recursive expansion is rejected at the recursive use. Within an assembly leaf, an ordinary `|` line retains its assembler text exactly. In a family, static expansion or fragment, start a line with `|>` to substitute a nonnegative integer or a bare identifier for a braced name. With `width` bound to 16, `|> movq ${width}, %[result]` uses the immediate `$16`. Bare assembler words are literal. Inside an assembly leaf, an `instructions` header also accepts indented lines with literal registers and punctuation. Those lines keep their operands and comments even when a name matches a template parameter. An `expand` call inside the block uses the enclosing template bindings for the fragment name and its arguments. An optional register role in that header, such as `instructions sum:%xmm0`, substitutes the literal register for a whole operand named `@sum` in the block. A marked role can also occupy a complete component in an address such as `(%rax,@index,4)` or a brace suffix such as `@sum{@mask}`. With `instructions .. sum:%xmm0`, a bare `sum` operand also names that register. Write `sum:!%xmm0` to declare `xmm0` as a clobber of the current target at the same time. [Register roles](../../core/spec/SPEC.md#native-assembly) A bare parameter named `instructions` still substitutes as usual. [Assembly templates](../../core/tools/native.md) Execution and native-library exports use the owning procedure's existing frame.

A template name can be a dotted path in the visible scope, as in
`instantiate layout.Rows` or `expand layout.Count(row)`. The whole path
identifies the template. Put backticks around a hyphenated name in
both the declaration and the call, as in ``expand layout.`count-rows`(row)``. In
`expand next(next)`, a private place named `next` supplies the argument
and the visible fragment named `next` receives it. If `next` is a syntax
parameter, `expand next(x)` uses the supplied name. Use
``expand `next`(x)`` to select the literal name. Literal template calls,
procedure calls and constructors use the defining file's bindings, including private helpers.
A local function in a generated procedure shadows a helper of the same
name, even under a namespace. A nested fragment's literal call keeps
the fragment's binding.
Code members and static row selectors follow the same rule at declaration
time and in procedure bodies. A procedure, type, code family or table from the same
`instantiate` takes precedence within its namespace. A generated code family
can share its name with a type from the template’s file.
A stored closure, `impl Read for Cell` and `dynamic Port = Read` each select
the whole interface this way, including a private one. The worker in
`get = read` follows its own spelling's origin. A nested fragment from
the defining file still uses its own bindings.
[Interface selection proof](../../proofs/lean/ViveProofs/CoreSyntax/Import/Methods.lean)
In `fn read:Whole`, `..Args` and `..left:Args`, a literal name selects an
earlier signature in the same copy or, failing that, one visible where
the family was declared. This includes private signatures and imported
input groups. A generated signature becomes visible at its `instantiate`
and retains its types, defaults and spliced inputs when another family
uses it. A closure written as `fn:Whole` or `fn(..Args)` in a fragment
also uses the signatures visible at its definition. Pass a name as an
argument to use the caller's binding. Forwarding preserves that origin.
[Template origin proof](../../proofs/lean/ViveProofs/Parser/Family/Pass/Groups.lean) ·
[Signature selection proof](../../proofs/lean/ViveProofs/Parser/Headers/Signature.lean)
A generated procedure can refer forward to a sibling type. A family that
declares `frame {Name} value:T` can select it with `%{Name}` in a sibling
procedure header. In a generated
namespace, a sibling emitted by that provider is local to the namespace. A name
supplied through a template parameter uses the file that supplied it.
Forwarding a name or selecting it from a literal list preserves its origin
in fragments and declaration families, including nested loops. Type names
keep their origin in local functions and the inputs and results of indexed edits. An explicit
record opening such as `expand AcquireEmpty(Selection(..))` supplies the
fields of `Selection` as caller places, even for an imported record.
Passing just `Selection` lets the template inspect its layout. If the
template writes `(..)`, the fields do not name caller places. In a
list such as `[T(..)]` or a default such as `labels=T(..)`, the type
and the opening keep their respective scopes through nested loops
and later defaults.
A table, code family or variant authored in the caller’s file can also
supply names in the caller’s scope. For example, in `instantiate Make(Keys)`,
the author of `Keys` is the file that declares it inside `Make`.
Collections from another file cannot grant access to caller names.
Their labels used as types or workers resolve in the template’s scope.
This applies to protected names such as `` `Widths` `` and to re-exports. To select a field on caller
storage, pass its receiver and write `receiver.{field}`. To supply a
complete place directly, pass an inline list such as `[data[index]]`.
In a default list, a literal name belongs to the provider and a
reference to an earlier argument keeps that argument’s origin.
A fragment that passes a table written in its own file to a second
fragment can supply its own workers, even when a third file invokes
it. Forwarding a table argument preserves who supplied it.
For example, in `static for task in [read callback]` each iteration
of `task(x)` uses the binding of its own cell. The template can use
a private `read` even if its client supplies a different `read` for
`callback`. The first component of a generated name supplies its scope.
For example, `{task}_native` uses the cell's scope and `native_{task}`
uses the template's. In a generated record, variant, resource, alias,
procedure header or body, each type name uses the scope of the file
that supplied it. For `Lane<Arg>.max.bits`, the template can supply
`Lane` while the caller supplies `Arg`. A place shadows a type name
only once visible. In `Unit:Unit := Unit.max`, the initializer reads
the type's limit. The same scope rule applies to `Unit.from_bits(x)`,
`type.size n Unit` and each family in an array count. When the client
passes `Lane` for `Arg` in `u8[Lane::*.len + Arg::First]`, the two terms
can refer to different families. Parentheses preserve each name’s scope,
so `(Lane).len` still uses the template’s family even if the client uses
the same spelling. In `type.size(n, Unit[(Lane).len + (Arg).len])`,
the element and both counts follow these scopes independently. Use parentheses
when a layout instruction’s type operand contains spaces. Pass a complete
type as one template input to use the client’s names. For example,
`expand Size(out, Pair<u8, array<u8, (Lane::First + 1)>>)` supplies two
inputs. Commas inside the type stay within the second input. The same
rule applies in `instantiate` and in a private type default.
A public template can forward a complete earlier type input with
`syntax Base, syntax T=Base`.
A specialized call such as `width<u8,array<u8,(Lane::First + 1)>>()`
likewise supplies one captured value. Its count uses the names visible
where the call was written. Write `x < y` with a space before `<`
when later operands could complete a type list. In `expand Compare(x<hi-gap,lo>(y))`,
`hi-gap` is subtraction, so the call has two comparison inputs. A
negative range endpoint or subtraction in an array count stays in the type.
Shared interface inputs, member signatures, receivers and associated
types in `impl` or `dynamic` follow the same lexical scoping rules.

A type parameter, including an interface’s `Self`, shadows named types
in the scope that supplied the parameter name. In
`record Pair<Pair,B> front:Pair back:B`, the first field uses the
parameter. `Pair(...)` still constructs the record. A literal from
another scope must resolve there. Pass a type argument to a template to use
the caller’s parameter in that scope. For example, a
fragment’s private `Tag = u8` keeps its width inside a caller with
`<Tag:integer>`. Passing the caller’s `Tag` as `Shape` selects the
parameter. In a family, `<{Bound}:integer>` uses the supplied name as
the parameter.
For example, if a fragment writes `cell:Mark<Arg> := Mark<Arg>(x)`
and receives `Unit` for `Arg`, the defining file supplies `Mark`
and the argument's file supplies `Unit`. The same rule applies to
`fn extract(x:Mark<Arg>):Arg`, `signature: x:Mark<Arg>` and
`places x:Mark<Arg>` in a family. A literal in a default
belongs to the declaring file. Recursion is determined by the
definition site, so aliases denote the same template and equal
spellings in distinct modules can denote different templates.

A statement fragment names each place it uses through an input or a
private binding. This includes the root of an opened product or
an element edit. An input for `row.left` permits further projections
of `row.left`. Appending `2` cannot select the caller's `row.left2`.
Give the fragment the whole name, or pass `row` and select `.left2`.
In an identifier slot the completed spelling MUST be one name.
A deferred component keeps its supplying scope until the active
row completes it. The ordinary rules for quoted names, including
hyphens, protected names and duplicate declarations, still apply.
An unexpanded row MUST NOT diagnose an unfinished or invalid join.
A join such as `{root}{tail}` with `row,.left2` MUST fail with
`S_SYNTAX`. Write `{root}.{field}` with `row,left2` or supply the
whole path `row.left2` to one syntax input. Keep each index and
arithmetic operand at its own evaluation site. Likewise, write
`0..{hi}` or supply a complete range. `0{mark}{hi}` with `mark=..`
MUST fail. A computed suffix such as `Item{(i+1)}` completes a name.
A value or length may also be a single numerical literal, subject to
the receiving type. For example, `{idx}0` with `idx=1` MUST still
supply the integer `10`. An inserted exponent sign or unary minus in
one literal MUST NOT act as a binary operator.
A complete `..` operand in an argument list retains its forwarding rule.
The first component of a generated name can still select a type or
other declaration in the caller's module. A local function requires
its complete name as an input. A partially supplied name can select a
module procedure even when a local function has the same name. A
namespace or local function in the caller cannot redirect a literal
call in the fragment. A bare forwarding range selects from
those bindings, even on a later line inside parentheses. This includes
required `syntax` inputs. For example, if `put` takes `syntax Key`,
`expand put(..)` needs a binding for `Key`. A private type, catalog
or helper declaration with that name does not supply the binding. Pass
it explicitly, as in `expand put(dst,Key)`, or bind the name in the
fragment. An optional input keeps its default. A missing forwarded
value or syntax binding points to `..`.
When a family generates a procedure and supplies the fragment name,
the range takes required syntax from the template bindings available
at expansion. A family parameter or a declaration-level `static for`
can supply `Key`. To offer a procedure input, local or statement
column as syntax, write it explicitly, as in `expand put(dst,Key)`.
Captured values and places still use the procedure’s visible roles.
If the caller supplies a range or an expression containing one as
syntax, that range selects from the caller's scope.
Passing the syntax on to another fragment preserves this choice.
For example, a caller can supply `(dst,..)` for `syntax tail` in
`expand put tail`. A `Key` input of the receiving fragment cannot
redirect the caller’s range. A value bound as `Key:word` can also
supply `syntax Key`. If the receiver uses `sizeof<{Key}>()`, the
type `Key` is resolved in the file that declared the binding, even
when another helper passes on the range.
When a static loop supplies a place name as syntax, each copy forwards
the name selected for that row in the scope where it was supplied.

A label declared by the fragment belongs to that invocation, including
each copy in a static loop. Jumps, refusal handlers and explicit call
edges to it use the same label.
To share a label across an expansion boundary, the caller MUST
supply its complete name as a `syntax` input. A fragment that receives
`ready` as `p` MUST NOT jump to or define the caller's `ready_next`
with `{p}_next`. The caller can assemble the name before passing it.
In a logical body a private label can have a literal prefix, as in
`next_{p}:`. [`ScanUtf8`](../../core/std/utf8.vive)
uses `{truncated}:` to define the supplied label so a failure in the
caller's block can jump to it. The fragment owns `scan` and `invalid`.

For example, [`expand IndexedQuick child ..`](../../core/std/slice_unstable_by.vive)
passes the child, the sorting procedures, the bounds and the policy to
[`IndexedQuick`](../../core/std/indexed_sort.vive). Inside the fragment
`invoke heap child .. lo hi ?` forwards the policy if the worker
requires it. The fragment imports `order_small_partition` in its own file.
Declaration families can use the same forwarding. For instance,
[`instantiate ByteLookups(false, ..)`](../../core/std/byte_translate.vive)
supplies the caller’s `byte_translate` and `translate_row_blocks` procedures.
A fragment that needs a sibling takes it as an argument.
[`HashBuckets`](../../core/std/hash_buckets.vive) forwards its `home` through
`ScanQuery` to `ScanBuckets`. [`Float16Line`](../../core/std/float16_rows_api.vive)
takes the prefix of the caller’s cell workers. A separate family can
supply a worker too. [`instantiate Int32Rows([], ..)`](../../core/std/int32_rows.vive)
passes the integer layout from an earlier `instantiate Int32Layout`.

Every statement fragment invocation requires the literal keyword `expand`, including in another fragment, an assembly block or a generated procedure. An ordinary call never selects a fragment. Adding a procedure, local function or constructor with the same name leaves an explicit expansion unchanged.

An assembly declaration or `asm fragment` can select whole clauses at the indentation of `target`, or individual rows inside `instructions`. Each instruction block introduces a scope and inherits the enclosing bindings, including those of a declaration family. A selected `expand` call receives its enclosing bindings, and an inactive branch makes no calls. Source comments can occupy a row, precede a call or selector, or span its grouped operands. Comment markers on literal machine instructions remain part of the GNU assembly text. At each scope’s margin, `static for` visits a literal list, range or named table in order. Selectors follow the lexical rules of the surrounding family or fragment. Literal names refer to its own declarations, including earlier output of this call. A parameter may supply a literal list or a name from the caller. `static if` and `static else` use the same condition and indentation rules as in a procedure. `static name := value` binds a Boolean, a checked integer or a code member’s name for subsequent siblings in that scope. Nested selectors can use the enclosing bindings. In an `instructions` block, including rows supplied by a fragment, a bound `{name}` interpolates even after an immediate marker such as `#`. Register roles, named operands and unbound braces retain their machine syntax. Call the fragment with `expand`. See the [native assembly guide](../../core/tools/native.md) for a complete example.

Each family parameter, fragment input, private local and static loop
column binds one identifier. Quoting an ordinary identifier MUST keep
its identity. For example, `cell` and `` `cell` `` name the same
binding. Quote a reserved name such as `` `true` `` to distinguish it
from the Boolean literal. A header MUST reject repeated names after
removing the quotes. Repeated `_` discards in a row are allowed.

Use braces to interpolate a name, as in `prefix_{cell}`. Braces
cannot declare another binding. Write each control and separator in
the template itself. In `fn name<Kind:ord>:Group:word`, the worker
name, bounded type parameter and signature can be supplied. The
`fn` keyword cannot be supplied or assembled. An argument MUST NOT
change the grammar of the declaration that receives it. Pass places,
functions and fragment targets whole.

An `expand` or `instantiate` call MAY use one complete `..`
argument. Write both dots at the call.
Operands before it bind the leading parameters. Operands
after it bind the trailing parameters. The intervening range can be
empty. Commas separate parenthesized operands. Each attached group
in a bare suffix is one operand. A range inside an expression
belongs to that operand. The opening parenthesis of a call list
MUST be written at the call. A substituted group occupies one
operand even at the start of a bare list.
A template syntax argument or default MUST NOT supply a `?` token,
even when the body ignores the input or the caller overrides the default.
To select a vacant slot, declare `signature Slots out?:word`. A family
can accept `Slots` as `S` and emit `pub proc run :S -> out`.

In declaration order, each required parameter in the range MUST
use the binding of its identifier at the call. An escaped ordinary
name has the same identity as its unescaped spelling. The input’s
lexical owner and private bindings survive nested calls. A supplied
fragment target requires a visible binding for each structural
input forwarded to it. An optional parameter in the range MUST
use its own default. Captured values are evaluated in order before
the fragment’s statements and its `..body` splice.
A default referring to an earlier input MUST use that input’s
binding at each invocation.
[Template examples](../SYNTAX.md#forward-template-arguments)

In a logical procedure, `static bytes SYMBOL` or `static bytes SYMBOL as LOCAL`
introduces a read-only `bytes` view in the current lexical scope.
The alias requires a literal `as` and a place name. In `` static bytes levels as `ramp-data` ``,
only `levels` names a [package data symbol](../../core/tests/integration/packages/data/lib.vive).
In a fragment, `static bytes levels` binds a private view named
`levels` for each invocation. The package data keeps its symbol.
The [package](../../core/design/packages.md#compute-a-shared-byte-array-at-build-time)
supplies the symbol and extent. Ordinary byte access, subview and loan
rules apply. A capture creates no new return lifetime.

`static for field in Limits(..)` visits a visible product in field order.
A logical body can select a record declared later in its file.
A declaration loop or a projection into `static codes` or `static table`
can use an imported product or one already declared in the file.
`static for (field, index) in Limits(..)` also binds the zero-based
position. Write the declaration name even for a generic record. Type
arguments do not affect the field names. For example,
`type Message = Box<bytes<Packet>>` lets `Message(..)` select the
visible fields of `Box` even if the supplier keeps the wire layout
`Packet` private. This selects labels only. You cannot construct
a `Box` whose type argument is a borrowed byte view.
Substituted accesses use the
types and permissions of their actual places. Enumeration cannot reveal
private layouts, select a variant case or inspect a type parameter.
A name without `(..)` selects a table or code family. Adding a catalog
with the product’s name cannot redirect a field selection. Both forms
accept qualified names. A syntax input or a cell in a static list or
table can supply the whole selector, including `(..)`. The binders
must fit each selected collection.
A table and a code family of the same name are ambiguous.
In the [pixel example](../../core/spec/examples/static-named-rows.vive),
the product takes its field names from the table. The declaration loop
visits both `Pixel` for weights and `Pixel(..)` for positions. The
statement loop uses each field’s position to read its weight.

Static queries and constant set members follow the same lexical rule
as annotations. A type name passed to an imported family belongs
to the caller. A literal selector uses the provider's bindings.
If this call has already emitted a type, table or code family of that
name, later selectors use the emitted declaration for that category.
The rule holds across nested blocks and successive loop rows. An
imported family’s literal in a field spread or code column keeps the
binding at that row. Later output cannot redirect it. The scope ends
with the call. Each copy of `instantiate` in a module loop starts a
separate call. A generated procedure body or array dimension can refer
to a declaration that appears later within its own call.
Neither `T.bit_width` nor `static for field in T(..)` can inspect a
procedure's open type parameter `T`.
[Procedure lookup](../../proofs/lean/ViveProofs/Parser/Layout/Origin.lean) ·
[Named row syntax](../../proofs/lean/ViveProofs/Parser/Family/Grammar/Static.lean) ·
[Field origin and order](../../proofs/lean/ViveProofs/Parser/Family/Table.lean) ·
[Catalog selection](../../proofs/lean/ViveProofs/Codes/Access.lean) ·
[Ordered expansion](../../proofs/lean/ViveProofs/Parser/Family/Composed/Reader.lean)

One bare parameter takes each literal cell as a row. For example,
`static for field in [start count]` selects `start` and then `count`.
Commas between these cells are optional, including across lines of a
continued list. In `static for name mode in [fast 1, exact 2]`, spaces
separate names and cells, and commas separate the two-cell rows. This binds the same rows as
`static for (name, mode) in [(fast, 1), (exact, 2)]`.
A grouped header also works with `static expand` and named tables.
An indexed cell or a quoted string still occupies one position.
An indexed place such as `rows[cursor].value` is resolved at each use in
the selected statements. Nested static tables can forward that cell. A
change to `cursor` between two uses changes which row the second selects.

A static range such as `static for i in 1..4` binds one name to
the decimal integers 1, 2 and 3 in order. As in an ordinary count loop,
the lower bound defaults to zero. `..` excludes the upper bound.
`..=` includes it, even when it is the largest word.
Either bound can be an integer, a static binding, a code such as
`Span::First`, a property such as `Color::*.len`, or an expression such as
`(width / 2)`. A member, column or property name may be quoted. Inside parentheses
a line break can precede the range marker or separate a member from its
qualifier. In a declaration or procedure body, the full range or named
selection belongs on the logical line of `static for` or `static expand`.
A new row beginning with `..` after a named selection belongs to the body. The bounds read the enclosing
scope in source order.
Computed bounds follow the word arithmetic and conditional evaluation
rules of a static initializer. For example, `static for i in 1..Color::*.len`
skips ordinal zero, regardless of the family's assigned integers.
A start above the limit produces no rows. At equal endpoints,
`..` gives zero rows and `..=` gives one. In
`static for pos, i in 1..4`, the row position `pos` still starts at zero.
The same selection works in declaration loops and `static expand`.

In a logical procedure, `.(static for i in ..4 => base + i)` supplies
the four operands of a positional constructor. A fixed array can use
`[static for i in ..4 => base + i]`. A value call can use
`target(static for field in Names => read(field))` to supply one
positional argument per row. A local byte table can
use `rows:bytes[] := [static for n in ..4 => data[n,1]]`.
[Columns](#update-places-and-branch-on-a-condition) use the same
selection for `each`, `all` and `any` and require at least two rows.
Inside parentheses, the selection and its expression can span
lines. The expression supplies the entire
list, one operand per row in selection order. Calls, constructors and
tables apply their usual arity, type and loan rules. Each selected expression is evaluated in turn, and
a refusal prevents later operands from running. An empty selection
emits no operands. A selected expression may contain another
selection. Its header sees the enclosing row. From `=>` to the closing
delimiter its binders shadow outer names. A range `..` can select
the bound place even when no fragment input shares its name.

In a logical procedure body, `{(` begins a computed word. After static
substitution the expression through the closing `}` must contain only
integer literals, parentheses, `Family::*.len` for a selected code family
and binary `+`, `-`, `*`, `/` or `%`. As in fixed dimensions, each typed
literal must fit its primitive type. Arithmetic is exact and division
truncates toward zero. A zero divisor or a final result outside 0
through 2⁶⁴ − 1 is an error. The decimal digits form
a literal such as `{(4 * i)}` or a suffix of an adjacent name such as
`w{(i - 1 + 4) % 4}`. An excluded branch contributes no expression. [Expression and suffix proof](../../proofs/lean/ViveProofs/Parser/Layout/StaticWord.lean)

A fragment that appends a computed suffix MUST NOT gain access to an
existing caller place, even if the caller supplies both pieces separately.
The caller can pass the complete computed name. A worker can declare
that name as its own parameter without exposing the caller's place.

In an unparenthesized selection, a comma after the first binder assigns
it the zero-based position of each row. For `static for i, field factor
in [hi 2, lo 4]`, the first expansion binds `i` to 0, `field` to `hi`
and `factor` to 2. The second binds those names to 1, `lo` and 4.
The same rule applies to `static expand`, named tables and counted
ranges. A position counts declaration order, even when the assigned
code values are sparse. The duplicate-name rule includes the index.

Write `static for` or `static expand`, the column names and `in`
directly in the template. Each column binds a local identifier. The
names must be distinct from each other and from the template inputs.
Quoting the same identifier does not create another binding. A bare
`_` skips one field and may repeat. The same rules cover declarations,
derived catalogs, assembly fragments, statements and operand lists.

With a list input `rows`, write `static for tag value in rows`.
The row `First 3` makes `Item_{tag}=value` publish `Item_First=3`
in a [derived catalog](../../core/tests/integration/source_forms/logical_calls/families.py).
The header `static for {tag} value in rows` is invalid. To assign
a caller's value named `field` to each member, write
`static for member in Limits(..)` with `target.{member} = field`.
See the [field operations](../SYNTAX.md#visit-and-copy-record-fields).

An inner selector reads the enclosing scope before binding its columns.
Given `static n := 3`, the body of `static for n in ..n` receives
0, 1 and 2 in turn. Dedenting restores the outer binding. Each cell
in a supplied list keeps its own scope. A table name resolves at
the selector's site.
A named static table supplies the tokens stored at its definition.
The selector does not substitute template arguments or local static
bindings into them. For a cell spelled `amount`, a generated read
uses the runtime place `amount` even inside `static amount := 3`.
An inline list `[amount]` at that site supplies 3. If the loop binds
`cell` to either value, an inner `static amount := 5` leaves `cell`
and `{cell}` unchanged. Nested operand selections follow the same rule.
A forwarded list, grouped expression or projected path occupies one cell.
For example, `.(static for field in [p.y p.x] => field)` supplies
`p.y` followed by `p.x` as constructor operands.
Code-family members keep their spelling even if an outer parameter
has the same name.

A declaration family or assembly fragment binds each `static` input
before generating source. A bare input supplies a complete operand.
An ordinary statement fragment distinguishes four operand modes.

| Parameter | Meaning at an `expand` site |
| --- | --- |
| `value` or `value:T` | Initialize one private place, with the inferred or specified type. |
| `place dst` | Bind an ordinary place alias once, including any subscript calculation. Reads and writes use that place. |
| `static n` | Bind a compile-time constant as with `static n := expression`. |
| `syntax term` | Substitute caller syntax at each use. The body decides when and how often to evaluate it. |

A value annotation can use a quoted type name, as in `` row:`byte-lane`[] ``.
Initialize operands in declaration order before the first statement or
`..body`. A refusal takes the caller’s refusal path immediately.
Value reuse, owner transfer, loans and cleanup obey the rules of the
corresponding ordinary declarations. A trailing default uses the same
mode as an explicit argument. In `fragment Add(place dst, n, delta=n)`,
omitting `delta` reads the saved `n` and never repeats its initializer.
The same rule holds for quoted places. In
`` fragment Add(place `true`, `if`:word, step=`if`) ``,
`step` defaults to the captured word. `..` forwards that word and the
place as operands. A caller's unrelated `` `if` `` cannot affect the
default. As in a procedure, quote a place named `true` or `false`.
A fragment can forward a private place named by a keyword. When a
static column shadows that name, explicit and forwarded operands
resolve to the selected place for the duration of the loop.
A cell containing a private keyword keeps both its spelling and its
place. For example, a column selecting a private `let` can introduce
a declaration at the start of a statement or read that place as a value.
In a row, a field or index path resolves its root and each bare index
in the scope where it is written. A private receiver takes precedence
over a type endpoint. Field labels and qualified code names keep their
spelling. Each index, including an index by a qualified code, retains
its own lexical scope when a nested row selects the path again.
A call expression such as `bump(..)` inside a static row forwards the
selected place using the callee’s input mode.
In a fragment, `width(..bounds)` selects the fields of the captured or
private `bounds`. A caller's place with that name cannot change the selection.
[Captured inputs and defaults](../../core/tests/integration/source_forms/logical_calls/native_templates.py)

Use `syntax` to pass a binding name, type, callable, grouped input list
or deliberately lazy expression. For `fragment F(syntax T, input:T)`
the caller supplies the type. An eager input can name a compound
type such as `row:T[count]` or `part:view<T>`. Supply `count` as an
earlier static input. A literal type name belongs to the declaration,
even inside an application or array. For example, `Lane<Tag>.max.bits`
uses the declared type `Tag` even if a runtime input or private place
shares its name. A catalog in `Tag::Member` or `u8[Tag::*.len]` follows
the same rule inside `static expand`. If you pass `Tag` for `syntax Alias`,
the count in `u8[Alias::*.len]` uses the caller's catalog. A place named
`x4` leaves `0x4` intact, and `0 x4` remains two tokens. Substitution preserves
grouping and private names through `..`. With `syntax value`, the argument
`(next(edit counter))` changes the counter each time execution reaches
a use of `value`. A skipped branch leaves the counter alone.

In `expand F(dst, value + 1, get(src, i))`, commas separate
arguments outside nested groups and generic calls. In the bare form
`expand F dst (value + 1) get(src, i)`, group a nonfinal operand
containing spaces. Group compound syntax even in the final position.
When the first operand is grouped syntax, use an outer argument list,
as in `expand Apply((first, second), dst)`.

After its parameters, a statement fragment can list private names
with `local key other` or `local key, other`. Each invocation gets
fresh locals. A private local MUST be distinct from every parameter
and every other local in that header. The same scope rule applies
to inferred locals, including names introduced by `:=`, `let`,
`using`, `place name = path`, `static name := value`, loop binders,
control labels and the destinations of an indexed edit. Both branches
of an inline conditional contribute their declarations.

In `row.key` and `Code::key`, the member name is literal. To visit
the members selected by a field list, write `static for field in fields`
and read `row.{field}`. In `key: key`, the call label is literal and
the value reads the binding. In `key:word`, the annotation gives the
private place its type. If a procedure and a private place share a
name, `price() + price` calls the procedure and reads the place.
See the [rules for private names and labels](../../proofs/lean/ViveProofs/Parser/Family/Fragment/Locals.lean).

A static loop MUST bind its written columns. Its selector reads the
enclosing scope. Each row supplies the columns for the entire body,
even when a list spans several lines. A nested row can shadow an
outer column until its block ends. A caller cannot choose or rename
a private binder. Forwarding an operand, field path, lender or list
to a helper MUST preserve its declaring scope and its selected value.
A missing argument uses the default in the template's scope.

For example, a caller supplies a static input from its own `cell`,
whose value is 4. The fragment captures it as `base` and executes
`static for cell in [1 2]`. The two values of `base + cell` MUST be
5 and 6. After the call the caller's `cell` still has value 4.

An interpolated name keeps the scope of its first component. In
`{op}_{part}`, each component uses its own lexical binding. A typed
integer such as `u8(1)` contributes the digits `1` inside the name
and retains its type as an expression. Text outside the holes of a
compound name MUST stay literal. With `field` bound to `A`, `field{field}`,
`{field}field` and `{field}{field}` name `fieldA`, `Afield` and `AA`.
The completed name MUST be valid in its use position.

An applied type binds its constructor and arguments independently.
In `Rate_{k}<Item_{j}>.bit_width`, each interpolated name keeps
the scope of its first component. The same rule applies to
conversions and static tests.

A catalog loop can select a layout by member value. With
`codes Names = Paid=1 Spare=7`, iterate `static for tag in Names`
and test `static if Names::{tag} == id`. For `id=7`, a read of
`Item_{tag}.bit_width` uses `Item_Spare`. For `id=2`, the loop
emits no read. To pin the policy in `Names`, publish the catalog
and save its `codes` promise.

Two modules can define types with the same name.
A literal type in a fragment belongs to its definition. A type passed
as an argument belongs to the scope that supplied it.
[Package template scopes](../../core/design/packages.md#publish-source-templates)

A fragment's generated local, such as `cell_{i}:word := i`, belongs
to that invocation. In `i{i}`, `static{i}` and `_{i}`, the prefix
is literal and only the hole reads the column. A separate `static`
still introduces a directive and a separate `_` discards a value.
Use the same generated name in the body. To write a caller's
existing slot, take a `place` input.

A `place` declaration can introduce private aliases. For example,
`place row.x, part = row.y` binds `x` and `part`. Opening fields
with `..` keeps the remaining fields accessible through the record.
A fragment can open its inputs and locals. Assigning to a place or
using it as a call destination does not implicitly declare it.
List a fresh destination of a primitive or physical call in `local`,
or pass the destination explicitly. A selected field or subscript
keeps the root place and the scope of each index across calls.
When a fragment passes a whole private place as a field or worker
label, the label MUST retain the name declared in that fragment.
Reading or writing the place still uses its private address.

In a worker's own rows, each formal MUST shadow an identically named
template input, private place or static column in the same lexical
scope. A label supplied by another scope MUST bind uses of that input
or list cell. An independently supplied operand with the same spelling
MUST keep its binding. This rule also applies when `..` forwards an
operand by name. A public worker’s frame MUST preserve its declared
input labels and types, including those supplied through a signature.
A private local worker exposes no additional slots in that frame.

Worker formals include roles from a signature, opened fields and
result names. Declare a literal signature before the family or
fragment using it. Select a complete signature to vary the worker's
inputs. Quoting an ordinary name preserves the binding, even in an
operand passed through several fragments. Give a shadowed place
another name if the worker needs to read it.

<!-- vive:check -->
```vive
signature Args(i:word)
pub fn main():word
  total := 0
  static for offset in [40]
    work := fn(..Args):word => i + offset
    total += work(1)
  return total
```

Here `i` is the worker's input, `offset` is the selected column and the
result is 41. A nested static selector reads the surrounding scope.
Its new columns take effect only in its body. Dedenting restores the
outer bindings. In a procedure’s `static for Add in [2 3]`,
`expand Add(x, Add)` calls the lexical fragment `Add` with 2 and
then 3 as its second operand. Passing `Add` as a fragment input
selects the same lexical declaration. The [scope proof](../../proofs/lean/ViveProofs/Parser/Layout/Template/Scopes.lean)
describes which bindings reach each nested selector.

A required operand forwarded with `..` uses the nearest binding at
the call. A result lender refers to the same input or captured place
as the worker body. If a lender names a missing field, a field from
another group cannot satisfy it. A worker MUST NOT capture a caller's
operand or a name in a supplied `..body` by reusing its spelling.

A local function takes precedence for an unqualified call in its
scope. A qualified interface call or namespace abbreviation keeps its
declaration. A method receiver keeps its place, including any selected
fields. In a `try`, `isolated` or `permit` call, the effects belong
to the selected function. Private locals require a logical body and
follow its ordinary scope, loan and cleanup rules.

A statement fragment can declare one `..body` line. When it does,
`expand` MUST supply a nonempty indented block. Without the splice,
`expand` MUST have no block. In assembly this decision uses the
selected rows, which may contain the splice at most once. There is
no default block. Forward a block through another fragment by
indenting `..body` under that invocation. Recursion from the fragment
definition remains an error.

The consumer records a selected public fragment once per invocation,
even if its only line is `..body` and the supplied block emits no
statements. Expansions in the block have the caller’s invocation
path as their parent.

Names in the supplied rows come from the caller. Fragment parameters
are substituted in the fragment’s own lines only. The caller’s block
runs at the splice, under the expanded conditions and repetitions.
`break` and `continue` target the innermost runtime loop there,
which may belong to the fragment. `yield` completes the innermost
value match arm or resident edit there. `return` and `fail` target
the nearest function or spawned body. Neither a worker nor an
edit can transfer to an outer loop. A transfer can bypass statements following the splice.
The ordinary cleanup and join rules apply.

A compatible 1.x update of a public fragment MUST preserve its
documented block admission, the inputs on which the block runs, its
order and multiplicity, and the transfer targets and cleanup behavior.
It MUST preserve required caller labels, bindings visible at the
splice, result roles and checked effects. Equal parameter lists and
sets of exits do not establish these promises.

A family or fragment argument can be an ordered table on one line.
Use the same rows as in a static loop. In `expand VisitLabels emit row ["begin" first, "end" last]`,
a space separates the label and field, and a comma separates the two
rows. With one column, `[first last]` supplies two rows. `[]` supplies
zero rows. Between bare arguments a space before `[` introduces a table.
An attached `[` indexes the preceding place. A balanced subscript,
including an expression such as `rows[i +% 1]`, belongs to that operand. The first row determines whether every row uses
parentheses. The consuming loop checks each row against its binders. A [package](../../core/design/packages.md#publish-source-templates)
publishes named templates from each selected file and the files it
re-exports. A private import does not publish templates. Consumers get
the same definitions through a compiled archive.
[Field operations](../SYNTAX.md#visit-and-copy-record-fields)

In an indented logical procedure, `nameof(row.field)` supplies the exact
field spelling as an immutable byte literal. The argument must be a named
record place followed by one or more visible fields. For example,
`nameof(row.stats.mean)` supplies `"mean"` after checking the whole path
against the declared types. No value is read. To call a procedure or
constructor of that name, quote it: `` `nameof`(value) ``. A static
loop can supply the field name in an authored order.

```text
record Limits<T> low:T high:T derive copy forget
codes Label lookup label_id
  low high

fn labels<T>(limits:&Limits<T>) -> result:word
  n := 0
  static for field in [high, low]
    n = n * 10 + label_id(nameof(limits.{field}))
  return n
```

A static loop can bind tuple rows, as in `static for (width, layout) in [(2,u16le), (4,u32le)]`. Each row substitutes its literal or symbol into the body at compile time. Each instance keeps its own lexical scope. Quoted row values use ordinary UTF-8 and byte escapes.

In a logical procedure, `static expand` accepts the same rows and
bindings as `static for`. It inserts each copy in the current lexical
scope. Declarations and refusal handlers remain visible to later
rows and to the statements after the expansion. Inner blocks keep
their normal scopes. Use distinct names for generated declarations.
The [pin example](../../core/tests/integration/allocators/pins.vive)
installs a cleanup after each successful acquisition. If the second
acquisition fails, the first pin is released.

A row can supply a floating literal such as `1.25` or a dotted place such as `arg.stamp`. Substitution retains the literal spelling or the full symbol as one token. A code selected with `::` takes a member name or `*`. A qualified member and its projection, such as `Span::Last.stop` or `Span::Last.mask`, form one cell or template argument. [Row binding](../../core/Vive/Surface/Frame/Family/Binding.lean)

A bare field, code member or label keeps its spelling. Inside parentheses
a line break or comment after `.` or `::`, or before a label’s colon,
leaves the name literal.
To select the current cell, write `row.{field}`, `Code::{field}` or
`{field}: value`. In a dotted label, the first name follows ordinary
substitution. Each component can include an explicit binding, as in
`{group}.{field}: value`. In
`static for bits in [4]`, `value.bits[..bits]`
reads the low four bits. The same rule applies to static directives,
generated procedures and expanded fragments.
[Member substitution](../../proofs/lean/ViveProofs/Parser/Layout/Template/Binding.lean)

In declarations and workers, a literal list can span lines and its items may share a line with either bracket. Outside parentheses, continuation lines stay inside the enclosing declaration or worker. An index such as `rows[i].cost` can span lines inside the list. A comma separates successive tuples and can precede a line break between cells. A trailing comma requires a line break after the opening bracket and another after the comma. Indentation resumes from the header after the closing bracket.

Block comments in template declarations, tables and bodies can contain apparent brackets and import lines. The prepasses mask the full lexical comment while retaining each line break and scalar column, so only visible tokens delimit the table or introduce declarations. An `expand` after `*/` still runs at its written indentation. [Comment interval proof](../../proofs/lean/ViveProofs/CoreSyntax/Comments/Effect.lean)

For an indented declaration template, the first content row determines the indentation. A left-margin `#` or `//` comment between indented members belongs to the template. A trailing comment before the next module-level declaration retains its original site. [Template extent](../../proofs/lean/ViveProofs/Parser/Family/Block/Read.lean)

A static declaration template can bind the precision in `ambient fn scale_{p} = p.native_expr x0*x1` from `static for p in [f32,f64]`. Expansion supplies a concrete precision and a distinct procedure name for each instance, for example when the procedure is named `scale_{p}`. A template provider effect can also include the parameter in its name. [Template grammar](grammar.ebnf)

`static for shift in [4,2,1]` instantiates a scoped body for each listed literal or named place. A statement such as `drop key, pair, needle` releases its places in the written order.

A template can use `{name}` for a parameter, result, loan origin, local, loop
index or branch label. It can also form a name such as `byte_{root}` or
`{head}{i}`. A name in a fixed array length must resolve to a static value.
Each part of a dotted catalog name can include template inputs.
In `u8[palette.Tint_{shade}::*.{property}]`, the length suffix resolves
to `len`. The quoted spelling `` .`len` `` selects the same count.
For example, [WithScratch](../../core/std/scratch.vive) declares
`fixed:Item[capacity] := ..0` and lends the caller a view named `{rows}`.

A family can bind a method to a generated function. For example,
[HashBuckets](../../core/std/hash_buckets.vive) uses
`bind {prefix}_home<word> {prefix}_word_home`. Both names use the
family parameter `prefix`, and the method specializes on `word`.

A static family can use a qualified operation name, such as `buffer.put`, wherever a row supplies a symbol. The substituted operation resolves normally in its defining scope. A named declaration family, such as `family AnnexB(codec)`, has an indented body of declarations. `instantiate AnnexB(hevc)` emits those declarations in the instantiating module using the same symbol and `{parameter}` substitutions as a static row. Imports expose the families of the named file and those it re-exports. The instantiating module owns the generated procedures, records and host leaves. A change to an imported family invalidates its consumers through the ordinary module dependency.

A named family can contain declaration-level `static for` loops. At instantiation, each loop reads its collection from the visible imports and earlier declarations at the use site. A parameter can supply a collection name or a literal list of rows. Range bounds and row values resolve in the enclosing scope before the loop's binders shadow those names. The enclosing bindings resume after the loop. Generated declarations retain their defining file and row, including across imports.

A module-level `static for` can contain `instantiate` and nested `static for` declarations at the indentation of its first member. An inner row can use a bare outer parameter as a value, including on any line of a parenthesized argument list. Its own parameters shadow outer names within that copy. The compiler substitutes the active bindings in the application, then expands the chosen family's own template. The family uses its defining arithmetic mode. Every declaration loop restores its incoming arithmetic mode after the last row. Each loop may take an explicit list or select an earlier or imported table or code family visible to the outermost loop. In a nested declaration or code projection, a bare name after `in` uses its binding in the enclosing row, if present. The compiler resolves that name once and checks the selected collection's arity before binding the inner row. A selector bound by the enclosing row takes precedence over a global collection of the same name. [Nested declaration example](../../core/design/packages.md#share-a-private-helper-across-modules)

Use `instantiate Probe()` to instantiate the declaration `family Probe()`.
Write `expand` followed by a complete fragment name or an input that
denotes one. With `syntax deliver`, the call
`expand deliver(dst, {group}::{member})` uses the declaration passed for
`deliver`. The operand selects a member of the given catalog.
[Header and application derivations](../../proofs/lean/ViveProofs/Parser/Family/Grammar/Declared.lean)

A declaration family can take a signature as an input. Given
`signature Shift(base:word, delta:u8)` and `family Named name Inputs`,
`instantiate Named offset Shift` selects `Shift` for `Inputs`. The
family writes `fn name(..Inputs)` to insert both inputs in declaration
order. If the family's last line opens a declaration
header, indented statements at the instantiation site supply its body and
keep their local source positions. The declaration's place types and
arithmetic apply through that body. Dedenting restores the instantiating
scope. [Example](../SYNTAX.md#pass-a-mixed-input-list-through-a-template) ·
[Order and source maps](../../proofs/lean/ViveProofs/Parser/Family/Expansion/Stages.lean)

Write declaration keywords, operators and control words directly in
the template. Supply the operands as arguments. A column or static
local can supply a name or numeric bound in a generated declaration.

```text
static for tag base in [Low 6, High 254]
  static top := base + 1
  domain Size_{tag} = 0..=top
```

This declares `Size_Low` and `Size_High` with inclusive upper bounds
of 7 and 255. The columns and `top` go out of scope at dedent.
The [paired grammar reader](../../proofs/lean/ViveProofs/Grammar/Layout/Template.lean)
uses the lexical bindings at the operand’s position. It checks the
concrete declaration again after expansion.

Write the declaration kind and its modifiers literally. A family such
as `family Build(Name, Cell)` can emit a physical procedure headed by
`pub proc Name(x:Cell out?:Cell) ok = out err =`. Write its instructions
and closing `end` in the family. For example, `dup out x` followed by
`return ok` copies the input to the output on success. A method ends
at its signature. Use a static condition around complete declarations
when their kinds or control flow differ.
The [physical template reader](../../proofs/lean/ViveProofs/CoreSyntax/Composition/Template/Frame.lean)
checks the authored contract and instructions with visible names
in operand positions. The prepared reader checks the concrete operands.

In assembly, write `asm fn` or `asm proc`, the contract and the
clause keywords literally, including `target` and `operand scratch`.
A static selector can choose complete clauses or instruction rows.
A parameter can supply the CPUID bit in
`target x86_64 __SSE2__.1.edx.{Bit}`. The expanded probe must
meet the [target rules](../../core/spec/SPEC.md#native-assembly).
An `asm fragment` MUST be expanded inside an assembly declaration.
Nested and forwarded calls keep the enclosing caller’s category.
A parameter substituted into an instruction MUST supply a nonempty
word of ASCII letters, digits or underscores. This includes register
arrangements such as `4s` and numeric constants such as `0x41e0`.
To compute an immediate, bind a `static` input before interpolation.
A worker that reaches an assembly leaf MUST identify its issuer
in `providers`. The leaf’s `assembly` lists the resolved targets,
including their architecture, features, inputs and clobbers. Native
execution requires the host’s grant for the declaring module.
The supplied instructions are trusted implementation code.
The literal header establishes the native instruction scope even when
the instructions contain unmatched parentheses.

The [word-span reader](../tests/libraries/word-spans/borrowed.vive)
takes a worker as `operation` and an input name as `role`. It binds
`place role = i` and takes the window `part := words[first..last]`.
In `match try operation(edit part, ..)`, `edit` passes the window
descriptor. Its elements remain read-only. For `raw.read_at`, the
default name `index` lets `..` forward `i`. For `raw.count_words`,
there are no remaining inputs.

A family argument can also be an indexed path such as `rows[i].counts[0]`.
Each index must be a name or an integer literal. The compiler substitutes
the path at each use. If the fragment changes `i`, later uses see the new
index. Copy `i` to a separate local before expansion to keep the selection
fixed. Ordinary field permissions and bounds checks apply at each use.

In a declaration family or an assembly fragment, `static` binds a
compile-time value. The reader MUST evaluate each such operand once,
in parameter order, before expanding the body. A later default can
use the resulting value. Explicit arguments keep the caller's bindings.
A private template may also use names from its defining scope.
A public template reports the default expression with its earlier
input names and numeric widths. The caller’s arithmetic mode still
applies when evaluating an omitted static operand.
A supplied name cannot introduce an operator or a control keyword.

Families and fragments can give trailing parameters defaults with `=`.
For example, `family Pool Entry Fresh=(Entry(..0))` lets the caller
write `instantiate Pool Row` or `instantiate Pool Row (new_row())`.
Defaults use the same text arguments as an instantiation. The reader
binds explicit operands first and expands the omitted suffix from left
to right. A default can refer to an earlier parameter, including one
that used its own default. Required parameters precede defaulted ones.
A single `..` covers the inputs between the explicit prefix and suffix.
It forwards required names and uses the declared defaults of optional
inputs. A same-named caller place cannot override a default. To supply
the last input explicitly, write `instantiate Pool(.., (new_row()))`.

A default may supply a literal to a raw `proc` or assembly instruction.
For example, with `family Pair(name, step=7)`, `add b a step` adds 7
when `step` is omitted. A fragment-private place requires a logical
body, where the reader can resolve its lexical identity.

The expansion retains parentheses, quoted literals and normal name
visibility. A constructor in a default runs only where the generated
procedure uses it. In a fragment, a reference to an earlier captured
parameter uses the value saved at the invocation. Forwarding that
reference through another default retains its private binding. No
default gives access to a private field.

For example, the same fragment can update a record or a selected field of
a mutable view.

```text
fragment Count(place row)
  row.visits += 1
```

Write `expand Count(total)` or `expand Count(rows[i])`. Each field update
takes effect immediately, even if a later statement faults. An
[`edit.call` on a mutable view](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child) writes
its snapshot back only on an ordinary exit.

A declaration family inherits the [arithmetic policy](#select-word-arithmetic-and-floating-precision), `places` types and `signature:` or `signature edit:` roles in effect at its definition. An importing file cannot supply missing defaults. A family defined under `arithmetic wrapping` computes `0 - 1` as the maximum word even when the importing file uses checked arithmetic.

Each instance, selected declaration-level `static if` branch and loop iteration has its own [lexical group](../../proofs/lean/ViveProofs/Parser/Family/Pass/Groups.lean). Its settings can shadow the enclosing defaults until dedent. An indented `namespace` introduces a group around ordinary declarations. A statement fragment uses the mode of the procedure that expands it. [Importer and family cases](../../core/tests/integration/source_forms/logical_calls/native_templates.py)

Write `static name := expression` to bind a Boolean, an integer, a code member’s name or a byte literal. The binding works in logical procedures, declaration families, generated tables, projected codes and assembly directives. Use `{name}` to interpolate the value in a generated name. The initializer can refer to enclosing template parameters and earlier static bindings. The binding is visible to the following statements at the same or deeper indentation, up to the end of the enclosing block. An inner binding can shadow a name and use its outer value in the initializer. This substitution adds no runtime scope or storage.

A whole quoted initializer such as `static marker := "A\0é"` supplies the
same byte literal at each use. The binding checks its spelling and opens
no loan. A byte literal’s `.len` and `.stride` are `word` constants in
static expressions. For this marker, `static n := marker.len` binds 4 and
`marker.stride` is 1. A call that uses `marker` as a view follows the
ordinary rules for a literal argument.

In a static expression, `Family::*.len` counts the members of a visible
code family. The count is independent of their assigned integers.
For `codes Level = First=8 Last=3`, `static n := Level::*.len` binds 2.
Static rows can supply the whole property. Inside
`static for prop in [Level::*.len u8.max]`, `static n := prop` binds 2
in the first copy and 255 in the second. A number bound to `len`
leaves `Level::*.len` unchanged.
After `static Last := true`, `maskof(Level, Last: Last)`
sets bit 3. Use explicit interpolation to include a number in a spelling,
as in `Level::Item{i}`.

A scalar initializer uses integer and Boolean literals, integer operators
and conversions, built-in `min` and `max`, conditional expressions and membership in lists, intervals
or quoted bytes. For example, `x in Op::[Read Write]` compares with two
assigned values and `x in Op::*` uses the full family. An interval supplies
the same width as in a function body. In `u8(1) in (255 +% 1)..=1`, the
lower bound wraps to zero. A list checks every member even after a match.
Each operation follows the [operand width and widening rules](#fixed-integers-and-ranges).
For example, `u8(255) +% 1` yields 0 and `1 << u8(8)` yields 256.
In `min(255 +% 1, 2, u8(1), word(7))` the first sum wraps at
eight bits. Only the last pair widens to `word`, and the result is 0.
Each numeric result must fit its resolved integer type. A binding
with a fixed integer type keeps that type in later static and runtime
expressions. A literal without a fixed type takes the width of its use.

A predicate contributes zero or one to integer arithmetic. Its numeric peer
sets the width through a choice, a complement, a shift or a computed interval bound.
For example, both `static n := min(true +% 255, u8(7))` and
`n := min(true +% 255, u8(7))` give a byte of value zero. The byte
also sets the width in `(true <<% 8) in u8(1)..=u8(1)`, which is true.
With no integer peer, `static n := true + 1` computes a word and
keeps that type when used in a call.
[Compiled examples](../../core/tests/integration/source_forms/logical_calls/scalars.py)

After `static top := u8(255)`, `top +% 1` yields 0. Inside a name,
`wrap{top}` spells `wrap255`. A whole operand `{top}` retains its type.
A signed result can be negative. Static range bounds must be nonnegative.
Inside a logical procedure, static arithmetic follows the procedure’s
[integer policy](#select-word-arithmetic-and-floating-precision).
At declaration time, ordinary arithmetic is checked. Failure on an
evaluated path rejects the expansion. The reader checks Boolean
conditions on both paths and evaluates only the selected arm. `&&`
and `||` short-circuit. An evaluated path cannot read runtime places or
call a procedure.

An initializer can read the [numeric properties](#fixed-integers-and-ranges)
after substitution of enclosing static bindings. For example, if a row
binds `T` to `u16`, `T.bit_width` is 16.
Initializers and constant list members can use `T.from_bits(x)` for
integers and read `.bits`, `.msb`, `.low` or `.high` of a fixed-width
integer or a floating endpoint. For example, `i8.from_bits(255).high`
is 15 and `f32.nan.high` is `0x7fc0`. The same
[bit windows](#select-bits-of-a-scalar) work in both contexts.

Inside a logical procedure, conversions, numeric properties and constant
list members use the visible type aliases and domains. In an imported
fragment, literal type names belong to the defining file. A type
supplied as an argument belongs to the caller, including inside an
application such as `Alias<T>`. An unquoted intrinsic expression keeps
its built-in meaning even when a procedure or constructor has the same
name. Quote the declaration's name to call it instead. Declaration and
assembly expansion can use built-in types. Runtime places and unbound
type parameters cannot supply static values.

After row substitution, a qualified code member such as `Op::Copy`
supplies its assigned value. Its `.mask` requires a value below 64.
A reference such as `Opcode::{name}.kind` reads that member’s unsigned
column and checks its declared width. Resolve these names before evaluating
the expression. Byte and floating columns cannot supply a static word.

[Code masks](#share-named-integer-codes) are also static word expressions.
With the `Level` declaration above, `maskof(Level)` and
`maskof(Level First Last)` both yield 264. Each selected member must
fit a word mask even if its condition is false. Conditions require
static Booleans. A skipped `maskof` does not look up its family.
[Static mask proof](../../proofs/lean/ViveProofs/Parser/Layout/Static/Mask.lean)

A catalog member’s spelling is available for substitution while
iterating that catalog. A test such as `static if Family::{name} == id`
selects the matching row. For a gap in the assigned values, no row
matches. The procedure expression `nameof(Family,id)` returns bytes
and cannot supply a static name.

`static if` requires a Boolean constant expression. A true value selects its indented body. A false value selects the optional `static else` body, which must be the next sibling at the same indentation. Only the selected statements enter the enclosing scope and undergo type checking. A plain `else` pairs with a run-time `if` after expansion. A Boolean binding such as `static wide := n > 1` substitutes `true` or `false`, so both `static if wide` and `if wide` can use it directly.

At module scope a static family accepts symbol, word or quoted byte-string rows, substitutes whole parameters and explicit `{parameter}` fragments, and exposes the resulting ordinary declarations.

At the declaration margin of a static loop or named family, `static name := value` and
`static if` use the same expression rules and the preceding code families.
Here and in a projected catalog, a parenthesized expression can span
lines. Its closing row precedes the next binding or indented body.
Each arm has its own bindings and restores the incoming arithmetic mode on
exit. A module loop can select which `instantiate` rows to emit. The body of
a named family still excludes module directives. A deeper directive inside a
procedure belongs to that procedure.

### Read and write packed fields

In `bytes<L>` and `mutbytes<L>`, `L` is a fixed unsigned or floating
byte layout. For width `w` and byte extent `b`, `src.len` is the integer
quotient `b / w`. In `src[i]` the index counts complete fields. The
access requires `i < src.len`, including in a wrapping context, and
starts at byte `i * w`. A window must fit in the complete-field count.
`src.bytes` exposes the full byte extent, including any incomplete tail.
Use `src.u24be` as a view value to choose a layout. The index in
`src.u24be[i]` also counts complete fields. A packed parameter
can interpret plain `bytes` or `view<u8>` directly. In a call like
`read(src[1,3])` on plain octets, the layout applies to the three
bytes starting at byte one. Editing requires an exclusive argument.
An already packed argument keeps its format. To let the formal
choose another format, pass `src.bytes`.
An [anchored position](../../core/spec/SPEC.md#positions-in-mutable-bytes)
keeps that layout and the descriptor's permissions.

A visible alias of a scalar byte layout can select whole cells of an
octet sequence. After `type Samples = bytes<u24be>`, `src.Samples[i]`
reads the cell beginning at `3 * i`. A window `src.Samples[i,n]` counts
cells. An alias selects the interpretation of the bytes. The receiver
supplies the extent and the permission to edit. This also holds for
contiguous `u8` storage in fixed arrays, buffers, views and record
fields. The complete view retains any trailing bytes. Its `.len`
counts only whole cells. Reading `.stride` still evaluates the receiver
and checks its windows, even when the element width is constant.
Declared fields, built-in scalar layouts and the receiver's properties
take precedence over a layout alias with the same spelling. For example,
`src.len` counts elements even when `len` names a packed type. For
`type len = bytes<u16be>` and plain `src:bytes`, `src.len[i]` is an
error. Give the layout a distinct name or bind `row:len := src[..]`
and read `row[i]`. On an octet buffer, `items[..].stride` is 1.
An indexed write to this property is an error even if `stride`
names a packed layout. A `capacity` alias can select cells of a
byte view. On a buffer,
`items.capacity` counts how many elements the buffer can hold. In
`bytes<u16le>` and `src.u16le[i]`, `u16le` always selects the fixed
little-endian layout. Use a distinct alias to select a different layout.

A layout supplied as a template argument keeps the supplying
scope. A public fragment with `syntax T` can read `src.{T}[0]`.
A private fragment with `syntax T=Samples` can also use its own
`Samples` when the caller omits `T`. A cut of a named packet
keeps its declared fields, so `src.Packet[1..].Samples` still selects
the packet's `Samples` field if it has one.
This rule also applies when the receiver is an input of a generated worker.

For a scalar byte layout, `@` at the start of a single index
selects a byte offset for the whole expression. With `LE32` visible,
`src.LE32[@pos + stride]` reads at byte `pos + stride`. With
`row:LE32`, `row[@pos]` starts at byte `pos` and `row[pos]` at byte
`4 * pos`. The offset is relative to the selected view and may be
unaligned. For byte extent `b`, width `w` and offset `p`, the field fits
when `p <= b` and `w <= b - p`. A short field refuses. Reads and writes
retain the selected layout, permissions and evaluation order. A bare
byte view or a whole packet needs a scalar layout before it can use `@`.

The receiver may be a fixed octet array in an indexed row.
`rows[i].data.Samples[j]` reads the value of the array selected before
`j` runs. An assignment captures the row coordinate and then the
field offset. A compound assignment reads the previous cell before
evaluating the right-hand side. On refusal, earlier edits remain
visible and a failed field write changes no bytes.

A local type annotation MUST retain its resolved type. A stored
packed view supplies its layout for indexing, windows, length and
stride. A bound type parameter MUST stay distinct from a same-named
issued type, including inside a type application. A packet format
MUST name the declaration that owns its fields. In `bytes<u16le>`
and `mutbytes<u16le>`, the intrinsic encoding takes precedence over
a type named `u16le`.

A saved public layout pins the field formats and offsets. The
worker’s implementation determines when and how often it accesses
each field. [Review overlapping writes](../../core/design/packages.md#check-byte-paths-and-worker-inputs)

Declare a named wire layout with `packed`, or `pub packed` to export
the name. The declaration describes borrowed bytes and takes no product
modifiers or `derive` clause. Supply one or more fields with distinct names.
In `packed Packet words:u32le stamp:u16be[3]`, the
`words` projection starts at byte zero. It is a `bytes<u32le>` view
with checked ordinal indexing, even in wrapping arithmetic. The
`stamp` field is a scalar at byte offset 3. The offset in a declaration
is an unsigned decimal word literal. Both forms admit the unsigned
and floating packed layouts. A field name must be distinct from
`len`, `bytes`, `stride` and the scalar layout names.

`bytes<Packet>` and `mutbytes<Packet>` have a byte extent, byte
windows and byte stride 1. The declared layout follows the view
through calls and returns. A window uses the units of its immediate
parent. `src[start,count].words` selects whole words from a byte window.
`src.words[start,count]` selects a window measured in words.
In `src[start,count].words[i,n]`, the first window must fit before
either `i` or `n` is read. A call argument ending in a byte window
saves its bounds and checks the conversion to bytes before evaluating
later arguments. The call checks the saved interval against the held
receiver after evaluating all arguments. A later edit to a bound does
not change the requested interval. A word `span` can be passed by
binding the window to a local first.

A loop such as `for i, value in src[start,count].words` opens the
byte window once, before evaluating any `over` bounds. Its indices
are relative to that window. The default limit counts complete words.
A final `.bytes` projection visits every byte of the selected extent.
An early exit skips later reads but still requires the window to fit.

Each selection checks only the requested field. Reads observe earlier
writes through overlapping fields. Indexed fields also lend their typed
views in the usual shared or exclusive mode. A declared product member keeps
its meaning when its name matches a packed member. A module that
imports the declaration can use the layout in its own view parameters.
[Named layouts](../SYNTAX.md#read-or-edit-packed-fields-in-place)

For instruction operands, a [`bytefields` declaration](../../core/spec/SPEC.md#packed-reads-and-named-byte-fields)
specifies a fixed extent and disjoint unsigned fields. Use `pub bytefields`
to share the layout. An imported alias such as `Packet` gives
`bytes.read value src Packet.kind ?` the declared offset and byte order.
In `bytes.write dst Packet.kind value ?`, a local named `Packet` leaves
the field selector unchanged. `value` names the place visible at the write.
A grouped input called `Packet.kind` also leaves the selector unchanged.
To use that input as a byte offset, supply a layout as in
`bytes.write dst Packet.kind u16be value ?`.
Use a `syntax` input to accept a whole field path such as `Packet.kind`.
A public template can forward that input as a later input’s default.
Only a private template can default to a path naming a layout in the
defining file. That path MUST resolve there. Each access MUST use the
field’s encoding and byte offset in the selected layout.
An exact place named `Packet.extent`, including a record field,
keeps its value in arithmetic and byte offsets when an import adds
a layout of the same name. Use a different import alias for the layout.
A later local cannot change an earlier `set n Packet.extent`.
If `place offset = row.extent` names a record field, `bytes.write dst
offset u8 value ?` reads that field even when a byte layout named `row`
is visible. Other numeric operands use the same rule.
In an instantiated family, a declared slot or visible field such as
`row.extent` keeps its value in an instruction body even if either
file declares a byte layout named `row`. Each layout name uses the
scope of the token that supplied it. This applies to every cut of a tuple.
If a caller and a family both declare `Cell`, their cuts can use one
packed partition only when the layouts agree.
[Scoped reads and writes](../../core/tests/integration/source_forms/logical_calls/packed.py)

In `data[start(),count][i] += delta`, Vive opens the window once,
then reads and updates cell `i` inside it. Evaluate a separate read
of the parent before opening an exclusive window, or give the window
a name and read from it. Without an explicit window,
`data[0] = data[1]` can read the parent before the write.

In `copy(data[..cut], edit data[cut,1])`, the windows meet at
the same field boundary. If the second count edits `cut`, both
windows still use the earlier boundary. Later arguments see the
edit. [Worked call](../../core/tests/integration/object_views/access.vive)

Indent the schema, if any, and each data row under the table header. A dedent or end of file closes the table. A literal table can derive row boundaries for a logical caller. For example, `table octets u8 offsets ends u16` defines ordinary private lookup procedures for the payload and its endpoints. Consecutive endpoint lookups delimit one encoded fragment. [Core literal tables](../../core/spec/SPEC.md#vc-016)

A [numeric table](../../core/design/packages.md#attach-attributes-to-named-codes)
uses the zero-based row index as its key. With `table Price` and
`columns unit:f32 group:u16`, each row supplies both values.
`Price::unit[i]` returns an `f32` and `Price::group[i]` returns a word.
Read a separate `table Price_unit f32` with `Price_unit[i]`.
`table Rate f64` accepts several values on one line. Each value takes
one index. Floating cells round directly to the declared precision.
`pub table` shares the payload, its columns and any offsets with importers.
An unmarked table keeps all its names in the defining file.
Source and compiled imports preserve column types, visibility and the
offsets associated with each row table.
For example, after `import digits as d (entries as e)`,
`e.rows[k]` and `d.entries.rows[k]` use the same endpoints.
No selection of the offsets name is needed.
An imported fragment may use a private table declared in its defining file.
In `for x y in source.rows[k] weights.rows[k]` with a `syntax source`
parameter, the caller supplies `source`. The fragment supplies `weights`,
even when a caller’s table has that name.

A visible immutable table admits `table[index]` as an expression. The index is evaluated once. An out-of-range read takes the refusal continuation before publishing the destination. `for value in table.rows[key]` evaluates the key once and reads consecutive elements between the two declared offsets. In `for i, set value in table.rows[key]`, `i` starts at zero in the selected row. Each visit assigns the word to the existing `value` before testing any `where` condition. An empty row leaves `value` unchanged. An invalid key refuses before the first visit. [Row and index cases](../../core/tests/integration/source_forms/logical_calls/traversal.py)

`for x y in a.rows[k] b.rows[j]` selects the two rows in source order and requires equal lengths. Either source may also be an ordinary collection. With `over first..limit` or `over first..=last`, the indices are relative to each selected row. Reaching the end of a short row refuses before its next value is assigned, even when more words follow in the underlying table.

[Packed reads](../SYNTAX.md#read-or-edit-packed-fields-in-place) accept byte
views, octet slices, initialized octet buffers and arrays, shared references
to them, and typed octet views. An indexed packed integer read returns a word. Normal
indexing still returns the declared element type. A packed write requires an
editable array, buffer or view. With no explicit window, an assignment
evaluates its index and right side before borrowing the destination for writing.
Converting a cell index to a byte offset is part of evaluating the index.
Overflow there refuses before the right side runs. Once the offset fits a
word, a simple assignment evaluates the right side even if the store
subsequently refuses because the field is short. A compound assignment
reads the field first, so a short field skips the right side.

In `data[first,count].u16be[@i]`, the caller first checks the entire
`count`-byte window. Only if it fits does the caller evaluate `i` and
check the field. The offset is measured in bytes from the start of the
window. A compound assignment evaluates its coordinates once. The window
stays borrowed through the access. The same rules apply to a field of an
addressable record.

In a logical procedure, `data.f32le[@at]` reads a binary32 value at byte
offset `at`, and `data.f64be[@at] = value` stores a binary64 value in
big-endian order. Both precisions support either order. The packed field
transfers the IEEE payload exactly, including signaling NaNs and negative
zero, through the corresponding unsigned layout. Unaligned positions
are allowed. The selector, byte offset and stored expression each run
once in source order. A short field takes the current refusal edge.

Use `data.f32(order)[@offset]` for a runtime order, `for x in data.f32le`
to visit the complete four-byte fields, or `read data[at] f32le(x) f64be(y)`
to read consecutive fields. The same layouts apply to `write`.
The inferred locals have the precision of the selected field. Array
fields named `f32le` or `f64be` keep their ordinary indexed access.
[Packed float example](../../core/tests/integration/source_forms/logical_calls/packed.py)

Runtime byte order requires both a byte receiver and a subscript.
In `dst.{format}.u16(order)[i]`, the supplied layout keeps its
defining module.
If `codec` exports `u24`, `codec.u24(edit x)` calls that procedure.
If a method on a record returns an array, `row.u24(n)[i]` indexes
the returned array.

A packed access can select byte order at runtime with `src.u32(order)[i]`
for a cell or `src.u32(order)[@i]` for a byte offset. Zero selects little
endian and any other value selects big endian. In
`add(row, data.u16(flip(edit row.n))[@0])`, a `val` first input
receives the earlier value of `row`. The read uses the order returned
by `flip`. A compound assignment such
as `data[start..].u16(order)[i] += delta` opens the window, saves the
order and index, reads the field, evaluates the right side and writes in
the saved order. If the field does not fit, the right side does not run.
[Native caller and correspondence checks](../../core/tests/integration/source_forms/logical_calls/packed.py)

Indexing an owner addresses words. A call can borrow a projected field
with `&record.field`. A borrowed return follows the caller’s declared
origin through the projected argument.

If `dst` is an import qualifier, `dst.write(at, src)` selects the module
in both a binding and a nested expression. A local function does not
capture a local place called `dst` through that qualifier.
[Module and view names](../../core/tests/integration/source_forms/logical_calls/windows.py)

For a mutable byte view, `dst.write(at, src)` copies bytes in ascending source order and returns the first unwritten offset. An offset past the end refuses before writing. A short destination retains the prefix that fit and takes the ordinary refusal edge. An empty source succeeds at any offset through the end of the view. Byte literals use their exact decoded bytes, including embedded zeroes.

A field sequence reads or writes consecutive packed words beginning at a byte offset. For example, `read src[at] u16le(channels) u32le(rate, average)` reads two, four and four bytes into those places. `write dst[at] u16le(channels) u32le(rate, average)` writes the same layout. The frontend evaluates the starting offset once, even when a read later replaces that place. Each field is checked before publication. A short buffer takes the current refusal continuation and retains all earlier complete fields. A read destination must be a writable word place. An unannotated local destination acquires the word type from the layout.

An editable word offset, as in `read src[edit pos] u8(tag) u16be(size)`, advances by the width of each field immediately after that access succeeds. If the second field is short, the caller sees the first field and its updated cursor. A write value observes the cursor at its own field. A read destination must be distinct from the edited cursor.

<a id="implemented-scalar-development-profile"></a>
## Calling a checked entry

Select the public entry whose inputs and exits match the caller. Its helpers can use richer types internally. For example, [`answer`](../../core/tests/integration/compatibility/1.0/reply.vive) matches a variant but accepts and returns one word.

### Choose the entry and its caller

| Task | Command in a checkout |
| --- | --- |
| Check the source graph | `./vive check FILE` |
| Inspect input modes, both exits and the physical frame | `./vive signature FILE --entry NAME` |
| Call a selected entry in Reference | `./vive run FILE NAME VALUE ...` |
| Build an executable with inputs fixed at build time | [Standalone builds](#s-build-001) |
| Call the procedure with runtime inputs from another program | [Core source export](#s-export-001), [shared library](#s-build-002) or [native package](../../core/design/packages.md) |

The standalone [`signature` query](../BUILDING.md#inspect-a-call)
prefers the caller's visible type names. Its logical call forms quote
a procedure if a built-in operation or case of its result variant
would capture the name. Type arguments follow the quoted selector.
The `api` query prefers public
spellings. For types outside the caller's scope, both show the declared
module name and local type name. If the module name is absent or
ambiguous, they use the shortest chain of import qualifiers. At equal
depth, `api` prefers re-exports. Remaining ties use lexical order.
For a selected procedure provider without such a path, the query uses
the module name or file stem. If ambiguous, it uses the path relative
to the entry directory followed by `::`. Display names add no source
bindings.

### Interpret a standalone outcome

For an ordinary word result, a successful Reference call reports `status: ok` and the result. On refusal, inspect `status: err`. When there is no refusal payload, `result` is `null`. The process exits with status 0 when it reports either ordinary outcome. Editable byte inputs appear in `mutableBytes` in argument order. [Success and partial writes](#a-complete-source-example)

<!-- vive:run -->
```sh
./vive run core/tests/integration/compatibility/1.0/reply.vive answer 1
```

```json
{"status":"ok","result":103}
```

An invalid command, a source error or a Reference fault has its own diagnostic. For the accepted input forms, see [passing inputs to an entry](../BUILDING.md#pass-inputs-to-an-entry).

### Read a callable result

For a native C call, the selected export determines the parameter list. For example, `nativeC export FILE answer vive_answer` emits a function with this declaration for the source above.

```c
bool vive_answer(uint64_t x0, uint64_t *result);
```

Supply valid, aligned storage for `result`. On input 1 the function returns true and writes 103. On input 0 it returns false and leaves the result slot untouched. Other signatures can publish different payloads on their refusal exits. A returned Boolean is independent of the call's status. Inspect the [native interface](#native-wrapper-and-target-admission) before choosing the caller's storage.

The [draft scalar profile](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/spec/SPEC.md#implemented-scalar-development-profile) describes the former value-function caller and its transport.

## Source text and grammar

<a id="s-lex-001"></a>
**S-LEX-001 - Tokens.** Source must be valid UTF-8. An unquoted identifier starts with an ASCII letter or underscore, followed by ASCII letters, digits or underscores. Case is significant. Line breaks end statements and indentation groups them into blocks. A bare semicolon is a syntax error. `#` and `//` comments end at the next newline. `/*` comments end at the next `*/` and do not nest. Comments separate tokens even in an import or a header. They preserve line breaks and character columns. Keep a top-level declaration in column 1 by placing a leading comment on its own line. Markers inside quotes or literal assembly instructions are data. The lexer chooses the longest token.

Use spaces for indentation. A tab in the leading margin is a syntax
error. Tabs inside comments or quoted data and tabs separating tokens
after the margin are not indentation. Source positions count Unicode
scalar values, not bytes or terminal cells. Editor adapters convert
these positions to the negotiated protocol coordinates.

In Surface, quote each hyphenated identifier in full with backticks
at its declaration and every use. This rule also applies to names
emitted by templates. For example, declare ``pub type `Lane-2` = u8``
in `layout.vive`. After `import layout`, write
`` x:layout.`Lane-2` ``. To use `x:Width`, import
``layout (`Lane-2` as Width)``. `Lane_2` is a distinct name.
For a type parameter, put any bound outside the quotes.
For example, ``fn next<`V-1`:integer>(x:`V-1`):`V-1` => x +% 1``
gives `next<u8>(255)` the value zero.
In an expression `a-b` subtracts `b` from `a`, even if a place
named `` `a-b` `` exists. [Open interface methods](#methods-and-associated-types)
still require names without hyphens. File paths, physical Core
symbols and [CLI entry names](#s-export-002) keep their own spellings.

A `0x` or `0b` prefix needs a digit in its base. An underscore also needs a following digit in that base. At end of input `0xa_` yields `0xa`, `_` and the end marker at column 5. Adding one space moves the end marker to column 6. [Lexer regression](../../core/tests/unit/SurfaceLexer.lean) · [Token span proof](../../proofs/lean/ViveProofs/Grammar/Lexer/Spans.lean)

`INT` is a decimal, `0x` hexadecimal or `0b` binary integer. Code assignments and unsigned column literals use this same spelling, including the lowercase prefix. Underscores may occur only between digits. A leading minus is a separate operator. `FLOAT` contains a decimal point with digits on both sides, or an exponent `e`/`E` with optional sign and digits. The token includes the exponent. Two consecutive dots start a range. `STRING` uses double quotes, valid Unicode scalars and escapes `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, `\u{hex}`. Invalid escapes, surrogates and values above `0x10FFFF` are errors. There is no implicit Unicode normalization.

`BYTE-STRING` accepts text (`STRING`) or a byte literal written `b"..."`. A raw scalar contributes its UTF-8 bytes in both forms. The short escapes are `\\`, `\"`, `\n`, `\r`, `\t` and `\0`. Only text accepts `\u{hex}`. Only byte literals accept `\xHH`, which consumes two hexadecimal digits and emits one octet. For example, `"\u{ff}"` equals `b"\xc3\xbf"`, and `b"\xff"` has length one. Both forms end on the same line and add no terminator. Family constants, membership sets, match arms and byte operands use these rules. [Core operands](../../core/spec/SPEC.md#quoted-byte-arguments) · [Decoder proof](../../proofs/lean/ViveProofs/Grammar/ByteLiterals.lean)

`TABLE-WORD` in a flat integer table uses `INT`. It also accepts the
Core spelling `0X` followed by consecutive hexadecimal digits. A table
word must fit in 64 unsigned bits and in the declared element width.

`BE-QUOTED-BYTES` is the single token `be"..."`. It uses the escapes of
`b"..."` and fills one integer cell, most significant byte first. The
bytes must fill the declared width exactly. Use it in an
[integer table](../../core/spec/SPEC.md#literal-tables-and-row-offsets)
or an unsigned column without a family annotation. A code column can
also take it as a default. Static family rows preserve the spelling.
For a public fragment row such as `First Ink::Red be"AB"`, `api` reports
the row pattern and the value of `Ink::Red`.

`IDENT` excludes the spellings in `reserved-word`, including `view`, `true` and `false`. Context determines the meaning of other words. For example, `domain host = 0..=9` declares a domain named `host`, while `host Row value:word` declares the visible fields of a host object.

Template inputs, private locals and static binders also reserve statement keywords, `val`, integer type names, value intrinsics, type layout queries, word instructions and the names `dup`, `release`, `pack`, `unpack` and `inject`. Quote such a name at the declaration and each use. Inside ``static for `fn` in [3 4]``, `` `fn` `` reads the column and `fn` introduces a function.

Physical and logical procedures use `CORE-NAME` for places. A mode and its operand form one argument even in a call without parentheses. A comma after a mode word makes it a separate name. In the parameter `edit edit` of [`resize_clone_seed`](../../core/std/sequence_resize.vive), the first `edit` sets the access mode and the second names the place read by `edit.remaining`. The [Lean specification](../../proofs/lean/README.md) describes the lexical rules.

Logical field selectors and fresh frame destinations use place names.
For example, `page.view` reads a field and `if try invoke page_read(&page, value: view)`
can introduce `view` in the caller. Bare `true` and `false` always denote
Boolean literals in expressions. Declaring either as a place requires
backticks. The quotes preserve the name in the public interface. For
example, `` fn read(`true`:word):word => `true` `` accepts `read(true: 9)`
and returns 9. Quote a place such as `` `if` `` when an expression would
otherwise start with a keyword. A quoted callee keeps its name in a test,
an outcome match or a parallel call, even in `` if !try `in`(x) fail ``.
[Worker and task names](../../core/tests/integration/source_forms/logical_calls/arguments.py)

Quoted places have the same roles in a typed group, a finite column, an indexed edit,
a byte transfer, a host view or an `await`. For example,
`` first = `if` = 7 `` writes both places, and
`` write `out-bytes`[1] u8(`if`) `` writes 7 at byte offset 1.
[Field and destination names](../../core/tests/integration/source_forms/logical_calls/places.py)

The same rules hold in a statement fragment. After `` `true` := 9 ``,
`guard true` tests the literal and `` dst = `true` `` reads the private
place. `n` and `` `n` `` name the same private place. A selector such
as `` row.`n` `` still reads the row's field. In a call, even a
same-named private place leaves the spelling intact. With an expected
variant, `Value(n)` constructs the matching case, while
`` `Value`(n) `` calls a declaration. `clz<T>(n)` keeps its type argument
and calls a generic declaration.
[Fragment calls](../../core/tests/integration/source_forms/logical_calls/constructors.py)
[Quoted fragment places](../../core/tests/integration/source_forms/logical_calls/native_templates.py)

`C-BASE` is an unquoted ASCII C identifier excluding C11 keywords, or one of `char`, `void`, `short`, `int`, `long`, `unsigned`, `signed`, `float` and `double`. It names the type pointed to by a C argument.

Inside an indented procedure, an open parenthesis continues the statement across physical lines. The [clamp example](examples/clamp.vive) puts the two operands of `min` on separate lines. The inner `max` closes first. The line that closes `min` ends the return statement. The continuation lines do not open new scopes.

### Read the grammar

Start at `program`. A file may name its module once. Put the header first in new source. A header can also stand alone or follow a declaration. Without a header, `logical-program` requires at least one declaration. An indented `fn` body uses logical inputs and an indented `proc` body names physical slots. A concise `fn` uses `=>` for its expression. A header ending in `= core` binds a separately supplied implementation. The [Core grammar](../../core/spec/SPEC.md#ordinary-source-and-grammar) describes raw instructions and physical declarations ending in `end`.

The grammar describes token sequences. Type checking, name resolution, custody, and permission to call a worker are separate from recognizing a production. See [precedence](#s-expr-001) for grouping and evaluation order.

The EBNF uses quoted terminals, comma for concatenation, `|` for alternatives, `[ ]` for optional terms and `{ }` for repetition. Parentheses group grammar expressions. Uppercase lexical classes are defined above. This grammar is also maintained as [grammar.ebnf](grammar.ebnf).

<!-- grammar:start -->
```ebnf
(* Surface 1.0. The shared rules specify typing, ownership and execution. *)
program = logical-program | { logical-declaration }, module-header, { logical-declaration } ;
module-header = "module", place-path, NEWLINE ;
reserved-word = "module" | "import" | "pub" | "domain" | "resource" | "type"
              | "record" | "interface" | "impl" | "const" | "view" | "edit" | "take"
              | "using" | "return" | "if" | "else" | "while" | "for" | "parallel" | "in"
              | "match" | "scope" | "break" | "continue" | "unsafe" | "spawn" | "await"
              | "true" | "false" ;
logical-program = logical-declaration, { logical-declaration } ;
declaration-block = INDENT, logical-program, DEDENT ;
(* Private ambient primitives and formulas use a precision-qualified
   operation. Only native_expr accepts a group of results. *)
ambient-name = CORE-NAME | family-name ;
ambient-declaration = "ambient", "fn", ambient-name, "=", ( "f32" | "f64" ), ".", ambient-operation, NEWLINE ;
ambient-operation = ambient-name | ( "expr" | "call_expr" ), ambient-expression
                  | "region_expr", [ "ordered" ], ambient-expression
                  | "native_expr", ( ambient-expression | "[", ambient-expressions, "]" ) ;
ambient-expressions = ambient-expression, { ",", ambient-expression } ;
ambient-expression = ambient-term, { ambient-operator, ambient-term } ;
ambient-bits = INT | "(", ambient-bits, ")" ;
(* An integer outside bits must use base ten. *)
ambient-term = { "!" | "-" }, ( INT | FLOAT | "bits", "(", ambient-bits, ")" | "(", ambient-expression, ")"
             | ambient-name, [ "(", ambient-expressions, ")" ] ) ;
ambient-operator = "+" | "-" | "*" | "/" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" ;
(* Imported aliases and namespace names can be contextual words such as take and view. *)
import-member = CORE-NAME, [ "as", CORE-NAME ] ;
import-source = ( place-path | STRING ), [ "as", CORE-NAME ] ;
(* A selection can continue across lines inside its parentheses. *)
import-members = "(", import-member, { ",", import-member }, ")" ;
import-item = import-source, [ import-members ] ;
import-declaration = "import", ( "proc", CORE-NAME | import-item, { ",", import-item } ), NEWLINE
                   | "pub", "import", import-source, import-members, { ",", import-source, import-members }, NEWLINE ;
method = place-path, [ "as", CORE-NAME ] ;
namespace-header = "namespace", [ code-name | family-name ] ;
logical-declaration = import-declaration | "methods", method, { ",", method }, NEWLINE
                    | ambient-declaration | logical-type-decl | code-declaration | numeric-table
                    | static-code-declaration
                    | namespace-header, NEWLINE, declaration-block
                    | fragment-header, NEWLINE,
                      INDENT, ( logical-statements | projected-rows | generated-rows ), DEDENT
                    | family-member
                    | literal-table
                    | family-header, NEWLINE,
                      INDENT, family-declaration, { family-declaration }, DEDENT
                    | family-instance, NEWLINE, [ INDENT, logical-statements, DEDENT ]
                    | static-header, NEWLINE, template-block ;
template-block = INDENT, template-declaration, { template-declaration }, DEDENT ;
(* The precision in a static template can name a parameter. Its expansion
   must yield f32 or f64 in the ambient declaration. *)
(* A logical declaration can itself be a family instance or another static header with its body. *)
template-declaration = logical-declaration | template-table | "ambient", "fn", ambient-name, "=", ambient-name, ".", ambient-operation, NEWLINE
                     | provider-binding, ( "effect" | "nowait" ), template-effect-name, effect-target, [ ":", CORE-NAME ], NEWLINE
                     | static-binding, NEWLINE
                     | "static", "if", logical-value, NEWLINE, template-block,
                       [ "static", "else", NEWLINE, template-block ] ;
(* Each bare member takes the next integer, starting at zero.
   Inline members follow "=". Indented rows end at dedent. *)
catalog-header = name-part, [ "c", [ name-part ] ],
                 [ "lookup", name-part, [ "by", name-part ] ] ;
code-declaration = [ "pub" ], "codes", catalog-header,
                   ( code-layout | "=", code-member, { code-member }, NEWLINE ) ;
static-code-declaration = [ "pub" ], "static", "codes", catalog-header, projected-layout ;
code-layout = NEWLINE, INDENT, ( code-rows | code-attributes ), DEDENT
            | "columns", column-line, INDENT, code-entries, DEDENT ;
projected-layout = ( NEWLINE, INDENT, [ "columns", projected-columns ] | "columns", column-line, INDENT ),
                   [ "order", "by", "name", NEWLINE ], projected-rows, DEDENT ;
projected-columns = column-line | NEWLINE, INDENT, column-line, { column-line }, DEDENT ;
column-line = code-column, { code-column }, NEWLINE ;
projected-rows = projected-row, { projected-row } ;
projected-name = ( code-name | family-name ), [ "=", ( INT | code-name | family-name ) ] ;
projected-row = ( projected-name | "(", projected-name, { projected-name }, ")" ), { [ member-name, ":" ], ( code-attribute | family-symbol | projected-bytes ) }, NEWLINE
              | static-binding, NEWLINE
              | "static", "if", logical-value, NEWLINE, INDENT, projected-rows, DEDENT,
                [ "static", "else", NEWLINE, INDENT, projected-rows, DEDENT ]
              | "static", "for", family-parameters, "in", family-rows,
                NEWLINE, INDENT, projected-rows, DEDENT ;
code-rows = code-row, { code-row } ;
code-row = code-member, { code-member }, NEWLINE | INDENT, code-rows, DEDENT ;
member-name = code-name | bound-name ;
code-member = member-name, [ "=", ( INT | scalar-member | bound-input ) ] ;
code-name = IDENT | reserved-word ;
catalog-name = place-path | [ place-path, "." ], family-name, { ".", name-part } ;
code-value = catalog-name, code-selector ;
code-selector = "::", ( CORE-NAME | family-name | "*" ), { ".", ( CORE-NAME | family-name ) } ;
code-number = INT | code-value ;
(* In logical bodies, nameof(Family, expression) uses ordinary call syntax. *)
code-set = catalog-name, "::", ( "*" | "[", [ CORE-NAME, { ",", CORE-NAME } ], "]" ) ;
code-attributes = "columns", column-line, code-entries ;
column-width = "u8" | "u16" | "u32" | "u64" | "word" ;
column-family = ( column-width | BOUND-NAME | bound-name ), "<", catalog-name, [ ".", "mask" ] ;
(* A template supplies a supported width or complete column type. *)
column-type = column-width | column-family, ">" | "f32" | "f64" | "bytes" | CORE-NAME | bound-name ;
(* A byte column accepts a quoted byte string or a name as literal bytes.
   Its ".." default supplies the current member name. *)
(* A type close immediately followed by a default lexes as one token. *)
code-column = member-name, [ ":", column-type ], [ "=", ( code-attribute | ".." ) ]
            | member-name, ":", column-family, ">=", ( code-attribute | ".." ) ;
(* Table indices are row numbers. A column schema selects numeric types only. *)
numeric-table = [ "pub" ], "table", code-name,
                ( column-width, [ "offsets", code-name, column-width ], NEWLINE, INDENT, integer-row, { integer-row }
                | ( ( "f32" | "f64" ), NEWLINE, INDENT | NEWLINE, INDENT, "columns", numeric-column, { numeric-column }, NEWLINE ),
                  numeric-row, { numeric-row } ), DEDENT ;
numeric-column = code-name, [ ":", ( column-width | "f32" | "f64" ) ] ;
integer-row = integer-cell, { integer-cell }, NEWLINE ;
(* TABLE-WORD and BE-QUOTED-BYTES use the Core table token classes. *)
integer-cell = TABLE-WORD | BYTE-STRING | BE-QUOTED-BYTES ;
numeric-row = numeric-cell, { numeric-cell }, NEWLINE ;
(* A ratio occupies one floating data cell. Both operands are whole
   decimal numerals adjoining "/" and the denominator is positive. *)
ratio-cell = [ "-" ], INT, "/", INT ;
scalar-member = code-name, ".", code-name ;
numeric-cell = [ "-" ], ( INT | FLOAT ) | ratio-cell | scalar-member | BE-QUOTED-BYTES ;
(* A template can supply names, widths and cells. Expansion
   must produce a numeric-table with literal rows. *)
template-table = [ "pub" ], "table", name-part,
                 ( name-part, [ "offsets", name-part, name-part ], NEWLINE, INDENT
                 | NEWLINE, INDENT, "columns", template-column, { template-column }, NEWLINE ),
                 template-row, { template-row }, DEDENT ;
template-column = name-part, [ ":", name-part ] ;
template-row = template-cell, { template-cell }, NEWLINE ;
template-cell = integer-cell | name-part, ".", name-part
              | [ "-" ], ( FLOAT | ( INT | name-part ), [ "/", ( INT | name-part ) ] ) ;
code-entries = code-entry, { code-entry } ;
code-entry = ( code-member | code-group ), { [ member-name, ":" ], ( code-attribute | byte-parts ) }, NEWLINE | INDENT, code-entries, DEDENT ;
code-group = "(", code-member, { code-member }, ")" ;
code-attribute = numeric-cell | code-value | catalog-name, "::", "[", "]" | member-name | BYTE-STRING ;
(* Parenthesized parts form one cell of a bytes column after substitution. *)
byte-parts = "(", byte-part, { byte-part }, ")" ;
byte-part = BYTE-STRING | ".." ;
projected-piece = byte-part | CORE-NAME | "{", CORE-NAME, "}" | "..", name-part, ".", name-part
                | name-part, "::", name-part, ".", name-part ;
projected-bytes = "(", projected-piece, { projected-piece }, ")" ;
(* A final header can receive its body at instantiation. *)
family-declaration = family-member | template-table | logical-type-decl | ambient-declaration
                   | code-declaration | static-code-declaration | literal-table
                   | namespace-header, NEWLINE, INDENT, family-declaration, { family-declaration }, DEDENT
                   | ( core-binding | frame-header | function-header ), NEWLINE
                   | static-header, NEWLINE, INDENT, family-declaration, { family-declaration }, DEDENT
                   | static-binding, NEWLINE
                   | "static", "if", logical-value, NEWLINE, INDENT, family-declaration, { family-declaration }, DEDENT,
                     [ "static", "else", NEWLINE, INDENT, family-declaration, { family-declaration }, DEDENT ] ;
arithmetic-mode = ( "checked" | "wrapping" | "trap" ), [ "ambient" ] ;
family-member = logical-procedure | frame-procedure | logical-provider | "arithmetic", arithmetic-mode, NEWLINE
              | "places", ":", place-type, NEWLINE
              | "places", typed-groups, NEWLINE
              | signature-declaration, NEWLINE ;
signature-declaration = "signature", [ "edit" ], ":", typed-role, { [ "," ], typed-role }
                      | [ "pub" ], "signature", place-name, [ "cold" ], ( logical-signature | frame-signature ), [ authority ] ;
typed-role = typed-names | place-selection, ":", role-type ;
typed-groups = typed-names, { [ "," ], typed-names } ;
typed-names = name-part, { name-part }, ":", role-type ;
family-header = [ "pub" ], "family", template-head ;
literal-table = [ "pub" ], "static", "table", name-part,
                ( NEWLINE, INDENT, literal-table-line, { literal-table-line }, DEDENT
                | "=", NEWLINE, INDENT, generated-rows, DEDENT ) ;
literal-table-line = family-lines, [ "," ], NEWLINE ;
generated-rows = generated-row, { generated-row } ;
generated-row = literal-table-line
              | static-binding, NEWLINE
              | "static", "if", logical-value, NEWLINE, INDENT, generated-rows, DEDENT,
                [ "static", "else", NEWLINE, INDENT, generated-rows, DEDENT ]
              | "static", "for", family-parameters, "in", family-rows,
                NEWLINE, INDENT, generated-rows, DEDENT ;
static-binding = "static", family-parameter, ":=", logical-value ;
static-header = "static", "for", family-parameters, "in", family-rows ;
fragment-header = [ "pub" ], [ "asm" ], "fragment", template-head, [ "local", family-parameter, { [ "," ], family-parameter } ] ;
template-head = CORE-NAME, "(", [ template-names ], ")" | CORE-NAME, { template-parameter } ;
template-names = template-parameter, { ",", template-parameter } ;
(* Substitution turns the attached annotation into a place-type. *)
template-parameter = ( [ "syntax" | "place" | "static" ], family-parameter
                     | family-parameter, ":", fragment-input ), [ "=", template-argument ] ;
(* Fragment inputs, family inputs and static binders share a name reader.
   Quote reserved names at each use, including statement keywords, integer types and intrinsics. *)
family-parameter = CORE-NAME ;
family-names = family-parameter, { ",", family-parameter } ;
family-parameters = family-parameter, { family-parameter } | "(", family-names, ")"
                  | family-parameter, ",", family-parameter, { family-parameter } ;
family-instance = "instantiate", template-use ;
(* A call names a declaration visible in its lexical scope. *)
template-use = CORE-NAME, { ".", CORE-NAME }, template-arguments ;
fragment-call = "expand", template-use ;
(* BOUND-NAME denotes a visible template input, static column or static local.
   An input supplies a whole operand. Each hole in a generated name
   reads its own lexical binding. Grammar words are literal. *)
bound-input = BOUND-NAME | "{", BOUND-NAME, "}" ;
bound-name = [ code-name ], "{", BOUND-NAME, "}", { code-name | INT | "{", BOUND-NAME, "}" } ;
(* A bare fragment parameter captures one value. A place parameter
   names storage, a static parameter supplies compile-time data and
   a syntax parameter supplies one complete operand. FRAGMENT-TOKEN excludes
   brackets, semicolons and end of input. *)
fragment-input = fragment-part, { fragment-part } ;
fragment-part = FRAGMENT-TOKEN | "(", { fragment-part }, ")" | "[", { fragment-part }, "]"
              | "{", { fragment-part }, "}" ;
template-arguments = "(", [ template-argument, { ",", template-argument } ], ")" | { template-argument } ;
template-argument = ".." | family-constant | fragment-input | "[", [ static-family-row, { ",", static-family-row } ], "]" ;
(* Breaks after the outer "[" and before its matching "]" contribute
   NEWLINE. Other breaks between items and their tokens are whitespace.
   A final comma needs both boundary breaks.
   With one bare binder, every unparenthesized cell is a separate row. *)
family-bound = INT | catalog-name, [ code-selector ], { ".", name-part }
             | BYTE-STRING, ".", name-part | "(", logical-value, ")" ;
family-range = [ family-bound ], ( ".." | "..=" ), family-bound ;
named-rows = catalog-name, [ "(", "..", ")" ] ;
family-rows = family-range | named-rows | "[", [ family-lines, [ NEWLINE ] ], "]"
            | "[", NEWLINE, [ family-lines, [ [ "," ], NEWLINE ] ], "]" ;
family-body-rows = family-rows | "[", NEWLINE, "..", "body", NEWLINE, "]" ;
family-lines = static-family-row, { ",", static-family-row } ;
static-family-row = static-family-cell, { static-family-cell } | "(", static-family-cell, { ",", static-family-cell }, ")" ;
static-family-cell = family-constant | BE-QUOTED-BYTES | static-family-number | "(", static-family-number, ")" ;
static-family-number = "-", INT | typed-integer ;
typed-integer = ( "word" | integer-type ), "(", signed-integer, ")" ;
(* In template bodies the pieces of an interpolated name are adjacent.
   Each hole reads the lexical binding of the enclosed name. *)
family-name = [ code-name ], "{", CORE-NAME, "}", { code-name | INT | "{", CORE-NAME, "}" } ;
family-symbol = ( CORE-NAME | family-name ), { ".", ( CORE-NAME | family-name ) },
                ( "(", "..", ")" | [ code-selector ],
                { "[", [ "@" ], ( static-family-number | CORE-NAME | code-number ), "]", { ".", ( CORE-NAME | family-name ) } } ) ;
family-constant = family-symbol | INT | FLOAT | BYTE-STRING ;
signed-integer = [ "-" ], INT ;
(* A selected integer must expand to a literal or an integer limit. *)
declaration-integer = [ "-" ], bound-input | [ "-" ], typed-integer | signed-integer | ( "word" | integer-type ), ".", ( "min" | "max" ) ;
domain-decl = "domain", ( IDENT | bound-name ), "=", ( declaration-integer, [ ( ".." | "..=" ), declaration-integer ] | "word" | integer-type ) ;
(* The two signs of an increment or decrement must be adjacent. *)
unit-op = "+", "+" | "-", "-" ;
prefix-op = "!" | "-" | "~" | "await" | "move" | "edit" | "&" ;
atom = INT | FLOAT | "true" | "false" ;
infix-op = "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">=" | numeric-op ;
numeric-op = "+" | "-" | "*" | "+%" | "-%" | "*%" | "/" | "%" | "<<" | ">>" | "<<%" | ">>%" | "&" | "^" | "|" ;
(* IDENT, INT, FLOAT, STRING and BYTE-STRING are lexical classes defined by S-LEX-001. *)

(* S-FRAME-001. CORE-NAME is a physical symbol. Backticks quote one symbol.
   Core interprets the assembled operands, including type arguments, windows,
   frame groups and grants, according to the receiving declaration or opcode. *)
procedure-visibility = [ "pub", [ "policy" ] ] ;
(* The mixed reader pairs this header with a Core instruction block through its end row. *)
core-binding = ( function-header | frame-header ), "=", "core", [ "(", CORE-NAME, ")" ] ;
frame-header = procedure-visibility, "proc", place-name, [ "cold" ], [ progress ], frame-contract ;
frame-procedure = frame-header, logical-body ;
frame-contract = ( frame-signature | ":", role-path, frame-exits ), [ authority ] ;
frame-signature = ( "(", [ frame-inputs, [ "," ] ], ")" | frame-inputs ), frame-exits ;
frame-inputs = frame-formal, { [ "," ], frame-formal } ;
frame-exits = "ok", frame-mask, "err", frame-mask | [ ":", role-type | "->", frame-roles ], [ "!", frame-roles ] ;
frame-mask = "(", [ ( "=" | frame-member ), { ",", frame-member } ], ")" ;
permit-argument = "@", name-part, [ ":", name-part ] ;
frame-member = frame-state | permit-argument | name-part, [ ":", role-type ] ;
frame-roles = frame-state, { ",", frame-state } | named-outputs ;
frame-formal = frame-state | "..", catalog-name | [ logical-mode ], ( frame-word | opened-input | frame-slot, { frame-slot }, ":", role-type ) ;
frame-slot = name-part, [ "?" ] ;
(* Named Core frames can accompany Surface declarations. Clauses end at dedent. *)
named-frame = "frame", frame-name, frame-field, { frame-field }, NEWLINE,
              [ INDENT, frame-clause, { frame-clause }, DEDENT ] ;
(* A physical name starts with an unquoted identifier. Each FRAME-TAIL
   touches the preceding token and contains only letters, digits, _ or -. *)
frame-name = FRAME-NAME, { FRAME-TAIL } | family-name ;
frame-field = frame-name, ":", place-type ;
frame-clause = ( "expose" | "state", frame-name ), { frame-name }, NEWLINE ;
frame-state = "%", role-path ;
frame-arguments = "(", [ frame-argument, { ",", frame-argument } ], ")" ;
(* In a logical procedure, name trailing operands in declaration order
   or override positions immediately after a forwarded range.
   A skipped input needs a declared default or a forwarded place. *)
frame-argument = [ argument-label, ":" ], ( frame-operand | logical-value )
               | argument-range | "group", frame-arguments ;
frame-operand = [ "edit" | "move" | "take" | "&" ], frame-word
              | [ "edit" ], frame-word, "[", frame-window, "]"
              | [ "edit" | "&" ], frame-word, "[", logical-value, "]", { ".", CORE-NAME } ;
(* A staged word occupies one position. Only success writes dst. *)
policy-arguments = "(", [ policy-actual, { ",", policy-actual } ], ")" ;
policy-actual = frame-argument | staged-word ;
staged-word = [ argument-label, ":" ], frame-word, "=>", place-path ;
frame-call = call-policy, logical-operation, policy-arguments ;
frame-word = frame-part, { frame-part } | [ plain-frame-word ], "=", [ frame-word ] ;
plain-frame-word = frame-part, { frame-part } ;
frame-part = CORE-NAME | family-name | computed-word | INT | BYTE-STRING | FLOAT | ":" | "::" | "." | "?" | "@" | "%" | "|" | "-"
           | "->" | "+" | "*" | "/" | "<<" | ">>" | ".." | "&"
           | frame-type-arguments | array-type
           | "[", { frame-count-part }, "]"
           | "[", frame-word, ",", frame-word, { ",", frame-word }, "]" | "[", frame-window, "]" ;
(* Lookahead retains a primitive integer's parentheses and groups in
   trailing counts. The range-bound and dimension rules determine their values. *)
frame-count-part = frame-word | "(", { frame-count-part }, ")" ;
frame-type-word = ( frame-part | typed-integer ), { frame-part | typed-integer } ;
frame-type-arguments = "<", frame-type-word, { ",", frame-type-word }, ">" ;
authority = "!", "{", [ "spawn" ], "}" ;
procedure-signature = ( logical-signature | ":", role-path, [ logical-exits | anonymous-exits ] ), [ authority ] ;
function-header = procedure-visibility, "fn", place-name, [ "cold" ], [ "open", "in", frame-word ],
                  [ progress ], [ "[", arithmetic-mode, "]" ], [ procedure-signature | authority ] ;
(* A function with no statements still has to satisfy its return contract. *)
logical-procedure = function-header, ( logical-body | NEWLINE ) ;
(* In the token stream of a logical body, a physical line break inside
   open parentheses is whitespace. The next NEWLINE occurs at depth zero. *)
logical-body = "=>", logical-body-results, [ logical-fallback ], NEWLINE | NEWLINE, INDENT, logical-statements, DEDENT ;
(* A typed header precedes the Core target sections and their closing end. *)
callable-header = "fn", place-name, procedure-signature | "proc", place-name, frame-contract ;
assembly-header = "asm", callable-header ;
logical-provider = provider-binding, [ provider-effect ], NEWLINE | region-binding, NEWLINE ;
region-binding = [ "pub" ], "extern", "region", "fn", place-name, procedure-signature,
                 "=", ( CORE-NAME, [ CORE-NAME ] | ( "edit" | "initialize" ), "via", frame-word ) ;
provider-binding = [ "pub" ], "extern", "c", [ provider-mode ], callable-header, "=", provider-target ;
(* A complete type, selection, splice or default ends an input group.
   Inside parentheses, use a comma before &role or to end an untyped group. *)
input-group = named-input | default-group ;
default-group = [ "val" ], name-part, [ ":", role-type ], "=", ( declaration-integer | IDENT ) ;
input-list = input-group, { [ "," ], input-group } ;
parenthesized-inputs = "(", [ input-list, [ "," ] ], ")" ;
procedure-inputs = parenthesized-inputs | input-list ;
logical-signature = procedure-inputs, [ logical-exits ] | logical-exits
                  | parenthesized-inputs, anonymous-exits ;
anonymous-exits = ":", role-type, [ logical-refusal ] ;
(* An arrow always names output places. An anonymous result follows the closing parenthesis. *)
logical-exits = "->", named-outputs, [ logical-refusal ] | logical-refusal ;
role-type = place-type, [ "@", role-path, ( "&", role-path | { "|", role-path } ) ] ;
named-outputs = logical-output, { [ "," ], logical-output }
              | required-output, { required-output }, result-default, { [ "," ], result-default } ;
result-default = logical-output, "=", declaration-integer ;
required-output = logical-output, "," | output-names, ":", role-type ;
logical-output = output-names, [ ":", role-type ] ;
output-names = role-path, { role-path } ;
logical-refusal = "!", logical-error, { [ "," ], logical-error } ;
logical-mode = "view" | "edit" | "take" | "val" ;
logical-input = logical-group | "&", name-part | [ logical-mode ], opened-input ;
opened-input = place-selection, [ ":", role-type ] ;
selected-place = name-part, place-selector ;
place-selector = "(", ( ".." | CORE-NAME, { CORE-NAME } ), ")" ;
named-input = logical-input | "..", [ CORE-NAME, ":" ], catalog-name ;
logical-error = role-path, { role-path }, [ ":", role-type ] ;
logical-group = [ logical-mode ], name-part, { name-part }, [ ":", role-type ] ;
logical-statements = ( logical-line | logical-control ), { logical-line | logical-control } ;
(* Packed stores resolve the width (u16, u24, u32, u48 or u64) after
   family substitution. The order, index and value are expressions. *)
frame-index-store = ( CORE-NAME | family-name ), ".", ( CORE-NAME | family-name ), [ "(", logical-value, ")" ],
                    "[", frame-index, "]", "=", logical-value ;
(* A name declared in a place procedure, such as view, can appear at any
   depth of its expressions. Resolution checks the name in its scope. *)
frame-assignment = frame-index-store | frame-place, "=", logical-values | tuple-places, "=", logical-results ;
(* Each name is a separate operand. An initial statement keyword keeps its
   usual meaning. A comma after it introduces the explicit tuple form. *)
destination-names = name-part, { name-part } ;
binding-names = destination-names | name-part, ",", name-part, { ",", name-part } ;
tuple-places = destination-names | place-path, ",", place-path, { ",", place-path } ;
(* A space-delimited call starts with a named operation. Its operands
   begin with a symbol, borrow, literal or forwarded range. Their parts are adjacent. *)
logical-operation = ( name-part | computed-word | frame-place, ".", name-part ), { ( "." | "-" ), name-part | frame-type-arguments } ;
logical-operand = [ argument-label, ":" ], ( [ "edit" | "move" | "&" ], ( CORE-NAME | family-name ) | INT | FLOAT | BYTE-STRING | ".." ), { frame-part | "=" } ;
logical-update = frame-place, numeric-op, "=", logical-value ;
logical-unit-update = frame-place, unit-op ;
logical-call-update = frame-place, ".", "=", CORE-NAME, [ frame-type-arguments ], frame-arguments ;
member-writes = "set", frame-place, "(", member-write, { [ "," ], member-write }, ")" ;
member-write = CORE-NAME, [ ":", logical-value ] ;
frame-window = [ logical-value ], "..", [ logical-value ] | logical-value, ",", logical-value
             | [ logical-value ], "..=", logical-value ;
(* A leading "@" requires a scalar byte layout. The expression counts bytes. *)
frame-index = [ "@" ], logical-value ;
(* In logical bodies, the braces start with an adjacent opening parenthesis.
   Use integer arithmetic and the lengths of selected code families. *)
computed-word = [ IDENT | family-name ], "{", "(", logical-value, ")", { infix-op, frame-prefix }, "}" ;
frame-place = ( CORE-NAME | family-name | computed-word ),
              { ".", name-part, [ "(", logical-value, ")", "[", frame-index, "]" ] | "[", ( frame-window | frame-index ), "]" } ;
logical-values = logical-value, { ",", logical-value } ;
(* A logical assignment, binding, return or fail can also supply
   one positional group between commas or up to the end of the statement. *)
logical-result = logical-value | "..", ( field-literal | place-path ) | result-group ;
logical-results = logical-result, { ",", logical-result } ;
logical-body-results = logical-results | "if", logical-condition, "then", logical-results, "else", logical-results ;
(* Set members must reduce to integer constants. *)
logical-set-member = logical-bound ;
(* A complete flat list uses whitespace between successive cells.
   In an expression list, a member must not start with a cell, a gap
   and a minus attached to digits. Write [5, -2, 9] or [(5 - 2), 9]. *)
plain-set-member = INT | IDENT | "-", INT ;
plain-set = "[", plain-set-member, plain-set-member, { plain-set-member }, "]"
          | catalog-name, "::", "[", CORE-NAME, CORE-NAME, { CORE-NAME }, "]" ;
logical-membership-set = code-set | plain-set | BYTE-STRING | "[", [ logical-set-member, { ",", logical-set-member } ], "]" ;
(* Write each operator in the expression. Bounds and updates require a numeric-op. *)
logical-value = frame-prefix, { infix-op, frame-prefix | "in", ( logical-membership-set | logical-bound, ( ".." | "..=" ), logical-bound ) } ;
logical-bound = frame-prefix, { numeric-op, frame-prefix } ;
(* Type arguments touch the preceding name and end before "(" or ".". *)
frame-prefix = { prefix-op }, frame-primary,
               { ( "(", [ frame-value-arguments ], ")" | ".", CORE-NAME, [ frame-type-arguments ] | "[", ( frame-window | frame-index ), "]" ) | ".", family-name, [ frame-type-arguments ] } ;
frame-value-arguments = static-elements | frame-value-argument, { ",", frame-value-argument } ;
(* In a logical body, gaps delimit simple operands between commas.
   A range keeps its source: ".. value" reads the same way as "..value".
   A bare range may end a group or precede a labelled atom. A mode
   change or compound operand still uses a comma. *)
(* A column has at least two cells. Whitespace separates explicit cells. *)
finite-name = CORE-NAME, { ".", CORE-NAME } ;
finite-cell = INT | finite-name ;
finite-column = "[", ( static-elements | finite-cell, finite-cell, { finite-cell } ), "]" ;
column-test = ( "all" | "any" ), finite-column, [ ".", finite-name, [ "(", ")" ] ],
              [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ), ( code-number | signed-integer | finite-name ) ] ;
positional-cell = ( place-path | computed-word, { ".", name-part } ),
                  { "[", [ "@" ], ( CORE-NAME | code-number ), "]", { ".", CORE-NAME } }
                | family-constant, { ".", ( IDENT | family-name ) } ;
result-cell = positional-cell | "..", ( field-literal | place-path ) ;
result-group = result-cell, result-cell, { result-cell } ;
argument-label = name-part, { ".", name-part } ;
argument-cell = [ argument-label, ":" ], ( positional-cell | tuple-column ) | argument-range ;
argument-group = argument-cell, argument-cell, { argument-cell } ;
(* Named operands occur in declaration order. With a range they immediately
   follow it. Without one they form a suffix in a logical call or constructor. *)
frame-value-argument = [ argument-label, ":" ], logical-value | argument-range | frame-state | permit-argument
                     | ( "edit" | "move" ), frame-place, { frame-place }
                     | argument-group ;
argument-range = "..", [ field-literal | place-path ] ;
field-literal = [ "-" ], ( INT | FLOAT ) | "true" | "false" ;
(* In the single right-hand expression of a multiple assignment or
   binding, a spaced column supplies one cell per destination. *)
tuple-column = "each", finite-column ;
(* A template supplies every positional operand of a call or constructor,
   every element of a fixed array or byte table, or a whole finite column. *)
static-for = "static", "for" ;
static-elements = static-for, family-parameters, "in", family-rows, "=>", logical-value ;
frame-primary = "[", static-elements, "]"
              | tuple-column | column-test | family-name, [ frame-type-arguments ]
              | [ catalog-name, "::" ], computed-word, [ frame-type-arguments ]
              | atom | code-value | BYTE-STRING | CORE-NAME, [ frame-type-arguments ]
              | "..", "0" | "if", logical-value, "then", logical-value, "else", logical-value
              | ".", [ CORE-NAME ], "(", [ frame-value-arguments ], ")"
              | "(", [ logical-values ], ")" | "[", { logical-value, [ "," ] }, "]" ;
logical-field-offset = "edit", CORE-NAME | logical-value ;
logical-field-group = CORE-NAME, "(", logical-values, ")" ;
logical-place-call = logical-operation, logical-operand, { logical-operand }
                   | call-policy, logical-operation, policy-word, { policy-word } ;
policy-word = logical-operand | staged-word ;
logical-call = logical-operation, "(", [ frame-value-arguments ], ")"
             | "type", ".", layout-operation, "(", frame-place, ",", place-type, ")" ;
layout-operation = "size" | "align" | "all_bits_valid"
                 | "bit_width" | "bit_mask" | "msb_mask" | "is_signed"
                 | "fraction_bits" | "exponent_bits" | "exponent_bias" ;
logical-condition = logical-value | [ "!" ], "try", ( logical-call | frame-call | logical-place-call | "invoke", parallel-call ) ;
(* A typed group shares one initializer. *)
logical-binding = destination-names, ":", role-type, ":=", logical-value
                | ( binding-names | computed-word ), ":=", logical-results ;
logical-fallback = "or", ( "return" | "fail" ), [ logical-body-results ] ;
logical-chain = CORE-NAME, "=", CORE-NAME, "=", { CORE-NAME, "=" }, logical-value ;
logical-using = "using", [ "on", "fail" ], name-part, [ ( [ ":", role-type ], ":=" | "=" ), logical-value ] ;
logical-cleanup = ( "drop" | "clear" ), name-part, { ",", name-part } | logical-using ;
static-bytes = "static", "bytes", CORE-NAME, [ "as", CORE-NAME ] ;
logical-local = name-part, { name-part }, [ ":", role-type ] ;
logical-locals = "let", ( "..", CORE-NAME | logical-local, { ",", logical-local } )
               | "view", CORE-NAME, [ ":", role-type ], ":=", logical-value ;
(* A complete statement after then occupies a branch-local block. *)
logical-inline = [ "else" ], "if", logical-condition, "then", logical-line ;
logical-alternate = "else", logical-line ;
(* A raw match passes its branch separators as individual operands. *)
frame-branch = name-part, { ",", name-part }, ",", "->", ",", name-part ;
frame-match = "match", "(", name-part, ",", frame-branch, { ",", "|", ",", frame-branch }, ")" ;
logical-transfer = ( "return" | "fail" | "yield", [ "fail" ] ), [ logical-body-results ] ;
logical-line = "on", "fail", logical-line
             | frame-match, NEWLINE
             | "if", logical-condition, ( logical-transfer | "break" | "continue" | "goto", name-part ), NEWLINE
             | ( logical-locals | "invoke", parallel-call, [ frame-successors | "either" ] | logical-place-call, [ frame-successors ]
                 | "..", "body" (* once inside a statement fragment *)
                 | fragment-call | lexical-expression
                 | ( "read" | "write" ), CORE-NAME, "[", logical-field-offset, "]", logical-field-group, { logical-field-group }
                 | frame-assignment | logical-chain
                 | logical-binding | selected-place, ":=", logical-values
                 | logical-places | logical-update | logical-unit-update | logical-call-update | member-writes
                 | ( logical-call | frame-call ), [ frame-successors | "either" | "or", "retry" ]
                 | "guard", logical-values, [ frame-successors ]
                 | logical-transfer
                 | "await", CORE-NAME
                 | "break" | "continue"
                 | logical-cleanup
                 | static-binding
                 | static-bytes
                 | "until", logical-condition | "goto", name-part | name-part, ":" ), [ logical-fallback ], NEWLINE ;
static-iteration = ( static-for | "static", "expand" ), family-parameters, "in", family-body-rows ;
logical-control = fragment-call, NEWLINE, INDENT, ( projected-rows | generated-rows ), DEDENT
                | scope | logical-inline | logical-alternate | ( fragment-call | lexical-head | scoped-function, lexical-value-body
                    | indexed-edit | region-edit | logical-using | "on", "fail" | "with", "ambient" | logical-opening
                    | "retry" | "repeat", [ logical-value ] | "if", logical-condition | "else", [ "if", logical-condition ] | "while", logical-condition
                    | logical-iteration | static-iteration ),
                  NEWLINE, INDENT, logical-statements, DEDENT
                | "static", "if", logical-value, NEWLINE, INDENT, logical-statements, DEDENT,
                  [ "static", "else", NEWLINE, INDENT, logical-statements, DEDENT ]
                | "match", match-subject, NEWLINE, INDENT, logical-arm, { logical-arm }, DEDENT
                | value-match-head, "match", match-subject, NEWLINE, INDENT, value-arm, { value-arm }, DEDENT ;
scope = "scope", NEWLINE, INDENT,
        ( logical-statements, DEDENT
        | launch, { launch }, [ foreground ], [ logical-statements ], DEDENT,
          [ "else", NEWLINE, INDENT, logical-statements, DEDENT ] ) ;
launch = CORE-NAME, ":=", "spawn", logical-call, NEWLINE ;
foreground = [ destination-names, ":=" ], "foreground", logical-call, NEWLINE ;
logical-iteration = logical-traversal, [ "where", logical-condition ] ;
logical-traversal = "for", name-part, "in", logical-interval
                  | "for", [ name-part, "," ], logical-item, "in", ( logical-value | collection-path ), [ "over", logical-interval ]
                  | "for", [ name-part, "," ], logical-item, logical-item, { logical-item }, "in",
                    collection-path, collection-path, { collection-path }, [ "over", logical-interval ] ;
logical-item = [ "set" | "place" ], ( name-part | selected-place ) ;
collection-path = [ "&" | "edit" ], frame-place ;
logical-interval = [ logical-value ], ( ".." | "..=" ), logical-value ;
logical-places = "place", place-alias, { ",", place-alias } ;
place-alias = name-part, "=", alias-path | place-selection ;
place-selection = alias-path, ( place-selector | ".", name-part ) ;
(* In a procedure header the coordinate after any @ is an INT or name-part. *)
alias-path = name-part, { ".", name-part | "[", frame-index, "]" } ;
(* In an authored template, a parameter can supply all or part of a name. *)
name-part = CORE-NAME | family-name ;
indexed-edit = "edit", place-path, "[", logical-value, "]", "as", ( name-part | selected-place ),
               [ "->", named-outputs ], ( "?" | "else", CORE-NAME ) ;
region-edit = "edit", "region", "<", plain-frame-word, ">", "[", logical-value, "]", "as",
              ( name-part | selected-place ), [ "->", named-outputs ], ( "?" | "else", CORE-NAME ) ;
logical-opening = "with", ( "edit" | "move" ), place-path, [ "as", ( logical-field-bindings | logical-case-bindings ) ] ;
logical-field-bindings = CORE-NAME, { CORE-NAME } | { CORE-NAME }, "..", { CORE-NAME } ;
case-fields = CORE-NAME, { ",", CORE-NAME } | { CORE-NAME, "," }, "..", { ",", CORE-NAME } ;
logical-case-bindings = CORE-NAME, "(", [ case-fields ], ")", "?" ;
(* At arm depth "|" separates labels. In parentheses it is a value operator. *)
logical-label = logical-value ;
place-bindings = "(", case-fields, ")" ;
outcome = ( "ok" | "err" ), [ "(", ( CORE-NAME | ".." ), { [ "," ], ( CORE-NAME | ".." ) }, ")" ] ;
match-subject = logical-value, [ "as", catalog-name ] | "try", ( logical-call | "{", CORE-NAME, "}" ) | parallel-call ;
arm-pattern = CORE-NAME, place-bindings | logical-label, { "|", logical-label }
            | outcome, [ ",", outcome ] | "unstarted" | "_" ;
logical-arm = static-iteration, NEWLINE, INDENT, logical-arm, { logical-arm }, DEDENT
            | arm-pattern, "=>", ( logical-line | logical-inline | NEWLINE, INDENT, logical-statements, DEDENT ) ;
value-match-head = binding-names, ":=" | destination-names, ":", role-type, ":="
                  | ( tuple-places | frame-place ), "=" | "return" | "fail" | "yield" ;
value-arm = static-iteration, NEWLINE, INDENT, value-arm, { value-arm }, DEDENT
          | arm-pattern, "=>", ( logical-body-results, [ logical-fallback ], NEWLINE | logical-line | NEWLINE, INDENT, logical-statements, DEDENT ) ;
frame-successors = "?" | "else", name-part | "->", name-part, { ",", name-part } ;

(* S-FRAME-002. A declaration can name a Core operation directly. *)
integer-type = "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" ;
range-bound = [ "-" ], bound-input | [ "-" ], typed-integer | signed-integer ;
range-type = "range", "<", range-bound, ",", range-bound, [ ",", integer-type ], ">" ;
dimension = dimension-term, { ( "+" | "-" ), dimension-term } ;
dimension-term = dimension-atom, { ( "*" | "/" | "%" ), dimension-atom } ;
(* A name in a fixed dimension must resolve to a static value. *)
dimension-atom = INT | ( "word" | integer-type ), "(", INT, ")"
               | name-part | code-value, [ ".", name-part ]
               | dimension-catalog, ".", ( "len" | "`len`" | family-name ) | "(", dimension, ")" ;
dimension-catalog = catalog-name | "(", dimension-catalog, ")", { ".", name-part } ;
object-view = ( "view" | "mutview" ), "<", place-type, ">" ;
place-type = "&", place-type | place-type-base, { "[", [ dimension ], "]" } ;
array-type = ( "array" | "`array`" ), "<", place-type, ",", dimension, ">" ;
place-type-base = integer-type | range-type | object-view | array-type
                | role-path, [ "<", place-type, { ",", place-type }, ">" ] ;
place-path = CORE-NAME, { ".", CORE-NAME } ;
role-path = name-part, { ".", name-part } ;
place-parameters = "<", place-parameter, { ",", place-parameter }, ">" ;
place-parameter = name-part, [ ":", name-part ] ;
place-name = ( CORE-NAME | family-name ), [ place-parameters ] ;
record-layout = [ "open", "in", frame-word ], [ "repr", "C" ], [ "align", ( INT | bound-input ) ], [ "allocator", "c", CORE-NAME, CORE-NAME ],
                [ "dispose", [ "clobbers_fp" ], ( "c" | "via" ), CORE-NAME ] ;
anchor = "anchored", place-type, [ "via", CORE-NAME ] ;
permissions = "derive", permission, { permission } ;
permission = CORE-NAME | "zero", "(", empty-field, { ",", empty-field }, ")" ;
empty-field = CORE-NAME, ":", ( signed-integer | CORE-NAME, ".", CORE-NAME ) ;
place-field = name-part, ":", place-type ;
record-header = [ "opaque" ], [ "mobile" ], "record", place-name, record-layout, [ anchor | "paired", CORE-NAME, CORE-NAME ]
              | [ "mobile" ], "resource", place-name, record-layout, [ anchor ]
              | "host", CORE-NAME ;
(* GROUP-NAME and GROUP-TAIL accept identifiers and backtick-quoted names.
   Neither accepts bare derive. GROUP-NAME also excludes bare read, order, repr, align, allocator, anchored, paired and vtable. *)
selected-field = CORE-NAME, "(", ( "*" | GROUP-TAIL, { GROUP-TAIL } ), ")", ":", place-type ;
field-prefix = ( [ "read" ], [ "order" ] | "order", "read" ), [ GROUP-NAME, { GROUP-TAIL } ] ;
field-initializer = "=", ( range-bound | scalar-member ) ;
record-field = field-prefix, ( place-field | selected-field ), [ field-initializer ] ;
(* The trailing unannotated group requires a places: default in the declaring file. *)
default-fields = ( [ "read" ], [ "order" ] | "order", "read" ), GROUP-NAME, { GROUP-TAIL } ;
packed-field = CORE-NAME, ":", CORE-NAME, [ "[", INT, "]" ] ;
(* The named static table or code family supplies field names in declaration order. *)
product-field = record-field | field-prefix, "..", catalog-name, ":", place-type, [ field-initializer ]
             | default-fields, field-initializer ;
product-fields = product-field, { product-field }, [ default-fields ] | default-fields ;
logical-type-decl = indented-impl | [ "pub" ], ( named-frame | indented-interface | indented-dynamic | indented-variant
                  | record-header, ( [ product-fields ], [ permissions ], NEWLINE
                    | NEWLINE, INDENT, { product-fields, NEWLINE }, [ permissions, NEWLINE ], DEDENT
                    | permissions, NEWLINE, INDENT, { product-fields, NEWLINE }, DEDENT )
                  | "packed", CORE-NAME, ( packed-field, { packed-field }, NEWLINE
                    | NEWLINE, INDENT, packed-field, { packed-field | NEWLINE }, DEDENT )
                  | "opaque", CORE-NAME, NEWLINE | domain-decl, NEWLINE | "type", place-name, "=", place-type, NEWLINE ) ;
progress = "[", "deadlock_free", "]" ;
template-effect-name = [ place-path, "." ], family-name, { ".", ( CORE-NAME | family-name ) } ;
effect-path = place-path, effect-target ;
effect-target = "@", ( CORE-NAME | INT ), { ".", CORE-NAME } ;
call-policy = [ "isolated" | "permit", "[", [ effect-path, { ",", effect-path } ], "]" ], "invoke" ;
provider-effect = "effect", "pure" | ( "effect" | "nowait" ), effect-path, [ ":", place-path ] ;
provider-mode = "noescape", [ "ambient" | "default_fp" | "saved_fp" ] | "threadsafe", [ "noescape", [ "ambient" | "default_fp" | "saved_fp" ] ] | "transfer" ;
provider-target = ( CORE-NAME | family-name ), [ provider-abi ], [ "via", frame-word, [ "(", place-path, { ",", place-path }, ")" ] ]
                | "*", place-path, [ c-arguments ], c-function-result
                | ".", CORE-NAME, "(", c-pointer, ")", ( "value" | "nonnull" | "nullable" )
                | "const", CORE-NAME, ( "value" | "nonnull" | "nullable" )
                | "address", CORE-NAME, ( "nonnull" | "nullable" )
                | "defined", CORE-NAME, "value" | ( "sizeof" | "alignof" ), "(", CORE-NAME, ")", "value" ;
provider-abi = "thread_local" | "global" | [ c-arguments ], ( "value" | "zero" | "nonzero" | "nonnull" | "nullable" | "nonnegative" | "void" | c-end ) ;
c-arguments = "(", [ c-input, { ",", c-input } ], ")" ;
c-input = "_" | "fn", ":", CORE-NAME | [ "data", ":" ], c-pointer | "len", ":", C-BASE, "*"
        | ( "out" | "inout" ), ":", c-cell
        | "out", ":", CORE-NAME, "*", ".", CORE-NAME ;
c-cell = C-BASE, "*" | c-pointer, "*" ;
c-end = "end", "(", place-path, ")" ;
c-pointer = [ "const" ], C-BASE, "*" ;
c-function-result = "value", [ "(", C-BASE, ")" ] | "zero" | "nonzero" | "nonnegative" | "void" | c-end
                  | ( "nonnull" | "nullable" ), "(", c-pointer, ")" ;
parallel-call = "parallel", frame-word, frame-arguments, "|", frame-word, frame-arguments ;
function-binder = ":=", [ "move" ], "fn" ;
scoped-function = "using", [ "on", "fail" ], name-part, ":", place-type, function-binder ;
lexical-binding = name-part, [ ":", place-type ], function-binder
                | scoped-function ;
lexical-head = lexical-binding, [ procedure-signature ] ;
lexical-value-body = [ procedure-signature ], "=>", logical-body-results ;
lexical-expression = lexical-binding, lexical-value-body ;
indented-interface = "interface", place-name, interface-body ;
interface-body = [ procedure-inputs ], NEWLINE, INDENT, interface-method, { interface-method }, DEDENT ;
interface-method = "fn", CORE-NAME, [ progress ], [ procedure-signature ], NEWLINE ;
indented-impl = "impl", [ place-parameters ], place-type, "for", place-type, NEWLINE,
                [ INDENT, { CORE-NAME, "=", frame-word, NEWLINE }, DEDENT ] ;
dynamic-header = "dynamic", CORE-NAME, "=", place-type ;
indented-dynamic = dynamic-header, NEWLINE | "dynamic", CORE-NAME, interface-body ;
indented-variant = [ "opaque" | "sealed" ], [ "mobile" ], "variant", place-name, [ anchor ],
                   ( "=", variant-case, { "|", variant-case }, [ permissions ], NEWLINE
                   | NEWLINE, INDENT, variant-case, NEWLINE, { variant-case, NEWLINE }, [ permissions, NEWLINE ], DEDENT
                   | permissions, NEWLINE, INDENT, variant-case, NEWLINE, { variant-case, NEWLINE }, DEDENT ) ;
variant-case = CORE-NAME, [ product-fields ] ;
```
<!-- grammar:end -->

Quote a case name that would introduce a declaration clause. For example,
``variant Phase = `derive` value:word | Done derive forget`` declares two cases.
Construct the first as ``Phase.`derive`(7)``. The same backticks protect
its name on an indented case line.

### Expression grouping and evaluation

<a id="s-expr-001"></a>
**S-EXPR-001 - Precedence.** Each row binds more tightly than those below it.

| Operation | Spelling |
|---|---|
| Postfix | Call, member, index |
| Prefix | `!` `-` `~` `await` |
| Product, quotient, remainder | `*` `*%` `/` `%` |
| Sum, difference | `+` `+%` `-` `-%` |
| Shifts | `<<` `>>` `<<%` `>>%` |
| Bitwise AND | `&` |
| Exclusive OR | `^` |
| Bitwise OR | `\|` |
| Range bounds | `..` `..=` |
| Comparison, membership | `==` `!=` `<` `<=` `>` `>=` `in` |
| Boolean AND | `&&` |
| Boolean OR | `\|\|` |

Arithmetic, bitwise and shift operators associate left. Comparisons, including membership, and ranges cannot chain. Write `a < b && b < c` to test two bounds or `(a < b) == expected` to compare a test result. Assignment is a statement. Operands, callees and arguments evaluate left to right. Boolean conjunction and disjunction short-circuit.

Named arguments MUST NOT repeat a parameter. Without a forwarding range,
they follow positional arguments in declaration order. With a range,
its overrides follow it immediately in declaration order. Positional
arguments can still supply the trailing positions, as in
`Row(1, ..pair, middle: value, 2)`. See [resolved frame calls](#resolved-frame-calls).

In `if test then a else b`, each arm is a full expression. Use
`(if test then a else b) + c` to add `c` to the selected value.
[Conditional evaluation](#vc-002)

A range `a..b` is half-open: it visits `a` through `b - 1`, or no elements if `b <= a`. Iteration MUST NOT wrap its index. A pair or larger tuple uses commas; `()` is unit and `(x)` is grouping. Array literals are homogeneous and require an inferred or explicit element contract. An uncontextualized empty array is an error.

## Values, domains and representation

Choose a value's type where the program receives or publishes it. A
nominal domain can specify a legal interval and its storage width.
A checked operation applies the type's bounds to its result, including
an intermediate result.

<a id="vc-001"></a>
### VC-001 - Meaning and representation

Surface MUST preserve three properties of a value independently. Its meaning
determines how operations interpret it. Its contract determines which values
are legal. Its representation determines how a specific interface stores or
transports it.

| Source form | What the declaration determines | What an invalid checked operation does |
| --- | --- | --- |
| [Nominal integer](#nominal-integer-domains), e.g. `domain Count = 0..=20` | A distinct type. An interval supplies bounds. A built-in integer also supplies a bit width. | A checked result outside the interval takes the refusal path. |
| [Fixed integer or range](#fixed-integers-and-ranges), e.g. `range<0,20,u16>` | An interval and a physical integer type. A native typed export uses the declared width and signedness. | A checked operation takes its refusal edge, preserving the destination. |
| [Packed lanes](#packed-integer-lanes), e.g. `lane.add(a,b,8)` | Eight unsigned fields inside a word. The operation specifies the policy for each field. | Lane operations are total. A separate byte access checks the extent of the view. |
| [Floating place](#floating-values-in-logical-frames), e.g. `f32` | The precision of each operation in a logical frame. Private ambient operations select a host floating-point policy. | Conversions specify their own checks. See the [Core floating-point interface](../../core/spec/SPEC.md#vc-013). |

<a id="prelude-and-library-types"></a>
#### Built-in values and library types

The [authored library reader](../../proofs/lean/ViveProofs/Libraries/Authored.lean) recognizes selected library instances. Use a [coverage report](../../core/design/checked-declarations.md#check-proof-coverage) to identify the operation, evidence and assumptions for a concrete procedure. The collection models require the indicated storage invariant and allocator policy.

`bool` has two values, `true` and `false`. A `bytes` view lets a
procedure read octets. A `mutbytes` view also permits edits. Byte
equality compares length and contents. Use
[UTF-8 operations](../../core/std/coverage/TEXT.md) when the input must
represent valid text. Validation preserves the original byte sequence.

Import [`Option`](../../core/std/option.vive) from `std.option` to
represent presence with `Some` and absence with `None`. Import
[`Result`](../../core/std/result.vive) from `std.result` to carry an
`Ok` value or an `Err` value. A procedure can successfully return
either case of `Result<T,E>`. Its [refusal exit](#vc-003) is separate.

An array literal initializes a fixed inline array `T[N]`. A shared
slice `T[]` borrows its elements. For a growable collection, import
[`std.vector`](../../core/std/vector.vive). Its `init<T>` call can
refuse an allocation. See [array and slice access](#vc-007) and
[CPU support](../../docs/spec/CPU.md).

#### Built-in value types

`word` spans 0 through 2⁶⁴ − 1. For widths `w` of 8, 16, 32 and 64
bits, `u8` through `u64` span 0 through 2ʷ − 1. Their signed
counterparts `i8` through `i64` span −2ʷ⁻¹ through 2ʷ⁻¹ − 1.
`word` and `u64` have distinct types. To subtract two `u8`
values and retain a negative result, write
[`i16(a) - i16(b)`](examples/value-widths.vive).

Built-in integer names are lowercase. In a module declaring
`domain Word = 0..=7`,
`Word(n)` checks that interval and `word(n)` selects the unsigned
64-bit type. A conversion resolves qualified and selected imports in the
same scope as a type annotation. A type declared in the file or
brought into scope reserves its name against competing procedures,
interfaces and local closures, even if one is private. A local
closure MUST also have a different name from each type parameter
of its enclosing procedure. An inline `dynamic` declaration names
both the interface and its receiver type. A fragment's private
bindings have separate names in each expansion. A `bytefields`
layout can share a procedure name.

#### Nominal integer domains

A `domain` gives an integer its own identity. Two domains with identical
bounds and storage are distinct types. Crossing a nominal boundary requires
an explicit conversion, even if every value fits. A `type` alias preserves
the identity of its target.
[Nominal integer calls](../../core/tests/integration/source_forms/logical_calls/domains.py)

#### Declaring a numeric domain

| Declaration | Legal values | Width for bit operations |
| --- | --- | --- |
| `domain Octet = u8` | 0 through 255 | 8 bits |
| `domain Level = 0..256` | 0 through 255 | None |
| `domain Rank = 1..=9` | 1 through 9 | None |
| `domain Missing = -1` | −1 | None |

A built-in integer after `=` supplies its width, signedness and bounds.
An interval includes its first endpoint. `..` excludes the second,
and `..=` includes it. A single value declares a singleton. Each endpoint
is an integer literal or a built-in limit such as `i16.min` or `word.max`.
A typed endpoint supplies its integer value. The literal MUST fit its
written type before the reader applies an outer minus. For instance,
`-word(7)` supplies −7 and `-i8(-128)` supplies 128. The same rule
applies to `range<-word(7),word(7),i16>`, including in a type argument
to `sizeof`.
The compiler computes the last included value exactly before checking the
interval. Empty intervals fail admission.

<a id="s-numeric-001"></a>

**S-NUMERIC-001 — Nonnegative domains.** An interval starting at or
above zero uses unsigned 64-bit storage. Its inclusive bounds MUST
satisfy 0 ≤ lo ≤ hi ≤ 2⁶⁴ − 1. For example, `domain NonZero = 1..=word.max`
excludes zero. The [tick example](examples/full-word-domain.vive) refuses
when adding one to the largest tick.

<a id="s-numeric-005"></a>

**S-NUMERIC-005 — Domains with negative values.** An interval starting
below zero uses signed 64-bit storage. Its inclusive bounds MUST satisfy
−2⁶³ ≤ lo ≤ hi ≤ 2⁶³ − 1. For example, `domain Below = i8.min..0` admits
−128 through −1. A domain containing both −1 and 2⁶³ fails admission.

```vive
pub domain Balance = -1000..=1000
pub fn adjust(value delta:Balance):Balance => value + delta
```

`adjust(-5, 3)` returns −2. `adjust(-1000, -1)` refuses. At a word
interface a signed value `x` travels as `x` modulo 2⁶⁴. Typed native
parameters use their declared storage. See [integer tool JSON](#s-tool-001)
for exact CLI values.

In an expression, `T.min` and `T.max` give the first and last legal
values of type `T`, including its type arguments. For a
[generic integer parameter](#s-infer-003), they use the caller’s
domain. `u8.max +% 1` yields 0 and
`word(u8.max) + 1` yields 256. A standalone match label or numeric
declaration uses the mathematical value of a known endpoint. An import can supply
the type, as in `clock.Tick.max`. A local place named `clock` takes
precedence at that path. If a local named `T` is introduced after
a read of `T.max`, that read still uses the type's upper bound.
Later reads select the local's `max` field.
[Endpoint and shadowing cases](../tests/component/test_integer_domains.py)

With `type Same<I> = I`, the endpoint `Same<u16>.max` supplies
`u16` to a generic call or a static binding. Reading `.bits` yields a word.
[Applied endpoint examples](../../core/tests/integration/source_forms/logical_calls/scalars.py)

#### Checking arithmetic and intermediate results

A stored value, argument or result MUST fit its type. A literal used directly
as an operand need only fit the underlying representation. For example,
`x * 2` in `domain Debt = -20..0` succeeds for −9 and gives −18,
although storing 2 in a `Debt` is invalid.

Under [checked arithmetic](#select-word-arithmetic-and-floating-precision),
each operation checks its mathematical result before the next operation
or conversion. In `(n + 1) - 1`, the addition refuses when `n` is at
its upper bound. A later multiplication by zero also preserves an earlier
refusal. An explicit conversion checks the completed operand against the
destination’s bounds. A negative value cannot convert to an unsigned type.

Binary arithmetic reads each operand once, left to right. An update such as
`balance -= price + fee` first reads `balance`, then computes `price + fee`
and subtracts the sum. It publishes the new balance on success.
[Place updates](#update-places-and-branch-on-a-condition)

The compiler can eliminate a check it proves redundant. It MUST preserve
the first observable failure and the applicable cleanup. For an unrestricted
integer of width `w`, `+%`, `-%` and `*%` keep the low `w` bits.
Signed integers interpret those bits in two’s complement. An interval
declaration has no bit width, even when its bounds cover a full word.
Convert to a type with a width before using wrapping arithmetic.

<a id="s-numeric-006"></a>

**S-NUMERIC-006 — Signed multiplication.** For `i64`, multiplying
−2⁶³ by 0 gives 0 and multiplying it by 1 gives −2⁶³. Checked
multiplication by −1 or −2 refuses, as does doubling 2⁶³ − 1.
Negating −2⁶³ also exceeds the signed maximum.
[Integer evaluation model](../../proofs/lean/ViveProofs/Arithmetic/Evaluation.lean)

#### Dividing integers and selecting the remainder

<a id="s-numeric-002"></a>
<a id="s-numeric-007"></a>

**S-NUMERIC-002 and S-NUMERIC-007 — Division and remainder.**
For nonzero `b`, `a / b` gives the quotient `q` rounded toward
zero. `a % b` gives `a − q·b`. A nonzero remainder has the sign
of the dividend. For example, dividing −7 by 3 gives −2 with
remainder −1. A reached division or remainder by zero refuses.

Only the selected result must fit. For `i64`, dividing −2⁶³ by −1
refuses, but the remainder is zero. In `domain Large = 2..=word.max`,
the lower bound determines which operation succeeds.

| Operands | Quotient (`/`) | Remainder (`%`) |
| --- | --- | --- |
| 2 and 3 | Refuses because 0 falls below 2 | 2 |
| 8 and 2 | 4 | Refuses because 0 falls below 2 |

#### Combining bits

<a id="s-numeric-003"></a>
<a id="s-numeric-008"></a>

**S-NUMERIC-003 and S-NUMERIC-008 — Bitwise operations.** `&`, `^`,
`|` and `~` require an unrestricted integer with a width. Both binary
operands evaluate even in `0 & rhs` or `-1 | rhs`. Boolean `&&` and
`||` short-circuit. [Precedence](#s-expr-001)

For a parameter `T:integer`, `x.bits` with `x:T` requires a width.
`T.from_bits(pattern)` and `~x` also require an unrestricted result.
The checker records these requirements on the generic declaration and
checks the caller's type. For example, `T.from_bits(255)` gives −1 at
`i8` and 255 at `u16`.

For unsigned width `w`, `~x` gives 2ʷ − 1 − `x`. For signed values
it gives −1 − `x`. Complementing zero in `domain Octet = u8`
gives 255. For `domain Level = 0..256`, write `Level(~u8(x))`
to complement eight bits and check the result against the interval.

#### Shifting by a checked count

<a id="s-numeric-004"></a>
<a id="s-numeric-009"></a>

**S-NUMERIC-004 and S-NUMERIC-009 — Checked shifts.** The data
determines the result type and width. The count has its own integer
type, which can be a separate parameter as in
`fn shift<T:integer,K:integer>(x:T, k:K):T => x >> k`.
Checked shifts require 0 ≤ count < width, even when the data
is zero. `x << k` multiplies by 2ᵏ and checks that the result fits.
`x >> k` divides by 2ᵏ and rounds down. In `i64`, shifting −7
right by 1 gives −4, while dividing it by 2 gives −3.

With `x:u8`, `x >> 8` refuses. Convert the data first with
`word(x) >> 8` to use a 64-bit width. At signed width 64, `-1 << 63`
gives −2⁶³, while `1 << 63` exceeds the signed maximum.

`<<%` and `>>%` require unrestricted integer data. They reduce the
count modulo the data width. Left shift discards high bits. Right shift
fills with zero bits for unsigned data and with the sign bit for signed
data. At width 64, `4 <<% 66` gives 16. At signed width 8, shifting
−128 right by 9 with `>>%` gives −64.

#### Carrying signed values through records, outcomes and loops

<a id="s-numeric-010"></a>
<a id="s-numeric-011"></a>
<a id="s-numeric-012"></a>
<a id="s-numeric-013"></a>

**S-NUMERIC-010 through S-NUMERIC-013 — Signed fields and loop bodies.**
Signedness follows each declared scalar through calls and updates.

| Rule | Where the check applies |
| --- | --- |
| S-NUMERIC-010 | Each record field retains its type. A signed field can share a record with an unsigned field spanning the full word. |
| S-NUMERIC-011 | An outcome tag selects the active payload. An inactive field does not need a value in its domain. |
| S-NUMERIC-012 | A count loop can compute with signed values. Convert the index explicitly when crossing a nominal boundary. |
| S-NUMERIC-013 | A loop can carry copyable records and outcomes. Each reached intermediate and active field keeps its own bounds. |

In the [triangle example](examples/sum.vive), `Count` bounds the input
and `Total` the accumulated sum. `Total(i)` converts the index.
[Signed arithmetic with borrowed bytes](../../core/tests/integration/packages/framed_files.py)

#### Evidence for signed arithmetic

The receipts below report finite observations through the CLI, Reference
interpreter, pointer interface and generated value interface at the listed
revisions. Their prebuilt Core executables have unknown build provenance.
The cases record independent expectations, the refusal files describe
rejected inputs, and the adoption records explain historical changes to
expected diagnostics.

| Operation | Tested revision and receipt | Independent fixtures |
| --- | --- | --- |
| Signed scalar | [`fdb4f5184`](../tests/numeric/signed/QUALIFICATION.json) | [20 histories](../tests/numeric/signed/CASES.json), [refusals](../tests/numeric/signed/NEGATIVES.json), [adoption](../tests/numeric/signed/ADOPTION.json) |
| Multiplication | [`22abcb041`](../tests/numeric/signed/product/QUALIFICATION.json) | [11 histories](../tests/numeric/signed/product/CASES.json), [refusals](../tests/numeric/signed/product/NEGATIVES.json), [adoption](../tests/numeric/signed/product/ADOPTION.json) |
| Division and remainder | [`7c13df9ed`](../tests/numeric/signed/divmod/QUALIFICATION.json) | [15 histories](../tests/numeric/signed/divmod/CASES.json), [refusals](../tests/numeric/signed/divmod/NEGATIVES.json), [adoption](../tests/numeric/signed/divmod/ADOPTION.json) |
| Bitwise operations | [`5c16646d0`](../tests/numeric/signed/bits/QUALIFICATION.json) | [10 histories](../tests/numeric/signed/bits/CASES.json), [refusals](../tests/numeric/signed/bits/NEGATIVES.json) |
| Shifts | [`540de79c5`](../tests/numeric/signed/shifts/QUALIFICATION.json) | [14 histories](../tests/numeric/signed/shifts/CASES.json), [refusals](../tests/numeric/signed/shifts/NEGATIVES.json), [adoption](../tests/numeric/signed/shifts/ADOPTION.json) |

#### Fixed integers and ranges

`i8`, `i16`, `i32` and `i64` are signed integers. Their unsigned
counterparts are `u8`, `u16`, `u32` and `u64`. The octet type is `u8`.
`word` has its own type identity. A `range<low,high>` uses the narrowest
integer type containing both inclusive endpoints, signed when
`low` is negative. Specify a third argument to select the representation.
The checker rejects empty intervals and intervals that exceed the chosen
type. Type identity includes both the interval and its representation.
The full interval of a fixed integer denotes that integer type.

[Nominal integer domains](#nominal-integer-domains) preserve a distinct type name.

When no typed input fixes a generic integer result, Vive takes its type
from the other integer operand, then the destination. Given
`fn id<T>(n:T):T => n` and `x:u8`,
`x +% id(1)` wraps at eight bits. `x + id(u16(1))` uses sixteen
bits. Use `id<word>(1)` to request word arithmetic. The same rule
applies to comparisons, complements, selections and nested arithmetic.
A shift count has its own type.

A transparent parameter alias leaves this inference open. For
`type Same<T> = T` and
`fn add<T:integer>(a b:Same<T>):Same<T> => a +% b`,
`add(x,add(1,255))` returns `x` because the inner sum wraps
at eight bits. An explicit `add<word>(1,255)` instead gives the
outer call a word operand. [Native and source cases](../../core/tests/integration/source_forms/logical_calls/constructors.py)

Without a destination or a typed peer, a negative integer literal
infers `i64`. Both `low := i64.min` and `step := -2` bind signed
integers. Two integer literal expressions that include a negative
value compare as `i64`. Both `-1 < 0` and `~0 == (-2 + 1)` hold
even in wrapping arithmetic. The integer
`-0` has the same domain as `0`. [Native and source cases](../../core/tests/integration/source_forms/logical_calls/scalars.py)

```vive
type Score = range<-40,100>
type WideScore = range<-40,100,i32>

pub fn update(x delta:Score):WideScore => x + delta
```

`Score` fits in an `i8`. With inputs `90` and `10`, the intermediate
`100` fits and the conversion publishes it in an `i32`. With `90` and
`11`, the addition refuses before conversion because `101` exceeds the
upper bound. The generated C entry checks its restricted arguments and
publishes the result only on success.
[Source](../../core/tests/integration/integers/kernels.vive) ·
[Integer operations and examples](../../core/tests/integration/integers/README.md)

An integer read, arithmetic result or conversion can fill a known
integer destination of the same type. An implicit widening preserves
signedness, admits the entire source interval and cannot reduce the
storage width. At least one of the interval and width must grow.
In particular, converting between `word` and `u64` requires an explicit
conversion. These rules cover arguments, constructor fields, results,
word indices and integer byte stores. A frame call widens
the input read at its argument position. A byte store still checks
whether the value fits its layout.
Arithmetic and any explicit conversion
finish in their own domains before the value widens. For a byte `i`,
`row[i + 1]` therefore refuses at 255 even if the row has 257 elements.
`row[i +% 1]` reads element zero instead. A fresh inferred variable keeps
the type of its initializer. An edit, transfer or loan retains its
original type. For a conversion that can refuse, write `T(x)` or
`.(x)` at the operand whose destination type supplies `T`.

In `x = T(f())`, the conversion supplies a missing result type to a
generic call. The assignment writes `x` only after the call and conversion
succeed. This rule also covers `word` and identity conversions. Edits
performed by `f` remain visible. To bind a fresh result promised on both
exits of `f`, use the direct assignment `x = f()`.
[Integer example](../../core/tests/integration/integers/README.md)

A storage subscript accepts a signed integer. A negative completed
coordinate takes the existing refusal path before accessing storage.
For `i:i8`, `row[i + 1]` evaluates the addition at eight bits, including
its checked or wrapping policy. If `i` is −1, the resulting coordinate
is zero. Reads, writes and loans evaluate each coordinate once and
preserve effects completed before refusal.

When an expression calls a logical or physical procedure, its consumer
can widen an integer result if the resolved signature returns exactly
one result on success. That result must be fresh and absent on refusal.
Under the same conditions, a Boolean can supply any structural integer
that admits zero and one, including `word` and its aliases. False yields
zero and true yields one. The call resolves its type arguments and
bindings, then finishes before the consumer converts the result.
On refusal, the consumer leaves its destination
untouched and prior edits remain visible. Returned inputs, results shared
by both exits, multiple success results and complete `invoke` calls keep
their declared storage types.
[Call examples](../../core/tests/integration/source_forms/logical_calls/arguments.py)

When two typed integer operands have different types, comparisons,
`+`, `-`, `*`, `/`, `%`, `+%`, `-%`, `*%`, `&`, `|` and `^` can use
one operand’s type if the other widens to it. For equal bounds
and signedness, choose the wider representation. Wrapping
and bitwise operations still require an unrestricted result. An integer
literal, a code member used as a literal, a shift count or the assignment
destination MUST NOT widen a typed operand. An arithmetic expression with
only literal data takes the type of its peer or, without a typed peer,
the destination. A shift count has its own type. For `x:u8`,
`(255 +% 1) + x` yields `x`, even into a word. In `step := 1 << x`,
the data defaults to a word, so a count of 8 yields 256.
A Boolean operand takes the type of a structural integer peer that
admits both 0 and 1. With only literal integer data and a Boolean,
the declared integer destination supplies the width. For a `u8` result
and `on:bool`, both `(255 +% 1) +% on` and `on +% (255 +% 1)`
wrap the inner sum to zero. A typed integer peer supplies its own width.
With `on` true, `(255 +% on) +% u8(1)` yields 1. Storing
`n := 255 +% on` first fixes `n` at `word`, so `n +% u8(1)` yields 257.
For `x:u8` equal to 255 and `on:bool` true,
`x +% on` yields 0 and `x +% word(on)` yields 256. A literal, a
comparison, a call result and a shared Boolean supply the same value.
With `n:u8` and `x:word`, `sum := 255 +% (n == .(x))` converts `x`
to a byte for the comparison. The sum is a word equal to 255 or 256.
In `==`, `!=`, `<`, `<=`, `>` and `>=`, an operand can supply
the scalar type of a generic result whose inputs leave it open.
For `fn pick<T>(x:u8):T` and `p:bool`, both `p != pick(x)`
and `pick(x) != p` select `pick<bool>`, even through a shared
Boolean. Ordering uses `false < true`. The peer's usual numeric
default also applies, so `7 == pick(x)` selects `pick<word>`.
This default cannot supply a missing conversion width. A worker
whose inputs fix its type keeps that type in either order.
Bitwise `^`, `&` and `|` use the same integer width rules, even for two
Booleans. With `p q:bool`, `p ^ q` defaults to `word`. A typed integer
peer or receiver can set another width. In `fee(p ^ q)` this selects
the `word` worker of `fee<T>(v:T)`. Write `fee(p != q)` to select the
`bool` worker. Inequality evaluates both operands once in written order,
including reads through loans. For three predicates, `(p ^ q ^ r) != 0`
is true if an odd number are true.
`v := (if p then true else 255 +% 1) ^ p` gives the word 0 or 256.
In `v:u8 := (if p then true else .(n)) ^ p`, the destination gives
the conversion and the XOR their width. A true `p` gives 0 without
converting `n`. Otherwise `n` must fit in a byte. With no other numeric
context, `max(p, false)` has type `word`, even as an argument to a
generic function.
[A Boolean field or indexed element](../../core/tests/integration/source_forms/logical_calls/native_values.py)
also takes its peer’s width on either side of the operator.
Use `T(on)` for a nominal domain, a generic integer parameter or a
range that excludes either Boolean value. This also applies to a
Boolean literal. With `type Positive = range<1,127,i8>`, write
`Positive(true)` or `1`. A signed literal expression still supplies
a signed width in `word((-1 + 2) + on)` before conversion to a word.
Interval membership resolves its subject and bounds together before
the result takes an integer width. In `u8(255) +% (-1 in -2..=1)`,
the interval uses signed values and the sum wraps to zero.
With a Boolean field `rows[i].tag`, the lower bound in
`u8(0) in (if q then rows[i].tag else 255 +% 1)..=u8(7)`
uses eight bits. When `q` is false, the sum wraps to zero.
Changing `+%` to `+` makes that branch fail.
A conversion or procedure call supplies its resolved result type even
when its argument is a literal. At `v:u8` equal to 255, `1 +% v`
wraps to 0 and `word(1) +% v` widens `v` and yields 256.
For example, compare a byte `b:u8` with `n:i16` by writing `i16(b) < n`.
To compare it with `k:i8`, use `i16(b) < i16(k)`. Transparent integer aliases follow
the same rule. If the destination is a full integer type that
represents every possible source value, the conversion is total.
This holds for both implicit promotion and an explicit conversion,
including one into an occupied result slot. An explicit conversion
first evaluates its operand in the operand's own arithmetic domain.
If source and destination denote the same integer type, even a
restricted range, the conversion is a copy.
[Examples](../../core/tests/integration/integers/kernels.vive)

For a place whose integer domain is nonnegative, equality and
order against a literal in the same domain can compare word
encodings directly. This preserves the interpretation of each
operand and leaves the domain of arithmetic unchanged.
[Proof](../../proofs/lean/ViveProofs/Arithmetic/Widening.lean)

A comparison, membership test, logical negation, `&&`, or `||` can
produce `0` or `1` directly in a known integer destination whose
domain contains both values. An explicit integer conversion of the
same expression introduces no refusal edge when both values fit.
If the domain excludes either value, the explicit conversion still
checks the result. Operand evaluation retains its own types, effects,
short-circuit rules and possible failures.
[Pinned-page example](../../core/tests/integration/allocators/pins.vive)

In a logical function, `T.inf` is positive infinity and `T.nan` is a positive
quiet NaN for `f32`, `f64`, a `float` parameter or a transparent alias.
Both keep the type arguments of `T`.
For a parameter, specialization selects the precision of both the typed
value and its encoding. Use `-T.inf` for negative infinity.
`f32.nan.bits` is `0x7fc00000` and `f64.nan.bits` is
`0x7ff8000000000000`. Use `T.inf.bits` and `T.nan.bits` in word expressions.
For an instruction operand, use a concrete type or first bind the
encoding to a word. As with integer endpoints,
a local place named `T` takes precedence for field access. Use `T.from_bits`
for a particular payload or a signaling NaN.

In a logical procedure, `f32.from_bits(raw)` and `f64.from_bits(raw)`
interpret an unsigned word as an IEEE encoding. The binary32 form refuses
above `0xffffffff`. The binary64 form accepts every word. Reading `x.bits`
returns the encoding, including its sign and NaN payload. The pair uses
`fp.from_bits` and `fp.bits` without evaluating floating-point arithmetic.

An unrestricted fixed-width integer type has the same `T.from_bits(raw)`
spelling. It takes the low bits at the destination width through `int.bits`.
A typed integer source must have a width. A shared input reads the
referent at its own width and preserves the loan. To import bits from an interval
domain, first convert the value to a fixed-width integer.
For example, `i8.from_bits(511)` is −1. Its `.bits` projection extends the
signed value to a 64-bit word, giving `0xffffffffffffffff`. Unsigned values
zero-extend. The checked integer conversion `T(x)` requires the value to
fit. Transparent type aliases select the same representation. Declared
callables, value receivers and record fields named `bits` retain ordinary lookup.
[Native bit transfers](../../core/tests/integration/source_forms/logical_calls/scalars.py)

In a logical `fn` or physical `proc`, `word(x)` converts to an unsigned
64-bit word. A transparent alias of `word` selects the same conversion.
`Word(x)` requires a declaration named `Word`. For example, if
`Word` is a record, the call constructs that record.
In `word(read_id(..))`, a fixed-width result is evaluated in its own
type. After success, the checked cast publishes the unsigned word if the
value fits. Refusal of the call or cast leaves the outer destination
unchanged. A call returning a word directly keeps its declared publication
on either exit. [Conversion cases](../../core/tests/integration/source_forms/frame_places.py)

A narrower integer destination cannot replace the domain of an explicit
`word` conversion. For `n:i16`, `x:i32 := n` preserves negative values
and `x := i32(word(n))` refuses them. `x:i32 := word(n)` is invalid.
[Signed conversion example](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A typed literal must fit, even under `[wrapping]`. In a word expression,
`-1` is outside the unsigned domain. Write `-word(1)` to negate a word
under the procedure’s arithmetic policy, or `word.from_bits(-1)` for
the signed literal’s 64-bit encoding. The integer literal `-0` denotes zero.
Checked arithmetic, shifts and casts preserve
the destination on refusal, including a zero divisor, an unrepresentable
result or an invalid shift count. Signed quotient truncates toward zero.
Signed right shift extends the sign bit. Comparisons respect the operands'
signedness. Wrapping arithmetic, masked shifts and bitwise operations
require the full integer domain. Logical procedures accept a count of
any integer type. A nonnegative count literal may use the full word
range. With data of width `w`, `<<` and `>>` require
`0 ≤ count < w`, and `<<%` and `>>%` use the count modulo `w`.
For word data `w = 64`. For example, if `x:i8` is −128 and `k:word`
is 9, `x >>% k` is −64 and `x >> k` refuses.

Prefix `~x` evaluates `x` once and flips every bit of its integer type
before any conversion to the destination. For a `u8` equal to 1,
`word(~x)` is 254. For a signed integer, `~x` is `-1 - x`.
The width of `~0` comes from its context. In `x ^ ~0` for a `u8`,
the mask is 255. In an unconstrained word expression it is 2⁶⁴ − 1.
For `pick<T>(k:u8):T`, the choice `if p then pick(.(n)) else false`
selects `pick<bool>`. The byte type of `k` does not give `T` an integer
width. To flip eight bits, write `~u8(if p then pick(.(n)) else false)`.
A loan of that choice also needs an integer conversion before `~`.
With `hold<T>(x:&T):&T@x`, the same Boolean worker is selected by
`u8(if p then hold(pick(.(n))) else false)`.
If a worker borrows that result from `Row<T, U>`, a known tag type
`U` still leaves `T` open to inference from the choice.
In `u8(~(id(choice) ^ 1))`, the identity call supplies 0 or 1
to the XOR. Both integer operations use eight bits.
In `u8(~(choice <<% word(9)))`, the shift also uses eight bits.
The independent word count wraps to 1.
A field or array element can supply the Boolean. For
`record Box<T> items:T[1] derive copy forget`,
`v:u8 := ~(Box([choice]).items[0] <<% word(9))` also uses eight bits.
To complement a restricted value, convert it to a full integer type first.
With `x:u8`, `(&x) ^ (if k < 8 then .(n) else k == 8)` uses eight-bit XOR.
The read of `x` supplies the width to the choice in either operand order.
[Evaluation and promotion](../../core/tests/integration/source_forms/logical_calls/scalars.py)

In a logical body, `T.bit_width` is the width in bits of the declared
integer or floating representation. A restricted integer range keeps
the width of its carrier, even when the allowed values fit fewer bits.
For width `w`, `T.bit_mask` is the word with the low `w` bits set.
`T.msb_mask` has only bit `w - 1` set.
For integers, `T.min.bits` and `T.max.bits` give the respective
endpoints as full words, with sign extension for negative values.
For integers, `T.is_signed` is 1 if that carrier is signed and 0
otherwise. A range of nonnegative values stored as `i16` is signed.
`word.from_bits(-1)` gives `word.max`. `i8.min.high` reads the
upper four bits of −128 and gives 8. `i8.min.bits.high` reads
the upper half of the sign-extended word and gives `0xffffffff`.

Numeric layout queries produce words. For example, `u8.max + u8.bit_width`
gives 263. For a floating type `F`, these are the values.

| Type | `F.bit_width` | `F.fraction_bits` | `F.exponent_bits` | `F.exponent_bias` |
|---|---:|---:|---:|---:|
| `f32` | 32 | 23 | 8 | 127 |
| `f64` | 64 | 52 | 11 | 1023 |

These properties resolve through transparent aliases, declaration-family
arguments and numeric type parameters. For `T:integer` and `F:float`,
the checker computes the word-valued properties at specialization.
For example, `F.exponent_bias << F.fraction_bits` encodes 1 in either
floating format. A nominal interval has signedness but no bit width
or mask. A local place with the same root name keeps its field access.

#### Select bits of a scalar

In a logical function, `x.bits[start,width]` returns a word. Bit zero
is the least significant bit. Write `x.bits[start]` for one bit or
`x.bits[..width]` for the low bits. Two literal endpoints also fix
the width. For example, `x.bits[4..=7]` reads the four bits starting
at bit 4. Use an integer literal, a static integer binding or one of
the type properties `bit_width`, `fraction_bits` or `exponent_bits`
for the width. It must be from 0 through 64. Specialization determines the
width in `x.bits[F.fraction_bits,F.exponent_bits]` for `F:float`.
A value field with one of these names does not supply a static width.

A scalar with a representation of width `w` also supports
`x.msb`, `x.low`, and `x.high`. For an integer or floating parameter,
specialization supplies `w`. These projections select bit `w - 1`, the low
`w / 2` bits, and the high `w / 2` bits, respectively. Each result
is a word. The width comes from the checked receiver type, including
an indexed element or the result of a call. A record with these names reads
its declared field. In a signed integer, the selected bits belong
to the original stored value, before sign extension. In a float,
`x.msb` is the sign bit, including on zero and NaN.

Each selector can read through a shared reference. For `x:&i8`,
`x.msb` selects bit 7 and `x.bits` sign-extends the byte to a word.
The receiver is read once before the start. For a word, `x.bits`
is the value of `x`. An integer with a width or a float supplies its
`.bits` representation, including sign extension for negative integers.
A call supplies the representation of its actual result type. Even a
literal or a full window produces a word. Thus `u8(255) +% 1.bits`
gives 256. Use `u8(x.bits)` to check the value or `u8.from_bits(x.bits)`
to keep its low byte.

The start is an integer shift count. A checked shift refuses a start
below 0 or above 63. Wrapping arithmetic reduces the start modulo 64.
After shifting right, the result keeps the low `width` bits. Positions
past bit 63 contribute zero. For example, `i8.from_bits(255).bits[60,8]`
is 15. Width 64 keeps the whole shifted word. Width 0 returns zero
after the same operand evaluations and shift check. In a complete frame,
a scalar selector supplies a word value. A sequence field named `bits`
keeps its ordinary indexing and window rules.
[Native and source checks](../../core/tests/integration/source_forms/logical_calls/scalars.py)

#### Packed integer lanes

Write `lane.OP(a,b,k)` or `lane.OP(a,k)` with static width `k` of 8,
16 or 32 bits. Lane zero occupies the least significant bits of the word.
The operands and result use the full unsigned word. If the program imports a module called `lane`, ordinary name
resolution applies.

Each lane computes independently. For example, adding `1` to the low
byte of `0x01ff` with `lane.add(a,b,8)` yields `0x0100`. The low byte
wraps to zero and the next byte keeps the value one. Saturating operations
clamp each field. `avg` and `avg_up` use the exact sum and round the mean
down and up respectively. Logical shifts reduce the count modulo `k`.
Widening and packing take the narrower width. Reductions include all
product bits and wrap at 64 bits. Lane operations are total and have
no memory effects. [Packed operation table](../../core/std/packed-words.md)

#### Packed fields in byte views

In `data.u32be[i]`, `i` counts complete four-byte fields.
Write `data.u32be[@at]` to start at byte offset `at`.

<!-- vive:check -->
```vive
pub domain Count = 0..=255

pub fn read(data:bytes, at:word):Count
  return Count(data.u32be[@at])
```

Given the octets `99 0 0 0 7`, `read` at byte offset 1 returns 7.
Offset 2 leaves too few bytes. At offset 0 the field fits, but its
value exceeds 255. Both calls refuse.
[Packed layouts and windows](#read-and-write-packed-fields)

<a id="ordinary-scalar-view-libraries"></a>
#### Scalar and view libraries

Import these modules explicitly. They compose ordinary checked source
operations and require no additional Core instruction or native grant.

- [std.be](../../core/std/be.vive) and [std.le](../../core/std/le.vive)
  share a nominal `Width` of 1 through 8 bytes. `read(input, width)`
  returns an unsigned word or refuses a short view.
  `write(output, width, value)` checks the length first, then the value.
  It refuses with `Short` or `Overflow` and leaves the bytes unchanged.
  Success writes exactly the selected width, including zero padding, and
  returns that width. Supply a subview for an offset.
- [std.words](../../core/std/words.vive) accepts an unsorted readonly
  `span`. `total(input)` refuses on unsigned overflow.
  `count(input, key)` counts matching values. Both return zero on empty
  input. `find(input, key)` returns `Some(index)` for the first match
  relative to the view, or `None`. A subspan argument such as
  `words.total(input[first..last])` requires `first <= last <= input.len`.
  Equal endpoints select an empty span. See [sorted search](#s-library-044)
  and the [scalar client](../../core/std/tests/scalars/lib.vive).
- Compare values of the same integer domain directly with `min`, `max`,
  `==`, `<` or inclusive membership in `low..=high`.

#### Floating values in logical frames

An expression on `f32` or `f64` uses the declared precision. Core
also exposes the underlying `fp.*` operations.
[Core storage types](../../core/spec/SPEC.md#vc-007) ·
[Core floating-point interface](../../core/spec/SPEC.md#vc-013)

A private ambient operation can use the native caller's rounding mode,
sticky flags or contraction settings. Declare it in the module and grant
that module when exporting the native entry. For example,
`ambient fn dot = f32.expr x0*x1 + x2*x3` takes four binary32 inputs.
Call it with `invoke dot a b c d result ?`. Logical headers use the Core
`Source.Ambient` parser and can also use a checked call such as
`x = add(x,y)` after declaring the operation. The caller must satisfy
the usual input occupancy, origin and grant requirements.

| Operation | Inputs and results |
| --- | --- |
| `ambient fn phase = f32.native_expr [cos(x0), sin(x0)]` | `invoke phase angle cosine sine ?` publishes both results on success. A predicate returns a word and can share a result list with a float, as in `[x0 < x1, x0*x1]`. |
| `from_i32(xN)`, `from_u32(xN)`, `from_i64(xN)`, `from_u64(xN)`, `from_f32(xN)`, `from_f64(xN)` | Each consecutive index has one source kind. Integer arguments travel as words. The worker checks 32-bit inputs before conversion, including canonical sign extension for signed values. The exponent for native `ldexp` and `scalbn` uses this signed 32-bit representation. |
| `ambient fn widen = f32.from_f16_bits` and `ambient fn narrow = f32.to_f16_bits` | Convert between an unsigned IEEE binary16 encoding carried in a word and an `f32`. The `native_from_f16_bits` and `native_to_f16_bits` forms select the driver's ordinary floating policy. |
| `ambient_f32_trunc_u32`, `ambient_f64_trunc_u32`, `ambient_f32_trunc_u64`, `ambient_f64_trunc_u64` | Return an unsigned word when the integer part fits the selected width. Refusal occurs before native conversion, preserving the flags and leaving the result vacant. |

A decimal integer such as `2` in `f64.native_expr x0 * 2` rounds once
at the declared precision. Use `bits(n)` for an exact encoding. Only
its argument may use a hexadecimal or binary integer. Ambient formulas
also support conditional selection and admitted native math names. `call_expr` and `native_expr` select a
private scalar calling policy. `region_expr` uses a native loop when
its geometry passes preflight and falls back to the original worker
otherwise. A single comparison such as `ambient fn below = f32.region_expr x0 < x1`
can supply a word in the data pass, 1 for true and 0 for false. If a
preflight decision depends on that word, the planner selects the ordinary
worker. See [native loop arithmetic](../../core/spec/SPEC.md#native-loop-arithmetic)
for eligible operands and floating-point status. Mixed helper parameters
preserve the public word ABI.
Generated includes restore the enclosing compiler's floating settings.
Reserved math C symbols preclude conflicting foreign exports. The
conditional RISC-V control adapter has its own RV64D qualification.
See the [Core floating reference](../../core/spec/SPEC.md) for target
requirements and failure behavior, the [host rule](#vc-013) for the
native region, and the [local integration receipt](../../docs/research/results/native-expression-integration-linux-20261117.json)
for the scope of the native checks.

## Bindings, expressions and control flow

<a id="vc-002"></a>
### VC-002 - Evaluation and control

#### Return one expression

Write `=> expression` on the header to return one value. It has the same
evaluation order, effects and ownership obligations as an indented
`return expression`. The selected arm of a returned `match` supplies
the result. A private expression can [supply its own type](#s-infer-004).
A public header declares the type directly or through shared defaults.
An effect annotation precedes either body. The marker `=` keeps its meaning
for [Core provider bindings](#s-library-001). [Example](examples/concise.vive) · [Body grammar and source positions](../../proofs/lean/ViveProofs/Parser/Layout/Origin.lean)

`if test then a else b` evaluates the `bool` test once. Both arms
must type-check and satisfy their ownership and effect contracts.
Only the selected arm runs. A condition, comparison or arithmetic operand
reads the chosen scalar even when both arms supply shared loans.
The [read precedes a later operand’s edit](../../core/tests/integration/source_forms/logical_calls/native_values.py).
Widening follows the same rules as for a choice between the values.
A scalar assignment can read its destination through an immediate
`&name` before writing it. Another live loan of that place still prevents the write.
A receiver that requires a loan still needs compatible types and origins.
An enclosing type or a typed arm can
determine the result type. In `n + (if flag then 1 else 2)` the
literals take the type of `n`.

If a [byte read](#s-library-018) must produce a nominal `Count`, write
`Count(input[i])`. In `if ready then Count(input[i]) else 0` both the
bounds check and the conversion run only when `ready` is true.

#### Binding a value and updating a place

A local binding `name := expression` evaluates the initializer
before introducing the name. Add `: Type` to supply a missing type
context. A name can be declared once in a scope. A nested scope may
shadow it, and resolution follows lexical scope. If the declarations
conflict, diagnostics SHOULD identify both. Assignment with `=`
requires an existing writable place and preserves its type, ownership
and dependencies. The [frame procedure](#physical-frame-procedures)
form has separate rules for introducing named places.

Bindings, assignments, calls and returns duplicate a value only when
its copy contract permits duplication. An ownership transfer moves the
value and its duty to finalize it. Before overwriting a live owning
place, move its previous value or use an admitted disposal operation.
[Ownership and finalization](#vc-004)

Operands and arguments evaluate left to right. Boolean `&&` and `||`
short-circuit. Conditions in `if` and `while` require `bool`.
For operator grouping and named arguments, see [precedence](#s-expr-001).

#### Control transfers and live values

When an `if`, `while`, `where` or `until` test is the literal `true`
or `false`, only the selected edge contributes to the live places.
For example, every success in this loop returns a word.

<!-- vive:check -->
```vive
pub fn gcd(val a b:word):word
  while true
    if b == 0 return a
    a b = b, a % b
```

Replacing `return a` with `break` would leave the result vacant at
the end of the function.

At a loop header the checker knows which places are live and what they
depend on. Every edge returning to the header must restore those facts.
A `break`, `continue`, return or propagated error must account for every
duty it carries out of the body.

`return` exits the nearest function or spawned body. A bare `return`
publishes the declared success places, which must already hold values.
`fail` publishes the refusal places. Both exits preserve earlier
visible edits. An enclosing block or task scope still applies its
cleanup or join policy. A child’s `break` and `continue` can only
target a loop inside that child.

<!-- vive:check -->
```vive
pub fn accept(ready:bool, n:word) -> accepted:word ! retry:word
  if !ready fail n
  accepted = n
  return
```

For `accept(true, 7)` the caller receives `accepted` with value 7.
For `accept(false, 7)` it receives `retry` with value 7.
[Bind either exit](#vc-003)

#### Counted loops

<a id="s-iter-001"></a>
<a id="s-iter-002"></a>
<a id="s-iter-003"></a>
<a id="s-iter-004"></a>
<a id="s-iter-005"></a>
**S-ITER-001 through S-ITER-005 — Serial count iteration.**
`for i in first..limit` captures both bounds once, from left to right.
Omit `first` to start at zero. `..` excludes the last bound and
`..=` includes it. Reversed bounds visit no indices. Modifying a
source of the bounds or the visible index leaves the sequence intact.

```vive
pub domain Count = 0..=4
pub domain Total = 0..=6

pub fn sum_before(n:Count):Total
  total:Total := 0
  for i in ..word(n)
    total += Total(i)
  return total
```

In this [count example](examples/count-iteration.vive), `Count`
includes 4. At that input, the loop visits 0, 1, 2 and 3 and returns
6. At zero, it skips the body and returns 0. Each addition must
fit `Total`.

Fallthrough and `continue` advance the private cursor. On the last
included index of a closed interval, both leave the loop without
incrementing, even at `word.max`. A `break` exits the innermost
loop, and a `return` exits the procedure. The checker tracks
ownership at each backedge and exit.
[Traversal and index cases](../../core/tests/integration/source_forms/logical_calls/traversal.py) ·
[Earlier iteration rules and evidence](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md#s-iter-002)

#### Linked and recursive procedures

Surface supplies Core with each procedure's input, success and refusal
contexts. Core checks the linked graph, including explicit slot bindings
and private by-value words. A source module uses its declared package
or file entry contracts. A Core procedure imported from a file can
use a Surface body and retain its physical frame and linker name.
[File-authored procedures](../../core/spec/SPEC.md#file-authored-procedures)

Recursive calls obey the same exit masks, read-only permissions, loans and inherited effects as other calls. Each [input declaration](#s-infer-001) must resolve in its lexical scope. A recursive group can share a signature or default type. Admission permits recursion without a termination guarantee. [Recursive example](../../core/spec/examples/private-recursion.vive) · [Core control](../../core/spec/SPEC.md#vc-002)

A callee’s private `val` copy is local to that invocation. Core may
certify repeated or literal scalar inputs to an immutable host-read
helper when the helper writes only its destination. The check preserves
source snapshots, domain and `bool` checks, and the declared
scalar and borrowed-byte host signatures.
[Core preservation boundary](../../core/spec/SPEC.md#vc-002) ·
[Focused controls](../../core/bench/scalar-inputs/host-reads/README.md)

## Functions, outcomes and failure

<a id="vc-003"></a>
### VC-003 - Every outcome has a contract

A function can complete on either ordinary exit. Its contract names the places and values the caller receives on that path. A stored variant can itself be one such value.

| Event | What the caller observes |
| --- | --- |
| Success | The caller receives the success results. A returned variant can carry any of its declared alternatives, including one called `Err`. |
| Refusal | The caller receives the refusal results and any visible edits. An ordinary expression passes refusal to the active handler or the caller's refusal exit. |
| Fault | The machine unwinds the active frames. An ordinary refusal handler does not intercept a fault. [Fault cleanup](../../core/spec/SPEC.md#disposal-and-fault-cleanup) |

#### Bind the two exits of a call

`match try f(inputs)` evaluates one call. Supply its live inputs in the usual modes. Write one `ok` arm and one `err` arm in either order. Within each arm, bind the results in the order declared on that exit, including any returned taken inputs. The bindings are local to the arm. Use `..` to fill named roles and `_` to drop a result if its type permits disposal. An empty exit uses the bare tag. In `match try(x)` and `match parallel(x)`, the parenthesized argument belongs to a procedure named `try` or `parallel`. The match selects on its returned value.

For `fn classify(take job:Job, reject:word) -> accepted:word ! reason:word, job`, the refusal returns the job in its original slot. The [caller](../../core/tests/integration/source_forms/logical_calls/results.py) binds it under a new name.

```vive
  match try classify(move offer, reject)
    err(code, recovered) =>
      unpack recovered n
      return n +% code
    ok(id) => return id
```

A failure while computing an input follows the caller's refusal path. After entry, the selected arm receives exactly the declared exit payload. No tagged object is constructed. For two workers, [match both exits](#join-two-procedures).

<a id="declaring-and-calling-a-value-function"></a>
#### Declaring and calling a function

A public declaration exposes a closed signature. Adjacent parameter names share their group's mode, type and any origin. For example, `view left right:bytes, lo hi:word` declares four inputs. A generic signature records the requirements on each type argument. A private function can use [inference](#s-infer-001) when the compiler can determine its contract.

1. Evaluate each argument once in source order. Retain the scalar value read at that point.
2. Finish preparing the frame, checking storage and argument windows before the callee starts.
3. Transfer the declared takes on entry. Account for the returned duties on the selected exit.

See [call evaluation](#resolved-frame-calls) for edits during preparation and [returned custody](#s-owner-002) for the caller's responsibility if preparation fails.

#### Returning a Result and propagating an error

<a id="s-result-001"></a>
<a id="s-result-002"></a>
<a id="s-result-003"></a>
<a id="s-result-004"></a>
<a id="s-result-005"></a>
**S-RESULT-001 through S-RESULT-005 - Invocation and stored results.** An ordinary expression MUST pass a refusal to the active handler or the procedure’s refusal exit. A successful value keeps its tag and payload. A trailing `?` on an ordinary call, selector, conversion or other value is invalid. To inspect an ordinary exit, write `match try`. To inspect an alternative of a stored value, match the value.

<!-- vive:check -->
```vive
variant Reply = Ok value:word | Err code:word derive copy forget

fn decide(n:word) -> result:Reply
  guard n != 0
  if n < 4
    return Reply.Err(4 - n)
  return Reply.Ok(n)

pub fn answer(n:word):word
  reply := decide(n)
  match reply
    Ok(value) => return value
    Err(code) => return 100 + code
```

| Input to `answer` | What `decide` does | What the caller returns |
| --- | --- | --- |
| 0 | Refuses at the guard | Refusal, with no fresh result |
| 1 | Succeeds with `Reply.Err(3)` | 103 |
| 5 | Succeeds with `Reply.Ok(5)` | 5 |

The [runnable caller](../../core/tests/integration/compatibility/1.0/reply.vive) uses an ordinary variant. The outer function never enters the match for input zero.

<a id="constructing-and-matching-a-sum"></a>
#### Constructing and matching a variant

<a id="s-outcome-001"></a>
<a id="s-outcome-002"></a>
<a id="s-outcome-003"></a>
<a id="s-outcome-004"></a>
<a id="s-outcome-005"></a>
<a id="s-outcome-006"></a>
<a id="s-outcome-007"></a>
**S-OUTCOME-001 through S-OUTCOME-007 - Closed alternatives.** The tag selects one declared case. The order and types of its payload fields come from that case. Use a qualified constructor such as `Reply.Ok(n)`. Matching a value resolves the labels against its type. Handle every possible case or provide a valid fallback.

<a id="s-outcome-008"></a>
<a id="s-outcome-009"></a>
<a id="s-outcome-010"></a>
<a id="s-outcome-011"></a>
<a id="s-outcome-012"></a>
<a id="s-outcome-013"></a>
<a id="s-outcome-014"></a>
<a id="s-outcome-015"></a>
**S-OUTCOME-008 through S-OUTCOME-015 - Compound payloads.** Bind or consume the active case's payloads in the chosen arm. A branch that returns must settle or transfer its obligations. Arms that rejoin must leave compatible live states. Empty alternatives carry no payload.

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
**S-OUTCOME-016 through S-OUTCOME-033 - Control flow.** In a statement match, an arm executes a statement or an indented block. An explicit `return` leaves the enclosing function. Moving a statement onto its own line does not change its destination. See [control flow](#vc-002) for expressions and local result blocks.

#### Constructing, updating and unpacking a record

<a id="s-record-001"></a>
<a id="s-record-002"></a>
<a id="s-record-003"></a>
<a id="s-record-004"></a>
<a id="s-record-005"></a>
**S-RECORD-001 through S-RECORD-005 - Products.** Each record has a nominal identity and an ordered list of fields. Constructor operands supply the corresponding fields. A declared initializer can supply an omitted field. An alias preserves the original field types and order. [Declarations and matching](#vc-007)

<a id="s-record-009"></a>
<a id="s-record-010"></a>
<a id="s-record-011"></a>
**S-RECORD-009 through S-RECORD-011 - Field edits.** Updating a field requires writable access to that place. A projection through a shared borrow grants no permission to replace the field. The caller retains completed edits on ordinary refusal.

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
**S-RECORD-012 through S-RECORD-023 - Nested ownership.** Copying a product requires its copy capability. Moving transfers its stored fields and duties. Unpacking transfers them to their respective destinations. An acquired field with a mandatory obligation must be settled or transferred on every path. [A vector with metadata](../design/owned-wrappers.md) · [Opening and restoring places](#vc-004)

#### Passing a copyable record through a native entry

<a id="s-record-006"></a>
<a id="s-record-007"></a>
<a id="s-record-008"></a>
**S-RECORD-006 through S-RECORD-008 - Native transport.** The selected export determines the parameter and result representation. A `repr C` product has the declared field order and the target's layout and alignment. The caller must supply valid, live storage and meet the borrowing and separation conditions. Use the generated declaration for the selected binding. [Host admission](#vc-013)

#### Mapping values to Core exits

Logical result order and physical slot order can differ. A fresh result occupies a place that was vacant on entry. A returned take may use the same physical slot as the input. Follow the worker's checked mapping on each exit. A stored variant has a tag and the active payload. Its tag is independent of the worker's ordinary exit. [Core operation rules](../../core/spec/SPEC.md#vc-003)

#### Taking a resource and receiving an owning variant

Moving a resource into an alternative transfers custody to the resulting value. A consuming match transfers the payload to the chosen arm. A stored value's permissions must cover its possible cases, including any mandatory owner. A direct outcome match instead binds only the roles on the selected exit. [Ticket example](#following-an-owner-through-a-call)

These rules supersede the [draft's value-function result and product conventions](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/spec/SPEC.md#vc-003).

#### Inferring a private signature

<a id="s-infer-001"></a>
**S-INFER-001 - Input types.** Resolve each input in the declaring file. In `fn subtract(left right:i32):i32`, both inputs are signed 32-bit integers. An unannotated name must obtain its type from the enclosing declarations, a shared signature or an inherited interface contract. A call, a default value such as `=7` or the function’s result cannot supply a missing input type. These rules apply even to an unused or recursive helper. [Input groups](#share-input-declarations) · [Recursive example](../../core/spec/examples/private-recursion.vive)

<a id="s-infer-002"></a>
**S-INFER-002 - Nominal inputs.** A record, variant or domain input keeps its declaring type. A shared signature can name that type once. Equal fields or bounds do not make two declarations interchangeable. For a procedure that accepts several integer types, declare a [type parameter](#s-infer-003). A new local such as `pair := Pair(a, b)` takes its type from the constructor.

<a id="s-infer-004"></a>
**S-INFER-004 - Private expression results.** A private `=>` body with no declared success contract produces one anonymous result. An inherited signature fixes the whole contract, including an empty success exit. An enclosing place type such as `places: word` supplies its type. Otherwise the compiler infers the type from the expression in the defining scope. This also applies to local functions and to expressions that produce a type parameter, such as `fn identity<T>(x:T) => x`. A public or open procedure must obtain its result type from the header or an enclosing declaration. An indented body never adds implicit result places.

The same operand widths, field types and nominal constructors used in a local binding apply. Without a default, `fn next(n:u8) => n +% 1` wraps at 255. When both arms of an `if` expression have the same nominal type, the result keeps that type even if one arm uses a transparent alias. Only the selected arm runs. A single-result call supplies its instantiated result type, even when the producer is declared later. Calls to a helper cannot change its result type. If the dependencies form a cycle with no known type, declare a result on a participating helper. Each return and each refusal still satisfies its exit contract, including [loan origins](#vc-005). Write `):T` to supply an expected type or `->` and `!` to name the places on either exit.

If the inferred type is a borrowed reference, slice or window, the expression can identify its lenders. A private helper `fn lend(src:&i16) => src` returns `&i16@src`. `fn read(src:&i16):i16 => src` returns a copy of the integer. For example, `fn tail(a b:bytes) => b[1..]` returns `bytes@b`. A conditional lists distinct lenders in arm order. A call maps the producer’s result origins to the corresponding arguments, so `fn relay(x y:bytes) => tail(y, x)` returns `bytes@x`. An explicit result type without an origin uses the usual [header rule](#vc-005).

[Record and Result example](examples/private-value-returns.vive) · [Scalar example](examples/private-scalar-return.vive) · [Native calls through private helpers](../../core/tests/integration/source_forms/logical_calls/declarations.py)

<a id="s-infer-008"></a>
**S-INFER-008 - Borrowing a resource.** Declare the resource type for each input, directly or through a [shared declaration](#share-input-declarations). A read-only borrow leaves custody with the caller. It forbids writes to owned storage, including fields, even through a helper or physical `invoke`. To push onto a caller's deque, declare `edit q:Deque<word>` and pass `edit q` at the call. An edit requires exclusive access, and a take transfers custody. A shared reference to `destinations<T>` permits reserving and filling slots. Declare the retained owner `edit` to lend such a reference. This includes a generic helper whose type arguments reveal an arena in the borrowed field. A shared physical representation cannot authorize a different nominal resource or finalizer. [Access modes](#vc-004)

<a id="s-infer-009"></a>
**S-INFER-009 - Results of a borrowing call.** A returned view must have a valid origin on the selected exit. A result that transfers ownership must satisfy the declared custody rules. A result with no loan or owner, such as a collection length, can be copied after the borrow ends. [Loan origins](#vc-005) · [Returning an owner](#following-an-owner-through-a-call)

The [draft 491 rules](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/spec/SPEC.md#inferring-a-private-signature) described inference from calls in the same file. When [updating a draft program](../../docs/migration.md), declare each formerly inferred input type in the function header.

#### Specializing an integer procedure

<a id="s-infer-003"></a>
**S-INFER-003 - Integer type parameters.** Write `<T:integer>` on a [procedure](#s-frame-002) to require an integer argument for `T`. `T.min` and `T.max` have type `T` and denote the inclusive endpoints of the substituted domain. The bound applies even if the body only forwards its input. The compiler checks the body and records any additional requirements on the integer representation or range. At each concrete call, it substitutes the actual types and rechecks the operations. Equal bounds on distinct nominal types do not make them interchangeable. Use a concrete wrapper for a native entry.

<a id="s-infer-007"></a>
**S-INFER-007 - Integer predicates.** A comparison of two values of `T` returns `bool` and uses the signedness of the actual type. A fixed result type supplies no information about `T`. In this example, the inputs to `run` select `i16`, so `run(-3, 2)` returns true.

```vive
fn earlier<T:integer>(a b:T):bool => a < b
pub fn run(a b:i16):bool => earlier(a, b)
```

For inputs of the same integer domain, `min` and `max` keep that type.
Equality, ordering and interval membership produce `bool`. The inclusive
test `value in low..=high` is false if the bounds are reversed.

#### Shipping an integer procedure in a package

<a id="s-infer-005"></a>
**S-INFER-005 - Required generic bodies.** An exported generic procedure uses the [checked package mechanism](../../core/design/packages.md). Packing MUST retain its required body and inferred requirements even if no client has requested an instance yet. The caller can specialize the archived procedure at a local nominal type without the original source file. Rebuilding the archive with a changed body MUST invalidate dependent instances even if the header is unchanged.

<a id="s-infer-006"></a>
**S-INFER-006 - Fixed parameter types.** Integer procedures can mix fixed and generic parameters. In `fn choose<T:integer>(left:bool, a b:T):T => if left then a else b`, `left` is a value argument. Changing it selects a different branch of the same instance. All occurrences of `T` MUST agree at the call. If the inputs and result leave a parameter undetermined, supply the full type list explicitly.

[Integer examples](../../core/tests/integration/integers/generic.vive) · [Earlier numeric scheme rules](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/spec/SPEC.md#s-infer-003)

For the original inference cohorts, refusal histories and implementation notes, consult the [archived outcomes chapter](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#functions-outcomes-and-failure).

## Ownership and finalization

<a id="vc-004"></a>
### VC-004 - Custody survives every path

Each live resource that cannot be copied has one owner. The owner has a duty to finish an operation through a permitted transition or pass that duty to another owner. A move transfers the duty and preserves the resource's identity. A return can transfer a duty to the caller, including as an owned retry or pending value. The checker MUST reject a path that loses the duty. For example, freeing a buffer says nothing about whether the external operation using it has completed. [Core custody rule](../../core/spec/SPEC.md#vc-004)

At a branch join, all paths that continue must agree on which duties are live. A branch that returns must account for its own duties. An expression match that rejoins and a loop that starts another iteration must preserve the incoming duties. A loop body can acquire fresh owners if it settles or transfers them before the next iteration.

#### Following an owner through a call

The [ticket client](../../core/tests/integration/compatibility/1.0/ticket.vive) takes a ticket and returns it on either exit. Each branch of the caller consumes the returned ticket by unpacking it.

<!-- vive:check -->
```vive
resource Ticket number:word

fn settle(take t:Ticket, paid:bool) -> t ! t
  guard paid
  return move t

pub fn redeem_match(n:word):word
  t := Ticket(n)
  match try settle(move t, n > 1)
    ok(accepted) =>
      unpack accepted stamp
      return stamp
    err(refund) =>
      unpack refund stamp
      return stamp + 100
```

For `n = 2`, success gives `accepted` to the caller and the result is 2. For `n = 1`, refusal gives the ticket back as `refund` and the result is 101. Omitting `! t` would lose the ticket on refusal. [Rejected declaration](../../core/tests/integration/compatibility/1.0/drop-owner.vive)

<a id="s-owner-002"></a>
<a id="s-owner-003"></a>
**S-OWNER-002 and S-OWNER-003 - Returned custody.** The `move t` argument transfers the caller's obligation on entry. Both exits in this example reuse the physical input slot. The caller obtains a binding for the selected exit. Only that branch owns the returned ticket. A live slot on return does not imply that the caller kept its original ownership throughout the call.

<a id="s-owner-004"></a>
<a id="s-owner-005"></a>
<a id="s-owner-006"></a>
**S-OWNER-004 through S-OWNER-006 - Argument modes.** A shared input lends access without transferring ownership. An edit retains the caller's place on both ordinary exits and exposes completed writes. A take transfers the specified input. When an exit omits a taken scalar, Surface leaves its slot vacant after lexical cleanup. This covers scalar aliases and parameters bounded by `integer` or `float`. If argument preparation fails before entry, the pending takes remain the caller's responsibility. A completed nested call may already have changed the caller's state. [Evaluation order](#resolved-frame-calls)

<a id="s-owner-007"></a>
**S-OWNER-007 - Duties tied to a view.** The duty and its associated view must refer to the same backing. A caller cannot substitute another view with identical contents or the same nominal type. Any move, return or final operation must preserve the checked association until the duty is settled. [A private permit](../tests/operations/retire/README.md) · [Loan origins](#vc-005)

<a id="s-owner-001"></a>
#### Declaring cleanup for an owner

**S-OWNER-001 - Finalization.** A nominal resource declaration alone does not install a finalizer. The defining module determines which operation can dispose of the resource. An implicit drop requires a disposer for every live field of a product and every possible alternative of a variant. An operation that can return an owned retry value or pending duty requires explicit handling of that exit. It cannot serve as an unconditional drop. See [native disposers](#keeping-a-host-allocation-alive) and [Core fault cleanup](../../core/spec/SPEC.md#disposal-and-fault-cleanup).

<a id="candidate-scope-cleanup"></a>
<a id="s-owner-012"></a>
<a id="s-owner-013"></a>
<a id="s-owner-014"></a>
<a id="s-owner-015"></a>
<a id="s-owner-016"></a>
**S-OWNER-012 through S-OWNER-016 - Lexical cleanup.** `using` registers disposal when initialization succeeds. `using on fail` registers a propagation handler, not an unconditional drop on every refusal exit. A scope exit closes the affected registrations in reverse order. An escaping fault closes plain registrations in each suspended caller before releasing its other retained owners. A loop transfer leaves only the scopes between the current statement and its target. End conflicting loans before releasing their backing. [Scoped disposal](#scoped-disposal) - [Control and cleanup table](#release-owners-on-refusal)

When cleanup can itself fail, handle its outcomes explicitly. Choose which error to return and who owns any retry value. The [two-lease example](examples/scoped-duty-matches.vive) shows both choices. `run_keep` preserves an earlier error. `run_replace` lets a later close error replace it. Both close the inner lease first. The [recursive version](examples/ordinary-duty-matches.vive) can refuse with every lease live, after one close, or after the last close. The [record example](examples/resource-record-site.vive) keeps an independent copy across a match and closes the lease even if a selected field refuses.

Each procedure removes its earlier handler with `on fail fail` before transferring the handle to [the worker that closes it](examples/support/leases.vive). A later refusal must leave that handle alone. Normal cleanup checks the provider’s payload. The handler for an already propagating refusal ignores both status and payload, then resumes the refusal. The [replay](../tests/component/test_resource_record_sites.py) checks returned values with finite provider replies and checks close order and physical handle counts with a native C provider.

<a id="inspecting-and-emitting-a-private-operation"></a>
#### Composing operations with different exits

<a id="s-owner-008"></a>
<a id="s-owner-009"></a>
<a id="s-owner-010"></a>
<a id="s-owner-011"></a>
**S-OWNER-008 through S-OWNER-011 - Continuations.** Use a logical outcome match to bind the selected exit. Use an explicit frame invocation when the caller needs to choose the destinations and follow the physical live sets. Each nested call starts from the actual state left by the previous one. A handler for a later refusal must still account for duties acquired earlier. Every path to a common label or loop header must satisfy its required state.

For the physical form of the ticket example, see `redeem` in the same [client](../../core/tests/integration/compatibility/1.0/ticket.vive). Both continuations use `t` directly because the worker returns it in the input slot. Inspect the declaration with the [signature query](../../core/design/checked-declarations.md#inspect-a-call) to see the role-to-slot mapping. The [draft 491 rules](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/spec/SPEC.md#ownership-and-finalization) describe the former private provider units and their original qualifications.

## Access, dependencies and validity

<a id="vc-005"></a>
### VC-005 - Loans refer to actual backing

A loan identifies the storage it borrows (its root), the part it covers (its footprint), its access mode and its lifetime. Several readers may borrow the same part. An edit requires exclusive access to that part for the duration of the loan. For example, a helper may edit a sibling field while a reader holds a reference to the first field. An overlapping edit, transfer or disposal must wait until the reader's last use and the last use of every loan derived from it. Foreign adapters must declare which arguments share backing and which values depend on others. Separate pointers, mappings, descriptors or close tokens can still refer to the same storage.

A scoped child may borrow exclusive access while its parent stays live and suspends conflicting uses of the borrowed part. Children can edit disjoint parts concurrently. The parent regains access once completion and join establish that the children have finished. Keeping a loan in a longer-lived result, container, callback, task or foreign caller requires an admitted dependency on its backing.

#### Returning a loan or storing it in an anchored value

A [private expression](#s-infer-004) can infer both the result type and its lenders. When the result type is declared, an ordinary logical `fn` MAY omit the origin of a fresh reference, slice or window result if exactly one retained input is compatible. Resolve aliases before selecting that input, using the declaration before generic specialization. Body operations do not influence selection. A `take` input is ineligible.

| Result | Compatible inputs |
| --- | --- |
| Reference or slice | Any reference or slice, regardless of element type |
| Byte, packed or typed window | A byte or typed window, with exclusive access if the result is writable. Shared octet results can also name the lenders below. |

For a typed result, inference first considers byte carriers and typed inputs of the exact result type. If none qualify, a single remaining compatible window can lend the result. For example, a [projected array field](../../core/tests/integration/object_views/access.vive) can name its enclosing row as its lender. Naming a lender does not allow reinterpreting unrelated element layouts.

For a shared `bytes`, `view<u8>` or packed byte result, consider windows
first. If there are none, consider references and `u8[]`, then `bytes[]`
tables, then slices of records, arrays, buffers, cursors, cells or slots.
The first nonempty group must have exactly one candidate for inference.
Explicit origins can name inputs across groups. The checker verifies
each returned projection.

Assigning a window or slice to a compatible result borrows the entire
descriptor. This also works in a refusal handler. The
[suffix reader](examples/observations.vive) returns the original input
if the index is out of range.

```vive
pub fn skip(src:bytes, i:word) -> tail:bytes ! original:bytes
  on fail fail src
  return src[i..]
```

Both results infer `@src`. A whole loan keeps its lender and extent,
including an empty range. For an unpacked window or slice,
`src[..]` selects the same range. A local inferred from `src` keeps
its access mode. Use `src[..]` to infer a shared local from a mutable
window. For packed bytes, `src[..]` selects complete cells, while
`src` includes trailing bytes.
An exclusive result needs an exclusive lender. A typed window retains
its element type. For octets, the [child may use the other spelling](../../core/spec/examples/octet-result-views.vive).
For example, `return edit src[start..]` can give `part:mutview<u8>@src`
from `edit src:mutbytes`.

For a `T[]` destination, a named array, buffer or compaction cursor
lends its live range in one step, also through a shared reference.
The [suffix reader](examples/observations.vive) uses `on fail fail src`
to return the entire borrowed array if the indexed cut refuses.
A buffer or cursor passed as `T[]` saves its length when the argument
is evaluated. If a later argument shortens the range, the saved cut
can refuse before the callee runs.

A visible field of a named record can lend any of these ranges.
For example, `packet.flags` and `packet.flags[..]` lend the same array.
A [choice between whole field windows](../../core/tests/integration/source_forms/logical_calls/windows.py)
such as `if first then packet.left[..] else packet.right[..]` borrows
the selected array at its own length. The two lengths can differ.
A read-only record input or a captured record can lend its fields this
way. When `if try invoke` passes the whole record to a reader,
one arm can select a field and the other a local array or another field.
If one arm uses `packet.right[i,1]`, only that arm checks `i`.
In `if first then packet.else[..] else packet.right[..]`, the first
`else` names the field and the second separates the arms.
The [packet readers](examples/observations.vive) use `packet:Packet`
to pass the flags to a helper and `&Packet` to return the field on
either exit. An explicit `&packet.flags` borrows the array before
later arguments run. They cannot change its storage.

With `rows:Packet[]`, return `rows[i].flags` as `bool[]@rows`.
A slice of fixed arrays can likewise lend `rows[i]`. Each subscript
runs once. A failed lookup refuses before the next subscript runs.
An array destination still receives the array value. For an object
view, a typed view destination selects the whole projected array.
An [editable result](../../core/tests/integration/object_views/access.vive)
requires a mutable parent and exclusive access to the selected field.

A `bytes` result can borrow a named `u8[]`, `&u8[N]`, `&buffer<u8>` or
`&compact<u8>` on either exit. Use the name or `src[..]` to lend the
whole range. A compaction cursor lends its unread octets. Bounds in
`src[i..]` count from the first unread octet, including in a call
such as `first(src[i..])`.
A shared loan prevents advancing the cursor until the last read.
Whole loans are total. The [examples](examples/observations.vive)
return the expected tag or all unread octets on refusal.

A local window can name compatible lenders, for example
`let part:view<word>@rows|backup`. Each assignment MUST derive from a
declared lender. A writable window requires writable lenders.
A [conditional between field cuts](../../core/tests/integration/object_views/access.vive)
can infer the lenders and evaluates only the selected arm. The lenders
can be incoming or local windows. Shared `bytes`, `view<u8>` and packed byte
results can also borrow from stored octets or a table row.
For example, `fn cells(src:u8[]):bytes<u16be>@src => src` lends the whole slice.
[`marker`](examples/observations.vive) returns `rows[i]` from a slice of
fixed arrays or `labels[i]` from a byte table. Both lend all the selected
octets, including any tail shorter than a packed element.
In [`lookup`](examples/observations.vive), `rows[start..][i]` can return
its entire row or the handler can return a stored backup. A cut or
an intermediate result keeps the original window as its lender.
Intermediate projections can end, but every named lender MUST stay live
through the last use of `part`. A local origin cannot let a loan into
frame-owned storage escape.

A local `T[]` may name incoming shared references or slices. Every
assignment MUST borrow from a declared lender. A fresh conditional can infer
the distinct lenders in source order if all are inputs and an arm
projects a field or indexed element. Assigning a bare `T[]` or `bytes` descriptor
borrows its full range. A call can pass one shared slice to several
read inputs, as in [`pick(flag, xs, xs, i)`](../../core/tests/integration/source_forms/logical_calls/windows.py).
Each added input borrows the same range in a distinct Core slot.
A loan returned from either input keeps the backing live through its last use.
Arms with the same element type can infer `T[]` in a fresh binding or
call argument, including nested conditionals. Only the selected arm
evaluates its bounds and produces its slice.

A window MUST name its origin when a retained `edit` input has an unanchored nominal type, because that input may own the allocation. A declared result with several compatible inputs requires an explicit origin or set of alternatives. For example, `fn part(data:bytes, n:word) -> out:bytes` declares `out:bytes@data`. The checked frame and signature query show the resolved origin. The rule applies independently to fresh results on either exit. Physical procedures, foreign providers and method declarations have separate contracts.

All possible origins must stay live until the result's last use. An anchored position names the exact view it depends on. In a local annotation such as `Pos@root`, `root` denotes the binding visible at the declaration. Shadowing `root` later cannot retarget the position. Even two empty descriptors with identical extents and contents have distinct identities if they come from different views.

- `&T@a|b` means the reference may come from either input. An incoming reference keeps its lender even when declared `edit a:&T`. To select another reference, return a new one. For example, `fn choose<T>(a:&T, b:&T, right:word) -> item:&T@a|b` can return `&b` or `&a`. When two branches join with a live shared reference or typed slice, Core retains the possible parents from both paths. Every possible parent must be covered by a declared origin before the procedure can return the loan. Keep both inputs live while using the result. [Core loan joins](../../core/spec/SPEC.md#vc-005)
- `Pair@a&b` means the position depends on both exact views in that order. Constructing a `paired left right` record in that destination or opening it with `with edit` or `unpack` ties `left` to `a` and `right` to `b`, regardless of storage order. A reference yielded by the position may outlive it while its possible origins remain live.
- `anchored Root via field` requires the enclosed position to derive from the named field of that particular root.

Given a result `pos:Pair@a&b` with fields `left right:Side`, `return Pair(Side(0), Side(1))` constructs the fresh positions at `a` and `b`. A record or sealed variant anchored directly to one view supplies its view to fresh nested positions of the same scope. For `sealed variant Step anchored bytes = Ready pos:Side | End`, a destination `step:Step@a` lets `return Ready(Side(0))` construct a `Side@a`. A moved position MUST retain its own view and match the destination field. A wrapper declared `via field` needs an explicit view of that field. The enclosed position can come directly from a call. Given `Outer anchored Root via data` and `fn at_data(part:&Data) -> p:Inner@part`, `return Outer(at_data(&root.data))` constructs an `Outer@root`. If `inner` is its nested field, `advance(&root.data, edit out.inner)` passes it to `fn advance(part:&Data, edit p:Inner@part)`. The call opens `out` after the view becomes live and repacks it with the current child on success and refusal. A different field or parent MUST be rejected even if the types agree.

A record or variant with one anchor may hold immutable `bytes`, `&T` and `T[]` fields. Every possible origin for each field must derive from the exact shared view named in the aggregate's slot. The anchor itself occupies zero storage. The parent view MUST stay live after construction moves the payloads. To store a loan of the parent's entire byte range, open a second window covering that range and move the window into the aggregate. Unpacking the record or matching the variant returns the original descriptors. An extracted field can outlive the aggregate as long as its backing stays live. Unanchored stored loans and borrowed generic arguments in heap collections are outside this rule. Paired positions are restricted to scopes that retain both views, excluding heap collection elements and freestanding owning-host transport. [Borrowed map fields](../../core/std/map.md) · [Positions in bytes](../../core/spec/SPEC.md#positions-in-immutable-bytes) · [Two-input iterators](../../core/std/borrowed-iteration.md)

Taking the address of an owned field in a local anchored record ties that reference to the local storage. Its lifetime ends with the record. A result declared `@base` can follow a chain of borrowed descriptors to `base`. To recover an existing loan carried in a record or variant, unpack or match the payload and return the loan. [Owned positions and projection](../../core/spec/SPEC.md#positions-tied-to-one-or-two-views)

The durable key-value server uses anchors to enforce two different application rules.

- The wire module validates a UTF-8 key and constructs a request whose key and value borrow the packet. Only the wire module can construct the key. The receiver must finish using the borrowed fields before refilling the packet. [Wire format](../../examples/durable-kv/wire/wire.vive)
- The journal declares `Receipt anchored Store via file`. Its `commit` procedure writes and syncs the file, then packages the sync evidence in a `Receipt@store`. Acknowledgement consumes that receipt against the same store. In the checked client this rules out skipping the sync, changing the revision in between, substituting a different view or acknowledging twice. The proof relates acknowledgement to successful writes and sync on the same file. Persistence depends on the storage provider and filesystem. [Journal](../../examples/durable-kv/journal/journal.vive) · [Journal proof](../../core/tests/integration/foreign_callback/README.md#journal-writes-before-acknowledgement)

#### Lending bytes to a call

An array or buffer of `u8`, a reference to either or a `u8[]` can lend
initialized octets as `bytes`, `view<u8>` or [packed bytes](../../core/spec/examples/packed-buffer-call.vive).
A `compact<u8>` cursor or a reference to it lends the unread suffix.
A shared `view<T>` parameter can infer `T` from these octet lenders.
A directly held writable array or buffer can lend an exclusive range.
One call can use a different format for each cut of the same storage.
A cut on the storage counts octets. For example, `data[1,3]` gives a
`bytes<u16be>` parameter one complete cell and a trailing byte.

The lender must stay live through the last use of any returned byte view. A mutable byte view can in turn supply one or more shared inputs to a synchronous call. Pass the whole place or use `data[first,count]` to bound the extent. Bounds and separation must hold before transfer. Shared windows may overlap. A writer needs a range disjoint from every other active loan. On either ordinary exit, the caller regains its original storage and access, including any writes the callee completed before refusal. [Returned loans and byte windows](../../core/spec/SPEC.md#vc-005)

A shared record reference can lend a visible nested buffer field directly. For example, `p.chunk.payload[first,count]` lends a shared `bytes` window of a `buffer<u8>` without copying the buffer. Omit the bounds to lend all initialized bytes. A `T[]` input borrows the live elements of a `buffer<T>` place. In a typed Surface call, `p.rows` or `&p.rows` supplies `p.rows[..]`, with the length read at that argument's position. The temporary slice follows the same rules for simultaneous edits and returned references as the explicit window. Use `p.rows[first,count]` to supply a shorter interval.

An indented logical call can use `scan(data[at,count])` for a shared
byte input or `shade(edit packet.tags[0,n])` for an edit. The second
coordinate is a byte count. The caller evaluates both coordinates in
argument order before lending storage.
For example, in `mark(rows[i].cells[..a], edit rows[i].cells[a,count(edit a)])`
both windows use the old cut. The count runs after its own offset is saved.
A later window sees the new value of `a`. With one index, `data[at]` still
reads one element. Use `data[first..stop]` for an exclusive endpoint.

A tuple can lend disjoint windows from byte views, typed views, fixed
arrays and buffers. Use a named parent such as `data` or a field such as
`frame.rows`. For an indexed array field of a native view, repeat
the same named or literal subscript, as in
`return rows[i].data[..a], rows[i].data[a..b], rows[i].data[b..]`.
All cuts count units of the original parent. If the field is `u8[8]` and
a result is `mutbytes<u16be>`, its bounds count bytes and its length
counts complete two-byte cells. In `return data[..cut], data[cut..]` or
`left right = data[..cut], data[cut..]`, the declared results determine
access. For new locals, `left right := data[..cut], edit data[cut..]`
lends a shared prefix and an exclusive suffix. For an array or buffer
with element type `T` permitted in a native view, the locals are `view<T>` and
`mutview<T>`. Declared destinations keep their types.

If a parent occurs more than once and at least one of its windows is
exclusive, the whole tuple uses the [Core call rule](../../core/spec/SPEC.md#vc-008).
For example, `left hint right := data[..cut], extra[..1], edit data[cut..]`
lends two windows of `data` and one of `extra`. Evaluate the bounds of
this grant in order and check them all before lending any window.
On each parent, a pair with an exclusive member must be provably disjoint.
In a return, aliases for the same parent count together because all
the results stay live. For example, after `place body = data` use
`return data[..cut], body[cut..]`. In a local tuple, repeat the same
parent name for a joint grant. Use separate statements when an earlier
bounds check must finish before evaluating the next window.
The [window examples](../../core/tests/integration/source_forms/logical_calls/windows.py) show both forms.

An exclusive partition can lend two or more consecutive windows of one
parent. Repeat the same name or integer literal at each cut. When those
endpoints identify a chain, the windows can appear in any order. They
can omit either end of the parent. For example, `mid tail := edit data[a..b], data[b..stop]`
requires `0 ≤ a ≤ b ≤ stop ≤ data.len`. The first window must fit
within the prefix ending at `b`.

A temporary prefix needs write access only if one of its windows does. Thus
`lo mid hi := data[..a], edit data[a..b], data[b..]` requires
`0 ≤ a ≤ b ≤ data.len` and lends only the middle window for writing.
No result becomes visible until every cut succeeds. The same rule
applies to a tuple return and to window arguments in a logical call,
an explicit frame call, a join or a scope. For example,
`invoke parallel size(rows[i].data[..cut], a) | paint(edit rows[i].data[cut..], b)?`
selects the array field at its first occurrence. When a worker needs to
write, repeating the same path with a named or literal index uses that
selection even if an intervening argument changes `i`. In call and worker
arguments, `place entries = rows, pos = i` makes `entries[pos].data` name the
same field as `rows[i].data`. A shadowed name referring to a different
slot cannot select the shared row. With only readers,
each index is evaluated at its own argument. Each window keeps its offset and length from argument
evaluation. When splitting at successive cuts, the grants start with the
last range in address order. Readers that start at the same cut
can occupy different argument positions and have different lengths.
For example, `count(data[a..b], edit data[b..], data[a,n])` requires
`n ≤ b - a`. Leading readers at different offsets can share an
endpoint. For example, `count(edit data[b..], data[a..b], data[..b])`
requires `a ≤ b ≤ data.len`. A cut of the form `data[b..b]` leaves
both adjacent ranges available. All leading readers must fit
within the prefix ending at the first writer. The tuple
`head mid tail := data[..=a], data[a..b], edit data[b..]`
requires `a < b ≤ data.len`. The readers both include element `a`.
Each range must fit its prefix before the callee or any worker starts.
In `write(edit data[a..b], data[b..], rows[i].cells[..])`, the
whole field loan and the two cuts of `data` use independent parents.
A `place` alias can name the parent or a cut in a call or `invoke`.
If another operand edits the cut, the caller keeps the earlier window’s
length and checks it against the later cut.

When lending byte views of sibling fields in a nested array, an edit
makes the call select the shared array once. In the
[nested call](../../core/tests/integration/source_forms/logical_calls/windows.py),
cuts of `groups[i].rows[j].left.u16be` and `groups[i].rows[j].right.u16be`
use the first `j` because the call edits the second cut. A third operand,
`edit groups[i].rows[j].tail.u16be`, reads `j` at that argument and
lends all three bytes of `tail`. Adding `[..]` makes it a third cut on
the selected row and lends only the two bytes of the complete cell.
All three use the original `groups[i].rows` even if an argument changes `i`.
[Workers](#s-task-002) can also share this array.

A typed view returned from a projected byte input retains the caller's
byte view. Its offset is relative to the projected region, and its
length counts elements. Two disjoint byte inputs may each lend a
writable typed result in the same scope. An anchored position still
requires the original descriptor. In the byte view library,
`byte_split_mut(data, offset)` returns the prefix and suffix
as two mutable byte loans. An offset beyond the end refuses the call.
Either loan may serve as the parent of another split or typed view.
[Borrow two writable regions](../../core/tests/integration/object_views/README.md#borrow-two-writable-regions)

When a function retains `edit owner:T` and borrows an allocation
inside it, `rows:mutview<E>@owner` ties the result to that owner.
The [Core origin rule](../../core/spec/SPEC.md#vc-005) follows
windows back to the original owner or a nested owning field.
Holding the result prevents the caller from moving or releasing
the owner. [Example and native interface](../../core/design/packages.md#return-views-of-an-owned-region)

With `T[]` inputs, `scan(data[0,2], data[2,n])` lends two
read-only ranges of elements. The parent can be an array, buffer,
compaction cursor, reference to one of these, or another slice.
The caller evaluates the bounds in argument order, opens each range
with `slice.open` and propagates refusal before entry if any range
is invalid. The slices share the parent's storage. A result borrowed
from one of these slices keeps its backing live through the result's
last use. For example, `return select(rows[i..])` can forward a
reference to the first element of the suffix as `&T@rows`.
[Forwarding a slice loan](../../core/tests/integration/source_forms/logical_calls/windows.py)

For a complete, visible record, `a == b` compares corresponding fields
in declaration order. `a != b` negates that result. Both operands MUST
have the same nominal type after applying type arguments and resolving
aliases. Either operand may be a shared reference. Evaluate the left
operand, then the right, once each. A stored record is borrowed for
the comparison. It needs no copy permission.

Comparison descends into visible nested products and stops at the
first unequal field. Boolean fields compare by truth value.
Floating-point fields compare signed zeros as equal and NaNs as
unequal. In ambient arithmetic a mismatch before a signaling NaN
skips the comparison that could raise an exception. Padding plays
no part. An opaque field or a leaf without equality prevents
structural comparison.
[Nested record example](../../core/tests/integration/packages/record-client.vive)

In a framed expression, `==` and `!=` compare fixed arrays and slices
by their lengths and corresponding elements. The element types MUST
agree and be integer types. For a type parameter, the comparison infers
an integer requirement checked at each specialization. A fixed array or a shared reference to it
lends its full extent. An existing slice keeps its current interval.
The comparison ends only the loans it opened. A fresh destination of
`slice.open` infers the element type from its parent.
The statement `slice.equal(out, left, right)` writes a word result of
1 for equal slices and 0 otherwise, including when the elements are words.
[Core slice equality](../../core/spec/SPEC.md#vc-007)

Byte ranges compare by length and by the value of every byte. Each
operand can be `bytes`, `mutbytes` or a quoted byte literal. The
comparison reads both ranges without consuming either.

For two typed windows, `==` and `!=` require the same unrestricted
integer element type. Each operand may be `view<T>` or `mutview<T>`. The
comparison infers `integer(T)` and `bytePlain(T)` for a type parameter.
Concrete `u8` windows already supply the descriptors for `bytes.equal`.
Other integer windows lend shared byte projections for the comparison.
Two windows are equal when their lengths and all corresponding values
match, including when both are empty.
[Typed windows](../../core/tests/integration/object_views/README.md)

A concrete `u8` array, slice or typed window can also compare with a
byte range or quoted byte literal, in either order. Arrays and slices
of `u8` can likewise compare with a typed `u8` window. Each array or
slice lends a read-only byte range until the comparison finishes.

For an addressed record in an array, buffer or slice, a logical call like
`scan(rows[i].samples, rows[i].samples[first,count])` borrows the inline
array field directly. Each index is evaluated once per argument. Shared
byte and typed view inputs can also borrow the entire field. A slice
input such as `T[]` borrows `row.samples` even when the call infers
`T` from that field. If `row` is a local record value,
`tail(row.samples, change(edit row))` sees the new contents when
the slice opens. A returned slice keeps the field borrowed through its
last use. [Loan and snapshot example](../../core/tests/integration/source_forms/logical_calls/windows.py)

Shared slice and view inputs can use the same array or ranges of it.
Each borrows the original storage. If an input also takes the array
as a copyable value, the value gets the copy regardless of argument
order. A loan returned from any of the shared inputs keeps the
original array borrowed.
An existing shared loan can stay live across a call that reads the
fixed array or takes it as a `val` input. A live exclusive loan still
prevents a read of the array.

Selecting `rows[i].samples` can hold a reference to `rows` while
later arguments run. To edit the parent and lend the old contents,
first bind `saved := rows[i].samples` and lend `saved`.
[Examples](../../core/tests/integration/object_providers/provider.vive)

`data[..n]` selects the first `n` initialized elements with the same
bounds and loan as `data[0,n]`. The count is an expression evaluated
once after selecting the receiver. A zero count selects an empty window.
A count beyond the initialized length refuses before the callee runs.
[Counted window and effectful count](../../core/tests/integration/source_forms/logical_calls/windows.py)

`data[..]` selects every initialized element. It uses the same bounds,
loan and element type as a window starting at zero with the current
length. For a computed place such as `rows[next()].items[..]`, the
receiver and index are evaluated once. Use `edit data[..]` for an
exclusive window. These forms work as local bindings and call
arguments, including explicit `invoke` operands.

A bracketed list of type `bytes[]` creates a table of immutable row
descriptors. For `parts:bytes[] := [head tail[..n]]`,
each element is evaluated once in source order as `bytes`. A failing
window acquisition takes its refusal edge before later elements run.
Empty lists and repeated sources are valid. The table has a private
frame home and retains all its lenders through the last derived read.
A call can borrow the table during that invocation. The row data may
come from an input, but the list of descriptors is local. Naming an
input as the list's lender or returning a slice of this table fails
the declared-origin check.

A nonempty list whose inferred element is `bytes` or a shared octet
slice or view creates a local `bytes[]` table. With `tail:bytes`,
`parts := ["OK", tail]` borrows two rows. `["OK", tail][i].len`
reads the selected length directly. `["OK", tail][i..]` lends
the remaining rows. A stored octet array
`data:u8[4]` supplies an array element by value in `copies := [data]`.
To borrow it as a row, use `parts := [data[..]]` or declare the table
type with `parts:bytes[] := [data]`. A parameter of type `bytes[]` supplies
the same context. An empty table `[]` needs a receiving type.
Transparent aliases of `bytes` and of the table keep the same borrowing
rules. For `rows:bytes[]`, use `rows[i].len`, `rows[i].stride`,
`rows[i][j]` or a packed read such as `rows[i].u32le[0]`. Each
expression checks the row index once and reads through the resulting
descriptor. An invalid row skips the byte index. A failed byte access
preserves edits made while computing either index.
[Ordered reads and refusals](../../core/tests/integration/source_forms/logical_calls/packed.py)

An input table can lend a selected row as a result.
`fn selected(rows:bytes[], i:word):bytes => rows[i]` infers `@rows`.
`row := selected([left right], i)` builds the table in the caller's frame
and keeps both byte ranges borrowed through the last use of `row`.
An out-of-range index refuses. A valid empty row returns an empty
window. Keep the table and its backing storage live through the last
use of the result. [Caller with two rows](../../core/tests/integration/place_values/values.vive)

For `rows:bytes[]`, `rows[i][..n]` selects the byte descriptor at `i`
before evaluating `n`. The selection uses the same parent loan and
checked index as `row := rows[i]`. An invalid index propagates failure
before the bounds or later arguments run. The shared window uses the
ordinary fit and refusal rules for `row[..n]`. Reading its length or
indexing a byte checks the window first.

A quoted byte literal has the same read-only properties and window bounds
as a `bytes` place. Its `.len` counts decoded bytes and its `.stride` is 1.
Both properties have type `word` in a procedure expression, even when
the compiler computes them at compile time.
For example, `"é.\0".len` is 4 and `"é.\0"[2..]` selects the last two bytes.
A direct call can pass such a window to a `bytes` parameter. If the
evaluated offset and count exceed the literal’s extent, the call takes
its refusal edge without entering the callee.

A conditional can provide the shared receiver of a window. In
`(if use then data[start..] else rows[i])[..n]`, only the selected
arm runs. It must succeed before `n` is evaluated. Both arms supply
compatible shared byte views, typed views, slices or word spans.
Assigning a named span to another span borrows its full range.
A span arm can also open a range on an owner or a shared reference
to an owner. The selected descriptor keeps its backing storage borrowed.
An expression call checks the final window after its other arguments.
When an arm calls a procedure, its returned view borrows from the
actual inputs. For `tail(data:bytes) -> part:bytes@data`, the choice
`if first then tail(tail(src)) else data` can borrow from `src`
or `data`. Returning this choice requires both possible lenders.
A shared slice can also stay in the caller. For local word arrays and
`stay(s:word[]) -> part:word[]@s`, the choice
`if first then stay(a[i..]) else stay(b[..])` checks `i` only on the
first arm. Both arrays stay borrowed until the slice's last use.
A literal can back a local shared window, including one selected
through nested cuts or calls. A result declared to borrow only
from a procedure input cannot return the literal-backed window.

When an `if` or a value `match` infers a slice or view, all alternatives
must supply the same descriptor type, including layout and write
permission. This also holds for nested choices. To combine different
views, give the result a type. A fixed view parameter can supply it
at a call. Each arm must be able to initialize that destination.
With `a b:u16[2]`, use `row := if first then a[..] else b[..]`
to select a shared slice. A bare array and a slice need a common
receiving type, as in `row:u16[] := if first then a else b[..]`.
Both `u16[]` and shared `view<u16>` parameters can take that choice
directly. A `view<u16>` parameter can also take
`if first then [3] else [5,9]`. The selected list
supplies the elements and length.
With `rows:view<Row>` and a `cells:u16[2]` field in `Row`,
`rows[i].cells[..]` supplies a shared `view<u16>`. A value `match`
can select it or a named `view<u16>` in either arm.
For `a:view<u16>` and `b:mutview<u16>`, declare
`row:view<u16> := if first then a else b`. Both inputs can lend
the chosen shared view. A `view<u16>` parameter can also receive
the choice directly. Selecting two `mutview<u16>` inputs without
a receiving type retains their exclusive access.
A procedure returning a view requires its exact result type. If
`peer(edit b)` returns a `mutview<u16>`, use `peer(edit b)[..]`
in the `else` arm above to supply its shared extent. A call can
also borrow a selected result through a compatible input type.
When the arms agree, a shared input borrows their common layout.
A shared reborrow can weaken write permission while preserving the
packed format. To reinterpret `src:bytes<u16be>`, write
`words:bytes<u16le> := src.bytes`. You can also select
`src.bytes.u16le` directly or name `src.bytes` first.
A cut keeps the units of its immediate parent. In `src[i..].bytes`,
`i` counts complete cells. In `src.bytes[i..]`, it counts octets.
A packed cut keeps its format in a packed destination. For a
different format, select the cut’s raw extent explicitly. Given
`input:bytes`, use `v:bytes<u16le> := input.u16be[i..].bytes`.
A `bytes` or `view<u8>` destination can receive the cut directly.
`bytes<u8>` selects a packed one-byte layout and reads a `word`.
For editable storage, `edit src.bytes[i..]` can supply a
`mutbytes<u16le>` destination starting at byte `i`.

For `a b:bytes`, write `row:bytes := if first then a else b.u16le[..]`
to read individual bytes as words. The second arm cuts complete
two-byte cells, so a three-byte `b` contributes two bytes. With
`row:bytes<u16le>`, those two bytes form one little-endian word.
With `row:view<u8>`, an indexed read has type `u8`. To include the
trailing byte, select `b` or `b.u16le.bytes` without the packed cut.

For `typed:mutview<u8>` and `raw:mutbytes`, use
`row:mutbytes := if first then typed else raw` for word reads.
If `x := row[0]` reads 255, `row[0] = x +% x` refuses to store 510.
With `row:mutview<u8>`, the same addition wraps to 254. Only the
selected input changes. Each arm must grant write access.
For an editable packed view, `edit packet.bytes` and
`edit packet.bytes[..]` both lend a writable raw descriptor.
[Window choices](../../core/tests/integration/source_forms/logical_calls/windows.py)

In a frame, `data[first..stop]` excludes `stop` and has length
`stop - first`. Omitting `stop` uses the immediate receiver’s `.len`.
`data[first..=last]` includes `last` and has length `last + 1 - first`.
The inclusive form requires a last index. Either form defaults to start
zero. The receiver, start and endpoint are evaluated once in that order.
Reversed endpoints and an inclusive `word.max` refuse even in wrapping
scopes. These checks and packed-cell conversions precede later arguments.
As with `[first,count]`, an invocation checks the final range and
loan separation after evaluating the remaining arguments. An empty
window at the end is valid. For a packed scalar sequence, `.len`
counts complete cells only. Cut `.bytes` to include a partial final
cell. `[0..cut]` preserves the same cut as `[..cut]` for separation,
and ordered literal endpoints give a constant length. A shared symbolic
endpoint alone does not establish disjointness when both starts are nonzero.
The [call rules](#resolved-frame-calls) distinguish evaluating each
coordinate from checking the complete set of windows before entry.

In an indented logical procedure, `part := data[first,count]` binds a
shared region in place. The parent determines its type. Byte views yield
`bytes`, owners and spans yield `span`, typed views yield `view<T>` and
parents accepted by `slice.open` yield `T[]`. Use
`part := edit data[first,count]` or an explicit `mutbytes` or
`mutview<T>` destination for exclusive access.
`view<T>` and `mutview<T>` can borrow the same initialized elements
as a typed call. An annotation cannot change the units or reinterpret
a byte view. The parent and bounds are evaluated once in source order.
An invalid range propagates failure through the procedure's cleanup.
[Named windows](../../core/tests/integration/packages/record-client.vive)

A read can select the length or an element directly from the window.
`data[first..stop].len` checks the range before returning its length.
In `data[first..stop][i]`, the window MUST open before evaluating `i`.
The index is relative to its start. The result MUST have the same
element type as a read through a named window. In particular, a
`view<u8>` yields `u8` and raw `bytes` yields `word`.
[Width and bounds example](../../core/tests/integration/object_views/access.vive)

Fields and shared references follow
the same rules as they do on a named window. For example,
`&rows[first..stop][i]` borrows the selected resident. For a mutable
typed view, `edit rows[first..stop][i].data[j..]` lends the suffix of
an inline array in that row. The receiver window and field projection
MUST both be writable. The row is checked before evaluating `j`.

A typed write such as `rows[first..stop][i].key = value` MUST open
the range once, with exclusive access, before its destination indices
and right side. The remaining evaluation order and checks are those
of a write through a named mutable view. In a compound update, a
refused read skips the right side. `xs[first,count][i] +%= 1` wraps
at the element width.

An indexed window receiver MUST use the element’s methods. For
`rows[first..stop][i].update(x)`, the first input of the selected
method determines access to the row. For `Row_update(edit r:Row, x:word)`,
the caller opens an exclusive window and saves the index in the same
order as `Row_update(edit rows[first..stop][i], x)`. An indexed layout
such as `.u16(order)[j]` selects a byte order only on byte storage.
If `data` names both a byte view and an imported module, the
module’s `data.u24(n)` remains callable. `data.u24(order)[i]`
selects a field in the view.
[Typed window examples](../../core/tests/integration/object_views/access.vive) ·
[Window selection and evaluation order](../../core/tests/integration/source_forms/logical_calls/windows.py)

For a directly held `buffer<T>`, pass `items` to a `view<T>` input
or `edit items` to an `edit rows:mutview<T>` input. The call borrows
the initialized elements. Every scalar leaf of `T` must admit all bit
patterns. Nested arrays and ordinary `repr C` products can include
padding. Pass `edit items[first,count]` to lend only that range.
Core checks the range before the call. A typed view and an inline
array can lend a range in the same way. Bounds count elements.
Writes completed before an ordinary refusal remain visible.
[Edit a range of records](../../core/tests/integration/objects/storage.vive)

A logical call can supply one shared reference to several read inputs.
After evaluating the operands, the caller reborrows the same place for
each additional input. A result anchored to any of these inputs keeps
the parent borrowed.

A synchronous call, including an explicit `invoke`, can pass one
`span` to several `span` readers. It can also pass one `view<T>` or
`mutview<T>` to several shared `view<T>` parameters. They read the
same descriptor after argument evaluation. A typed window such as
`rows[cut..]` counts elements and retains their type. A call can read
`rows[..cut]` and edit `rows[cut..]` of one mutable view. Every window
must fit before the callee runs. Both returns restore the full descriptor
and retain completed writes. When several formals use one slot, including
projections of that slot, each formal and its
callees MUST leave the corresponding saved-word stack untouched.
To give a helper a separate stack, bind `other := rows[..]` and pass
`rows` and `other`. A returned loan keeps the parent borrowed. If
an `invoke` binds several fresh read-only view results to one place,
the last formal sets its value or vacancy.
[Example with a returned row](../../core/tests/integration/object_views/access.vive)

A reader that takes `view<T>` can also accept a whole `T[]` when
the scalar `T` admits every bit pattern. The call infers `T` from the
slice and lends its current range or a named subrange read-only.
A returned view keeps this loan live through its last use.
[Read a slice through a generic view](../../core/tests/integration/object_views/access.vive)

A synchronous call can borrow `T[N]` as a `T[]`. For
`view<T>` or `mutview<T>`, a C product lends one element, an array
lends its elements and a buffer lends its initialized elements. Every
scalar leaf must admit every bit pattern. A generic view of an array
infers the immediate element type, including through a type alias.
Specify `T[N]` as the element type to lend the whole array as
one object. A field reached through a shared reference remains read-only.
For `u8[N]`, byte formals can take the array or a checked
window. In `mark(edit packet.data, edit packet.tags, i)` the two edits
borrow distinct fields of one record. Refusal preserves any completed
writes. In [`split_pairs`](../../core/tests/integration/object_views/access.vive),
`first_to(rows[..cut], edit rows[cut..])` lends disjoint read
and write ranges of one buffer. A returned view keeps the backing
storage borrowed through its last use. A shared child allows other
readers of the parent. Finish using that child before
[lending the parent for edits](../../core/spec/examples/typed-call-bypass.vive),
even if the callee uses a different octet spelling.
[Core call rules](../../core/spec/SPEC.md#vc-005)

For example, `change(data[0,1],data[1,size],x)` lends the first byte for reading and the following `size` bytes for writing. The example starts with `abcd`. With `size = 4`, the caller skips the oversized window and the middle bytes still read `bc`. With `size = 1`, both windows fit. The callee writes `e` and then refuses on a second write past the end of its window. The caller now reads `ec`. [Checked octet loans](../../core/std/tests/byte_buffer/main.vive) · [Expected observations](../../core/std/tests/byte_buffer/check.py)

Core also admits a whole mutable parent alongside `view[offset,0]` in either argument order. The literal count proves the window empty. A count supplied in a word requires its own evidence even when its runtime value is zero. An offset equal to the parent length is valid. A larger offset takes the refusal exit before the callee runs. [Core byte windows](../../core/spec/SPEC.md#vc-005)

A Core provider may lend a read-only byte range to a private C leaf for one synchronous call, subject to a host grant for the declaring Core module. A frontend using that facility must preserve the exact view and its lifetime through both ordinary exits. A typed Core provider may also supply a quoted byte sequence to a synchronous read-only parameter, for example to keep a fixed pattern in the provider's source. The Surface scalar-0 external binding transports words and has its own argument grammar. [Core foreign byte inputs](../../core/spec/SPEC.md#foreign-byte-inputs) · [Core quoted byte arguments](../../core/spec/SPEC.md#quoted-byte-arguments)

#### Reading rows and advancing cursors

Logical frame procedures can use the byte-plane and cursor libraries directly. A plane checks the signed pitch between rows and distinguishes the logical bytes of a row from its readable padding. A cursor maintains the unread byte or bit interval of its input. Its declared `@data` descriptor must accompany it across calls.

For example, `invoke bit_cursor_open_be data 3 27 cursor ?` opens the half-open bit interval `[3,27)`, counting from the high bit of each byte. A 25-bit read refuses because the interval contains 24 bits. All 24 remain available, so the caller can read 11 bits from the front and the remaining 13 from the back. [Core row and cursor contracts](../../core/spec/SPEC.md#bounded-byte-positions) · [Framed parsing example](../../core/bench/bit-reader/cursor.vive) · [Vorbis setup parsing](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/vorbis/parser.vive)

#### Borrowing map entries and moving them out

An `Iter<K,V>` borrows a shared map view. Each step lends the original key and value. A caller can advance the iterator while retaining an earlier result because each result borrows the map. A `Drain<K,V>` takes the map and transfers ownership of one entry at each step. Finishing an empty drain returns the backing. A refused finish leaves the caller holding the drain. Closing early disposes of remaining entries when their types permit disposal. [Map iteration and draining](../../core/std/map.md)

An index or capacity supplied to a storage operation is read-only unless its place also serves as a destination. Reserving a buffer changes its backing. Moving a resident between sparse slots can change both stores. The numeric selectors retain their original values in either case.

#### Calling Core storage procedures

The following contracts apply when a frontend or provider uses the named Core operation.

| Core operation | Check before entering the operation | What the caller regains |
| --- | --- | --- |
| `buffer.shrink_to` | The caller must own the initialized buffer exclusively and end resident loans because the backing can move. | Every initialized element on either ordinary exit, with the old backing on refusal. [Buffer contraction](../../core/spec/SPEC.md#buffer-contraction) |
| `split.call` | Supply the root, cut and ordinary operands in one call. The cut must fit the initialized extent. | The same owner on either ordinary exit. An invalid cut refuses before callback entry. Forwarding must preserve the two disjoint child roles. [Core spelling and exit rules](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Forwarded client](../../core/bench/typed-slice-loans/lexical/forward_pair.vive) |
| `ranges.call` | Supply four endpoints relative to one parent. The callee receives two checked, disjoint half-open ranges in request order. | The original parent on either ordinary exit. This instruction belongs to the Core storage interface. [Admission and examples](../../core/spec/SPEC.md#validity-and-references) |
| `edit.call` | The index is relative to a mutable child or typed `mutview<T>`, or absolute in `slots<T>` or a fixed array. A vacancy, malformed view element or out-of-range index refuses before the handler runs. | The owner regains the element left by the handler on either ordinary exit. A failed selection drops the inputs consumed on refusal in reverse parameter order. The handler cannot publish fresh values on refusal. [Resident edits](../../core/spec/SPEC.md#two-mutable-children-of-one-buffer) · [Child bounds and refusal](../../core/spec/examples/storage-resident-edit.vive) |

In [owned_hash_map](../../core/std/owned_hash_map.vive), `invoke map_edit table key state args found ?` succeeds with `found = 0` on a miss without calling the handler. On a hit, the `map_edit_value<A,S,V>` binding receives the value, state and arguments in that order. Bind the policy in the module that defines the argument type `A`. Success returns `found = 1`. Refusal propagates without a result. On either handler exit, edits to the stored value, state and arguments remain visible. [Map example](../../core/tests/integration/objects/storage.vive)

For a typed mutable view, `edit.call(update_sample, rows, i, visits, mode)` passes a checked row snapshot and the caller’s state. Success and ordinary refusal write its updated fields back and preserve padding. A fault skips the row writeback. [Example](../../core/tests/integration/object_views/README.md)

`edit.call` can edit a resident of a fixed `T[N]` or an exclusive array field when `T` supports `copy` and `forget`. An index at least `N` refuses before invoking the handler. The handler retains the resident and its live inputs on either ordinary exit. Only success publishes fresh results. The checked worker exchanges the updated value back into the same cell. An eligible native worker lends the cell directly.

For `edit.call`, `split.call` and `ranges.call`, write the handler, store and coordinates explicitly. In `edit.call wire.extent box 0 wire.extent ?`, the first `wire.extent` names an imported handler. The last can read a grouped input with the same name. The store supplies the handler’s first resident or first two children. In the remaining places, `..` fills one contiguous sequence. It forwards required places by name and uses each optional scalar’s declared default, even if a local has the same name. Supply a position explicitly to override its default. A range covering a complete grouped formal requires the [same bound frame](#forward-named-places-and-select-continuations). Count individual members when positioning explicit slots. A logical caller can infer a fresh output’s type from the store and the other inputs. An explicit destination can rename that output. In a fragment, forwarded names refer to the fragment’s inputs and locals. Pass a named frame to the fragment as a `syntax` argument.

- `edit.call replace_at holder 0 .. previous ?` edits cell zero, passes `index` and `value`, and binds `old` to `previous`. [Editor example](../../core/tests/integration/objects/storage.vive)
- `split.call pick rows 1 .. x ?` passes the two children, forwards `index` and binds `item` to `x`. With the same handler, `ranges.call(pick, rows, 1, 2, 0, 1, ..) ?` selects the two ranges in the given order and names the output `item`. [Pair example](../../core/tests/integration/source_forms/logical_calls/windows.py)
- If `visit` takes two children, `delta` and `%State`, then `split.call(visit, rows, cut, seed, ..) ?` passes `seed` for `delta` and forwards `%State`. [Named frames and defaults](../../core/tests/integration/source_forms/frame_places/inputs.py)

`buffer.repeat dst count seed ?` initializes a vacant `buffer<T>` with `count` copies of a live, copyable `T`. The seed can require explicit disposal. Success sets both length and capacity to `count`. A zero count creates an empty buffer. Refusal leaves the destination vacant. Both exits preserve the count and seed, including floating-point bits. Named success and refusal edges are available.

Use `std.vector.fill_reserved` to repeat a value over a count,
or `std.vector.extend_to` to initialize only missing residents.
The [checked storage instructions](../../core/spec/SPEC.md#buffer-fill-range)
take an exclusive end. `buffer.fill dst first stop seed ?` allows
replacement, so the element must support copy and forget.
`buffer.extend_to dst stop seed ?` only requires copy.
Both instructions retain the seed. With parenthesized operands the
caller evaluates the bounds in order, then the seed once at the
buffer’s element type. An invalid range refuses without writing.
Effects of evaluating the operands remain.
In a statement or test, the unquoted instruction MUST keep
its meaning with spaced or parenthesized operands, even when `buffer`
names a module or a receiver. Write `` buffer.`fill`(...) `` or
`` buffer.`extend_to`(...) `` to call a procedure with that name.
[Seed from a covered resident](examples/reserved-fill.vive).

Inside a `split.call` or `ranges.call` callback, `child[..]` lends the initialized range of a `mutslice<T>` as a shared `T[]`. A shorter window such as `child[lo..hi]` uses ordinary slice bounds relative to that child. Bind the window locally or pass it to a synchronous helper. A synchronous helper with one leading `edit part:mutslice<T>` parameter can edit the residents of `child[lo..hi]` through `visit(edit child[lo..hi])`. The parent can also be a live `buffer<T>`. For two leading children, `visit(edit child[a..b], edit child[c..d])` lends both windows in argument order. They MUST select the same parent and meet the bounds and separation rules of [Core range grants](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child). Invalid windows refuse during argument preparation, before an explicit handler branch or transfer of a taken input. In a full frame each window inherits its parameter's mode. A local window binding still lends a shared slice. For a helper that edits the shared slice descriptor, bind the window first and grant an edit of the local descriptor. The view borrows the backing buffer. End the view and its derived references before a conflicting write. A provider can swap two residents at indices relative to the same child. If either index is invalid, the swap refuses before moving either resident. Completed exchanges and swaps survive a later refusal. A callback may split one child again with a cut relative to that child's start. Both descendant loans stay inside the callback. [Nested split](../../core/spec/examples/storage-nested-split.vive)

A generic worker receiving `edit child[lo..hi]` matches the element type of the exclusive child. An element of type `u16` can widen a `u8` input that shares its type parameter.

Saving a call such as `visit(edit child[lo..hi])` writes `window.call` with the computed offset and count. Reading the saved Core lends the same child and keeps the same refusal edge.

A helper receiving existing children directly can create a result on either ordinary exit. For example, `match try length(edit right, edit left)` can bind a fresh error result. A new split or window grant can refuse before the helper runs and cannot create that result.

A synchronous resident handler can visit the first, last or indexed element of a child, or visit its elements in either direction. Returning a mutable element reference or storing one between visits requires a separate Surface admission rule.

<a id="s-loan-001"></a>
<a id="s-loan-002"></a>
<a id="s-loan-003"></a>
<a id="s-loan-004"></a>
<a id="s-loan-005"></a>
<a id="s-loan-006"></a>
<a id="s-loan-007"></a>
#### S-LOAN-001 through S-LOAN-007 - Borrowing a resident for a match arm

An arm can receive a loan whose origin is a retained input. The binding is local to the arm. The lifetime of the borrowed storage depends on the declared origin. A caller can return the loan if its own contract admits that origin and the backing stays live.

<!-- vive:check -->
```vive
fn payload(src:bytes) -> body:bytes@src
  guard src.len > 0
  return src[1..]

pub fn omit_tag(src:bytes) -> data:bytes@src
  match try payload(src)
    ok(rest) => return rest
    err => return src
```

For a nonempty input, `rest` starts one byte into `src`. For an empty input the helper refuses, and `omit_tag` returns the original empty view. Both branches meet `data:bytes@src`. Returning bytes from a different input would violate that contract. [Rejected origin](../../core/tests/integration/compatibility/1.0/wrong-backing.vive)

A helper can advance an anchored iterator through an `edit` parameter while the same parent stays live. Distinct iterators can share a parent. Copying or moving a descriptor preserves its original backing. A temporary loan of a local resident cannot escape its backing's lifetime. End any conflicting loans before moving, editing or disposing of the parent.

On transfer out of a scope, preserve the loans required by the selected continuation and close the others before releasing their backing. A loop transfer leaves loans enclosing the target loop live. [Cleanup order](#s-owner-012) · [Earlier loan profile](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/spec/SPEC.md#s-loan-001)

<a id="vc-006"></a>
### VC-006 - Liveness is not validity

Liveness asks whether the backing still exists. Validity asks whether the fact the caller relies on still holds. Advancing a cursor can invalidate a row view even while the cursor stays open. Resizing storage, resetting an arena or changing a generation can invalidate a witness. The checker must track which operations invalidate each fact. Generation-checked keys identify their issuer and generation. A finite key space needs an exhaustion policy because permanent rejection of stale keys limits reuse.

The checker can preserve a fact across a helper call when the checked body establishes it on the relevant exit. For example, `insert_or_default` starts with an empty sparse table. Its helper inspects the table through a joined worker and attempts an insertion. Every refusal path preserves the original table, so the caller can still insert the default into the known vacant slot. A write before refusal invalidates that inference, including with a warm package cache. Package admission uses bodies in the same unit. Call summaries from other units carry no additional typing authority. [Insertion with a fallback](../../core/tests/integration/typed_modules/frame.vive) · [Core validity models](../../core/spec/SPEC.md#vc-006)

## Records, sums and generic code

<a id="vc-007"></a>
### VC-007 - Values compose their duties

A record contains all its fields at once. A sum contains the fields of one selected case. If a field owns a resource, whoever holds the aggregate is responsible for that resource. Destructuring transfers the active fields to the caller. Cleanup settles owning fields in reverse declaration order, including any temporaries acquired while building a partial value. The active fields also determine which backing storage must stay live. [Ownership and finalization](#vc-004) · [Loan origins](#vc-005) · [Nested owning products](#s-record-012)

#### Declaring and matching aggregates

In a typed procedure, write `record` for a product and `variant` for a choice of cases. The store example declares an item with a revision and a generic payload. A change either supplies a replacement item or requests deletion. [Typed store](../../core/tests/integration/typed_modules/store.vive)

```vive
pub record Item<T>
  revision:word
  payload:T

pub variant Change<T>
  Set item:Item<T>
  Delete
```

You can also put the cases on one line after `=`, as in `pub variant Change<T> = Set item:Item<T> | Delete`. Both forms number Set as 0 and Delete as 1. The case order also governs static iteration. Any trailing group of payload names takes the current `places:` type. Put `derive` after the last case or, for indented cases, on the header.

Supply each field once in declaration order. Here `Item<owner>` carries one owner in its payload. In the store's `round_trip` procedure, `Set(move item)` takes the entire item. Matching `event` transfers the item to `replacement` in the `Set` arm. The `Delete` arm has no payload to transfer.

```vive
event:Change<owner> := Set(move item)
match event
  Set(replacement) => item = move replacement
  Delete => goto no_value
```

A match must cover every case exactly once. Matching through a shared reference lends the selected fields. An anchored field inherits the variant's view. Only the defining module can construct an anchored alternative or open an anchored record's private representation. Callers can inspect a public variant's cases. The store's `search` procedure returns `Search<T>@map`, so the `Found` payload depends on the same map view as the search result. [Anchored search and lookup](../../core/tests/integration/typed_modules/store.vive)

In a typed procedure, `Tag(..)` binds the case's fields by their declared
names. One `..` can also fill the positions between explicit names, as
in `Tag(first, .., last)`. These bindings are local to the arm and follow
the same transfer or loan rules as an explicit list. A case with no
fields uses the bare tag.

In an indented logical procedure, `static for` can produce match
arms. Written and generated arms form one ordered list. Each arm
binds its own payload names. A variant match must cover the entire
declaration after expansion. An integer or byte statement may omit
the final default arm. [Generated arms](../../core/tests/integration/packages/queue/jobs.vive)

A record or variant can request `derive copy forget`. The checker derives each permission from the fields or case payloads. `mobile` requests permission to transfer the value to a worker. A type alias preserves its target's identity and permissions. If its body selects a type argument, record construction, field access and indexing use that argument. For example, given `type Id<T> = T`, `Id<view<u8>>` lends the same elements as `view<u8>`. Wrapping an opaque record in `Id` does not expose its private fields. Only the defining module can construct a private representation, and an opaque owner retains that module's authority inside aggregates generated elsewhere. A public contract retains its field and case types even when a type name is private to the provider. [Name visibility](#s-module-001) Native transport of an owner requires a separate export contract. [Core value duties](../../core/spec/SPEC.md#vc-007) · [Host admission](#vc-013)

<a id="records-and-outcomes-in-value-functions"></a>
#### Records and variants

Declare a product with `record Pair<T> left right:T` and alternatives with `variant Choice = Empty | Have pair:Pair<word>`. A by-value layout must be finite. Import `std.result (Result)` for the two cases `Ok` and `Err`. The [snapshot example](examples/outcome-match-value.vive) stores a pair in a named variant or in `Result<Pair,Code>`. Updating the original pair leaves the selected copy intact.

A tag selects the active payload and its duties. Do not read an inactive payload through a host binding. For an interface that always returns the same number of words, [match the value and return a word for each output](../tests/fixtures/match_results.vive). This adapter writes zero for a missing field. A refusal publishes no fresh output through a status-and-pointer export. [Compound payloads](#s-outcome-008) · [Record bindings](#s-record-001)

A [typed match](examples/record-match-value.vive) names its result type. [The same expressions with inferred local types](examples/match-result-inference.vive) select the same nested fields. Both evaluate the selector once and then only the chosen arm. In `run_effect`, a refusal while constructing the first field skips the second field and the statement after the match. The [native observer](../tests/component/test_record_match_value.py) checks the order and number of calls to `stamp`.

A match can run [with an owner live](examples/unchanged-scalar-match.vive), [inside a generic helper](examples/independent-scalar-match.vive) or [after the owner has been settled](examples/scalar-match-after-settlement.vive). In the first example, the arm name `held` refers to a scalar only in that arm. The outer `held` still refers to the resource. The [provider](examples/support/repack.vive) moves the same handle to a fresh output and consumes it in `finish`.

#### Generic arguments and interfaces

Typed procedures infer type arguments from the actual places when those types determine one consistent tuple. A vacant output with a declared type can supply a constraint. A parameter absent from every formal needs an explicit argument. For a typed procedure, `<...>` binds leading parameters in declaration order. The caller's type names keep their meaning even if a remaining callee parameter has the same name. Slot evidence and an interface receiver's associated types can determine the rest. Unresolved or conflicting arguments prevent selection. Core storage calls use the same prefix rule. A value-function scheme takes a complete tuple in `[...]`. [Core call requirements](../../core/spec/SPEC.md#vc-007)

An `interface` declares callable contracts. An `impl` supplies one coherent implementation for the interface and receiver type. Call a qualified member with a closed argument and type context. The selected implementation must preserve parameter modes, effects and outcomes. S0 resolves members without global instance search. Its grammar excludes user-defined operator overloading, higher-kinded inference and polymorphic recursion. The backend may share compatible bodies or specialize them within its budget while preserving the declared semantics and ownership. S0 includes named functions, structured spawned bodies and the specified closure forms. User macros, generators and reflective evaluation require language extensions. [Interface dispatch and closures](#vc-012)

#### Inline arrays, stable cells and indexed storage

| Storage | Access and transfer |
| --- | --- |
| `T[N]` | Holds exactly `N` initialized elements inline, where `N` is a positive constant. Pack and unpack transfer elements in index order. Lend one element or a bounded slice, exchange an element with a live place, or fill the array with copies of one value. Copying, forgetting, disposal and transfer to a worker each require the corresponding permission on `T`. |
| `cell<T>` | Owns one initialized value at a stable address. `cell.new dst item ?` moves the item into a fresh allocation on success. Allocation refusal leaves `item` live and `dst` vacant. `cell.borrow view src ?` lends a reference rooted in the cell or its incoming shared reference. `cell.take src dst` moves the value to `dst`, consumes the cell and frees its storage. |
| `slots<T>` | `slots.exchange_field table index field item ?` exchanges one field of an occupied product with a separate live item of the same type. It requires exclusive access to the table and permission to open the product. If the slot is vacant, both operands keep their values. Success preserves occupancy, the backing address and every other field. |

Indexing an array, buffer or slice reads a copy. Assignment such as `block.samples[index] = value` requires exclusive access and permission to forget the displaced element. Use exchange to recover the old value. A live loan prevents relocation of its resident. A successful storage resize preserves retained residents, and refusal leaves the original storage available. Growth, movement, compaction and disposal each follow the selected operation's contract on both exits. [Core storage operations](../../core/spec/SPEC.md#vc-007)

Use `&items[i]` to borrow a live element of an array, buffer or slice as
`&T`. A nested path such as `&rows[i].samples[j]` checks each index
once in order. An invalid index refuses before evaluating the next one.
The reference can be passed directly, bound to a local, or returned with
its declared origin. Write `row := &rows[i]` to infer the type of a
local reference or `row:&T := &rows[i]` to specify it. Byte views,
typed object views and `bytes[]` do not supply element references. [Borrowed packet](../../core/tests/integration/objects/packets.vive)

A cell can be neither copied nor forgotten. A live loan prevents taking or dropping it. Disposal and worker transfer require the corresponding permission on `T`. A box wraps a cell, so moving the box descriptor preserves the address of its value. [Box operations](../../core/std/box.vive)

A lending iterator keeps the collection borrowed. Each yielded reference retains its declared backing independently of the cursor. A consuming iterator transfers each extracted entry to the caller and owns the remaining entries. [Borrowed iteration](../../core/std/borrowed-iteration.md) · [Owning collections](../../core/std/owned-collections.md) · [Generic maps](../../core/std/map.md) · [Linked lists](../../core/std/linked-list.md) · [B-trees](../../core/std/btree.md)

#### C object layout and borrowed views

On a public product, `repr C` fixes the C object layout in declaration order. Fields can be fixed scalars, inline arrays or other C products. `align N` requests a power-of-two minimum alignment. Generated C checks the size, alignment and each field offset. Buffers and sparse stores preserve resident alignment through growth. [Objects and alignment](../../core/tests/integration/objects/README.md)

A generic parameter used in an object field, typed view or scoped callback argument must satisfy `cObject`. Substitution propagates the requirement through fields and calls. Unused parameters and opaque callback contexts impose no such requirement. The closed object resident must satisfy the public layout rules, which exclude private products, owners and borrowed descriptors.

`view<T>` and `mutview<T>` borrow a region with the object layout of `T`. Opening a view checks the byte offset and element count. For a nonempty view it also checks the resulting address's alignment. A mutable view suspends access through the parent. Reading checks the index and validates restricted integers and booleans, including in nested fields. Writing preserves padding. Native access copies bytes through typed temporaries in native byte order. Reference models aligned bases and little-endian storage. [Object views and native callers](../../core/tests/integration/object_views/README.md)

A live `mutview<T>` can lend a shared `view<T>` of the same element type to a call. For live octet inputs, `bytes` and `view<u8>` are interchangeable, as are `mutbytes` and `mutview<u8>`. Either mutable form can lend either shared form. A raw byte view infers `u8` for the element of a generic view. Indexing inside the callee uses the declared parameter type. If a writer shares a lender with another argument, [their ranges must be disjoint](../../core/spec/examples/octet-call-views.vive). A fresh destination requires the exact result type.

`view.project` can also expose the selected field as `bytes` or `mutbytes` in native object order. The selected object, including nested arrays and records, must have zero padding and admit every bit pattern. The source element is checked in full, including restricted siblings. A mutable byte loan requires a mutable source and retains the original parent.

`view.open` can expose the bytes of several elements when the entire
element type satisfies those representation rules. Start and count are
in elements of the parent. The result length is in bytes. Use
[`view_bytes` and `view_bytes_mut`](../../core/std/primitives.md#work-with-strided-rows)
to borrow the whole region. A returned byte view retains its typed origin.
The inferred `bytePlain` requirement follows the complete element type
through generic calls. For example, a C record containing `T` and `u32`
has no padding if `T` is `u32`. If `T` is `u8`, a caller that exposes
that record as bytes is rejected.

#### Keeping a host allocation alive

A private declaration such as `opaque record Pin dispose c unpin key:word`
calls a C function on disposal. Write `dispose via unpin` to call a
Vive procedure in a native package. It takes the current field values
as input words, returns no values and must complete cleanup even if
it refuses. If the worker needs default floating-point controls, cleanup
supplies them. Both exits restore the caller’s controls and retain accrued
exception flags. Only reached native dependencies need grants.

Write `dispose clobbers_fp c unpin` or `dispose clobbers_fp via unpin`
when later host operations must see control changes from the release.
The fields of one owner share the changes until the whole drop finishes.
If a fault interrupts `with edit`, live fields keep the owner's place
in the release order and share its controls, including the payload of
an open variant. A field transferred to the callee settles there.
A caller that requires deterministic controls then recovers its controls.
A worker doing deterministic arithmetic always restores its caller’s
controls. A callback borrowing controls cannot release an effectful owner.

A pin can be a field of an
ordinary record or a resident of an owning collection. Moving it
transfers the release obligation. Dropping the containing value, including
during fault cleanup, releases the live pin. Only the declaring module
can pack or unpack a pin. Field edits keep the pin live for disposal
with its current words, even on a fault. Explicit unpacking lets that
module return the obligation to the host. A borrowed view into the
allocation still needs its own lender. [Requirements and C signature](../../core/spec/SPEC.md#vc-001)
· [Worked example](../../core/design/packages.md#retain-a-host-owner)

#### Choosing a C allocator

Write `allocator c pool_alloc pool_free` after a product's representation and alignment. The symbols must be distinct C identifiers. The pair applies when an instance of that product is the direct resident of a buffer, sparse store, compactor or cell, including the cell in a box. An enclosing inline product inherits its fields' alignment and selects its own allocation policy. Erased descriptors, compiled workers and C state retained across calls carry the resident's allocation and release policy.

| Provider function | Contract |
| --- | --- |
| `void *pool_alloc(size_t bytes, size_t alignment)` | Return fresh aligned memory or null. The size can include sparse membership bytes, so the alignment need not divide the size. A refused resize preserves occupancy, values and capacity. |
| `void pool_free(void *data)` | Receive the original non-null pointer after initialized residents have moved or been disposed of. |

Both functions must preserve the floating-point environment, return without unwinding and support concurrent calls from workers. The declaring module's grant follows reachable storage across packages. Reference uses its logical allocator. [Allocation examples](../../core/tests/integration/allocators/README.md)

#### Calling a generic Core provider

The Core declaration interface reports a procedure's inferred requirements for keys, ordering, disposal, worker transfer and static calls. The scalar-0 connector submits concrete calls to Core through its existing annotations and calling conventions. Explicit Surface syntax for these generic requirements is a separate language decision. [Checked declarations](../../core/design/checked-declarations.md)

Core can bind a generic implementation to a nominal receiver and override particular type tuples. Its helpers infer ordinary arguments and select the bound procedure at compile time. A declaration query reports the methods the client must supply for a fixed receiver. If an exact override can change those duties, the query identifies the callable application for Core to check after specialization. A private forwarding helper can change while the public obligation stays fixed. Core checks the selected implementation and resource settlement across prebuilt packages. A provider can use checked `Ordering` internally and expose a scalar result. Declaration and binding of these Core policy methods belong to Core. [Static procedure bindings](../../core/spec/SPEC.md#static-procedure-bindings)

A conditional `dispose` duty includes an `ifFault` application. Surface's declaration reader preserves the procedure and type arguments. Core checks whether the selected callback can fault while a resident is live. A specialization whose reachable choices cannot fault discharges that conditional duty through forwarding. [Expected declarations](../../core/bench/static-methods/conditional-duties.json)

Each operation exposed to a Surface caller needs a qualified provider binding. The provider can use the following operations internally. Its public binding determines the available text, callback, collection and borrowed-result interfaces, and the scalar-0 host ABI.

| Core operation | Contract inside the provider |
| --- | --- |
| Sort a mutable child or select a rank | Use the declared element order. Each owning payload moves with its resident. [Slice ordering](../../core/std/slice_natural_order.vive) |
| Order a slice by cached keys | Dispose of keys or settle them explicitly before moving residents. Refusal during projection, scratch allocation or settlement preserves the original child order. [Cached-key calls](../../core/spec/SPEC.md#static-procedure-bindings) |
| Inspect or deduplicate a vector | Inspect through a shared reference. Deduplicate adjacent elements with a mutable predicate or projected key. For shared comparison, lend both current residents and settle discarded owners explicitly. Core checks custody and callback refusal. [Vector operations](../../core/bench/vector-dedup-by/README.md#direct-callbacks) |
| Convert or edit text | Use UTF-16 conversion and checked UTF-8 edits. [Text operations](../../core/std/coverage/TEXT.md) |
| Create a map or set with zero reserve | Start with empty backing. Later reservation or insertion can allocate or refuse. Requalify observable capacity, allocation and refusal histories for the concrete provider. [Collection operations](../../core/std/coverage/README.md) |
| Copy overlapping elements in an exclusive buffer | Check both extents before writing. Copy the original source bits, including `word`, `f32` and `f64` residents. The operation requires an element type that permits copying and forgetting. [Overlapping copies](../../core/spec/SPEC.md#scalar-buffer-copy) |
| Take a floating-point square root | Write `sqrt(x)` in a logical procedure or `fp.sqrt dst src` in Core. The input and result have the same precision. The scalar-0 expression grammar has no automatic lowering for this operation. [Core arithmetic](../../core/spec/SPEC.md#vc-007) |

#### Word vectors and deques

[std.vector](../../core/std/vector.vive) and [std.deque](../../core/std/deque.vive)
publish the generic workers. A word collection is a specialization of
`Vector<T>` or `Deque<T>`. A failed insertion preserves the owner and
returns its offered item. A successful pop transfers the removed item.

The vector's `dedup` keeps the first element in each adjacent equal
run. `resize_to` on a vector and `resize_words` on a deque preserve
the prefix and truncate or fill the tail. Growth reserves the added
space before appending. See the [queue client](../../core/std/tests/queues/lib.vive).

<a id="word-hash-set-facade"></a>
#### Hash sets

[std.set](../../core/std/set.vive) exports the checked `Set<K>`
operations. `try_insert` returns the offered key on refusal.
`insert_if_absent` consumes it and reports whether insertion occurred.
`replace` installs the offer and returns `Some(old)` if the key was
present. `take` transfers a removed key, and `erase` disposes of it.
A borrowed lookup keeps the owner live. See the
[collection policies](../../core/std/owned-collections.md) for iteration,
clearing and release.

## Tasks, observations and results

<a id="vc-008"></a>
### VC-008 - Scopes own child work

The parent keeps borrowed storage live until every started worker has joined. Writes before launch happen before the workers start. Each worker's writes happen before the parent continues after the join. The way the parent receives the results depends on the form of the call.

| What the caller needs | Form | What comes back |
| --- | --- | --- |
| Two procedure calls, each with its own success and refusal places | [`parallel` in a logical `fn`](#join-two-procedures) | A continuation with the live places from each worker, or both incoming frames if launch fails |
| Results from one or more children | [`scope`, `spawn` and `await`](#s-task-001) | A typed observation for each child, consumed inside the scope |
| Two jobs that can request cancellation | [`task_pair`](#run-jobs-with-cancellation) | A `TaskResult` for each job, or the original jobs if launch fails |
| A buffer of independent jobs | [`task_group`](#run-jobs-with-cancellation) | The unstarted jobs and results indexed by the original positions of the started jobs |

#### Join two procedures

Use `match parallel left(inputs) | right(inputs)` to bind both workers' exits. Prepare the left call, then the right. The workers join before the selected arm runs. Give each pair of ordinary exits and `unstarted` its own arm, in any order. Bind results just as in [a single call](#bind-the-two-exits-of-a-call).

A worker can borrow a byte view or a typed view. For two edits of one parent, write `match parallel mark(edit bytes[..cut], 1) | mark(edit bytes[cut..], 2)`. The parent evaluates the coordinates in argument order and lends the ranges together before launch. A shared cut or disjoint literal ranges establish separation. Failure to acquire the loans runs the caller’s refusal handler. If a worker refuses after launch, its sibling can still write. [Joined byte windows](../../core/std/tests/sync/results.vive) · [Typed record windows](../../core/tests/integration/object_views/access.vive)

In the [two-job example](../../core/std/tests/sync/results.vive), the parent calls `arm(move a, left) | arm(move b, right)`. Each job becomes either an `Accepted` or a `Rejected` resource.

| Pattern | Owners available in the arm |
| --- | --- |
| `ok(w), ok(v)` | `w:Accepted`, `v:Accepted` |
| `ok(w), err(f)` | `w:Accepted`, `f:Rejected` |
| `err(e), ok(v)` | `e:Rejected`, `v:Accepted` |
| `err(e), err(f)` | `e:Rejected`, `f:Rejected` |
| `unstarted` | `a:Job`, `b:Job` |

A refused launch leaves both named inputs in the caller's custody and disposes of computed owner temporaries in reverse order. If an input has no implicit disposer, bind it first and pass it with `move` so the `unstarted` arm can settle it. If preparing the right call fails, the left call's [computed owners](../../core/tests/integration/source_forms/logical_calls/results.py) also unwind. Edits during preparation remain visible. Once either worker starts, a fault cannot select `unstarted`.

The [explicit paint jobs](../../core/std/tests/sync/results.vive) use the same ordered preparation. Both byte windows open together. A saved cut remains shared across calls that edit unrelated places. If launch fails, both computed inputs are still live. On an ordinary worker exit, the caller releases the private copy and any unbound transfer the corresponding worker returned.

For explicit frame destinations, `invoke parallel left(frame) | right(frame) -> both, first, second, neither, refused` uses the table's row order. A two-label continuation, `if try`, `?`, `else` or `either` can group outcomes if the continuation accounts for the live places on every incoming path. Workers can recurse and can be lexical functions.

A total `fork` has no ordinary unstarted continuation. The Reference interpreter runs both workers of a total fork even when its launch policy would refuse a fallible `parallel`. For native total forks, serial fallback requires both workers to be isolated. [Core worker admission and launch behavior](../../core/spec/SPEC.md#vc-008)

#### Pass values and loans to workers

For `invoke parallel`, either arm can assert part of the
[derived cut](../../core/spec/SPEC.md#joined-workers-in-typed-storage).
In `invoke parallel left(edit rows[..], .., @tx) | right(edit x, @txn:left)?`,
the left worker receives the sending endpoint and the transaction.
The assertions leave each worker's storage positions unchanged.

- **Copy a scalar.** Each scalar read or by-value argument gets its own physical capture slot, including repeated names and literals. This applies even when the worker is certified read-only. Core scalars include booleans, octets, words, fixed or refined integers, `f32` and `f64`.
- **Copy a value.** The caller snapshots a copyable `val` input before preparing the next worker. The sibling can edit the original. In [`snapshot_point(4)`](../../core/std/tests/sync/results.vive), the first worker reads 4. Preparing the second call increments the original to 5, and the second worker adds 5 to it. The joined result is 410. A refused launch returns 5. When a copy needs explicit disposal, the caller drops it on any joined outcome or preparation refusal.
- **Lend a view.** The parent may lend live word spans, byte views, shared references and slices through the join. Overlapping readers are allowed. Workers can repeat the name of a shared span, byte or typed view, slice or reference, including a [local range](../../core/spec/examples/worker-tail-readers.vive). A lexical worker can also capture such a name. A worker expecting a slice or typed view can borrow an array or the initialized prefix of a buffer by name. Surface opens those whole ranges after preparing both calls. Each reader keeps the same backing and layout. In `invoke parallel`, write `_` for a mobile result the caller may forget. The result slot starts vacant on every visit, including inside a loop. Two local references can borrow the same shareable record, or a helper can read a slice and an element of the same vector. Neither worker may edit or take the shared place. Both loans can end on the unstarted path. A writable byte range must be disjoint from the other arm's accesses. [Two readers of one record](../../core/std/tests/sync/results.vive)
- **Move an owner.** Each transfer needs its own argument slot and a mobile value. A closure can move when all its captures are mobile. Captured places undergo the same checks as explicit arguments. [Resource transfer examples](../../core/bench/concurrency/mobile-buffer/README.md)

For shared references and slices, `sharedElement` requires every reachable field and element to support shared reads. For transfers, Core checks mobility throughout the representation. Both checks follow fields of records and variants and elements of arrays, cells, buffers and sparse slots. A resource or a type with restricted construction opts into immutable access with `derive share` and transfer with `mobile`. For example, `pub sealed mobile variant Reply<T> = Empty | Ready value:T` is transferable only when `T` permits transfer. `pub opaque mobile variant` also keeps case inspection in the defining file. Core still checks its fields. A type parameter with no resident field introduces no requirement. Opaque host storage, custom allocators, untyped owners and anchored positions are ineligible for shared reads.

Two byte windows can address disjoint payloads while using the same descriptor, which carries one auxiliary stack of saved words. Every worker receiving that descriptor and every selected callee must leave its stack untouched, including during save, restore, move and bulk cleanup. A worker may use its own private stack. A generic call can publish a `sharedBank` requirement for each shared argument. Core checks it at instantiation. A separately compiled worker reports which argument positions can have their stacks changed.

#### Restrict worker interactions

A worker must be free of reachable faults. Any reachable foreign provider must permit concurrent calls. For a generic call, the declaration query can publish `workerSafe` with the procedure's type arguments, or an opaque `selectedCall` for a private selection. Core checks the implementation selected by each concrete instance. Unrelated implementations have no bearing on that check.

Use `isolated invoke f(inputs, outputs)?` or `if try isolated invoke f(inputs, outputs)` to require isolation in a logical body. The callee must be worker-safe and free of protocol interactions, choices, external calls, native assembly, ambient operations and opaque host storage, including custom allocators. Core follows selected implementations through recursive calls. An open call can publish an `isolated` requirement on a procedure and its type arguments. The client that supplies the implementation must satisfy that requirement. Packages carry the result for opaque workers. A provider declared thread-safe can still block, so concurrent-call permission alone is insufficient for isolation.

A type argument used only to select a worker does not occupy a slot.
For example, an exact binding of `send<Grain>` to a pure, zero-input
worker can meet isolation even when `Grain` has a native disposer.
A helper that actually owns `slots<Grain>` cannot. This distinction
also holds for `send<Grain,T>` while `T` is open. Adding an unrelated
binding does not change this decision.

In a direct `invoke` without indexed edits, `input => result` occupies
one position. Evaluation reads the word before any later argument
edits it. For `invoke chroma_edge_flags(mode => edges)?`, the worker
receives a private word initialized from `mode`. Success writes its
final value to `edges`. The destination can also be a word field
such as `flags.edges`. Refusal skips this write. A fresh `edges`
has type `word` and is vacant on refusal. Other arguments keep
their usual effects on both exits. A named permission selects this
input by `mode`. Without parentheses, keep the staged word together
as in `invoke chroma_edge_flags mode=>edges ?`. [Staged results](../../core/spec/SPEC.md#field-snapshots-and-staged-results)

To permit particular interactions, name each effect, its input and optionally a field path. The permission covers that path and its descendants. For example, the key-value server allows the journal operation to write and synchronize `store.file` while the caller holds a guard. [Store guard](../../examples/durable-kv/service/server.vive)

```vive
permit[write@store.file,sync@store.file] invoke log.execute(store,view,req,response,n)
```

Keep each name or input number in one token, including in a provider’s
`effect`, `nowait` or `via` clause and in an interface worker binding.
A fragment can supply the whole name `sync` in `permit[action@fd]`.
Writing `permit[action nc@fd]` and supplying `sy` is a syntax error.
Write `permit`, `isolated`, `invoke` and `invoke parallel` where the
template selects the call mode. A parameter can supply the worker name.

Core spells the same bound `call.permit[write@0.file,sync@0.file]` before the callee and its arguments. Resolve the path after filling the frame and before capturing values. For `permit[sync@ctx.fd] invoke sync(ctx.fd, replace(edit ctx))?`, `ctx.fd` is the whole first input. The bound applies to the handle read before `replace` runs. The checker follows selected methods, callbacks and both exits. It rejects an unknown effect or resource and requires a worker-safe callee. For lock ordering, use the separate [deadlock check](#check-locks-joins-and-channels-for-deadlock).

Count each field of a storage frame as one position. A grant takes no
position. A scalar input and its writeback destination take one together.
If `%Pair` has two fields, `permit[sync@target] invoke flush(%Pair, target)?`
and `permit[sync@2] invoke flush(%Pair, target)?` select the same input.
If the frame also contains a member called `target`, the explicit input
takes precedence. Imported fields keep their declared visibility.

When input paths overlap, the longest matching path selects the slot.
For `invoke use(box.pair, box.pair.right)?`, `sync@box.pair.right`
selects the second input. Use `sync@0.right` for the field of the first.

#### Run jobs with cancellation

`task_pair` consumes two jobs on launch. After the join each job has its own `TaskResult<Value,Error>`, and either payload may own resources. An error requests cooperative cancellation. The sibling may already have completed when the request arrives. If launch is refused, the caller retains both jobs. [Task library and example](../../core/std/sync.md#return-both-typed-results)

`task_group` takes a buffer of mobile jobs implementing `IndependentTask`. Each isolated `run` callback consumes its job and produces a typed value or error. Workers claim jobs from the end of the buffer. Under the queue lock a worker reserves the result slot at the original job index. It then releases the lock, runs the job and fills the slot. An error requests cancellation. Workers stop claiming jobs when they observe the request, so a concurrent claim can still run. All started jobs have joined when the group returns. [Batch example](../../core/std/sync.md#schedule-independent-jobs)

If construction fails, the caller keeps the whole input. After successful construction the caller receives the unstarted prefix in the original buffer and a sparse result for each index in the claimed suffix. A failed thread creation can reduce the number of workers.

A logical procedure can reserve its own result slot in a fixed `destinations<T>` arena. Given `out:&destinations<T>`, `slots.claim(ticket,out,i)?` returns `ticket:destination<T>@out` for one vacant index. A fresh ticket inherits the element type and the exact view in lexical scope. Pass that view with the ticket. Settle it with `slots.fill(out,ticket,item)` to move in the result, or `slots.cancel(out,ticket)` to return the slot to vacancy. Both consume the ticket. If an expression in `slots.fill(out, ticket, make())` fails before the fill, the handler still owns the ticket. It can fill the slot or cancel the reservation. After every loan has ended, the owner uses `slots.finish(results,pool)` to recover readable sparse storage. A fresh `results` has type `slots<T>`. [Core loan rule](../../core/spec/SPEC.md#vc-005) · [Reserve a result slot](../../core/std/sync.md#reserve-a-result-slot)

<a id="s-task-001"></a>
#### S-TASK-001 - Scoped calls and observation

A `scope` can start with one or more launches. Each `name := spawn f(inputs)` binds an observation. An optional `foreground` call ends the launch list and runs on the calling thread. Ordinary statements following the list run after the join. Public callers need [spawn authority](#s-effect-001) for these launches. Without a launch, `scope` opens a lexical block with no `foreground` call or denial handler.

[Complete example](examples/tasks.vive)

```vive
fn square(x:word):word => x * x

pub fn norm3(a b c:word):word !{spawn}
  scope
    first := spawn square(a)
    second := spawn square(b)
    z := foreground square(c)
    x := await first
    y := await second
    return x + y + z
```

`norm3(2,3,6)` returns 49. A worker whose square overflows refuses. In either case the parent waits for every started worker.

| Stage | Behavior |
| --- | --- |
| Prepare | Evaluate the inputs of each call in written order, including the foreground, before any launch. Snapshot scalar reads, reserve loans and check window bounds and separation. An argument failure follows the caller’s refusal policy. Earlier explicit edits remain visible. |
| Launch | Start the children in order. A denial skips the remaining launches and the foreground. Once all launches succeed, run the foreground concurrently with the children. |
| Join | Wait for every started worker. Any worker refusal propagates to the caller, even when a later launch was denied. Otherwise a denial enters the optional `else` block following the scope or propagates if there is no handler. Earlier workers may have written to their inputs. |
| Continue | On complete success, expose the foreground results and the child observations. Returning a variant that represents an application error counts as worker success. [Example](../tests/concurrency/scopes/source.vive) |

**Results.** Use `await name` as an expression for one result. Bind several with `x,y := await name`, or write `return await name` when each result type matches its return slot. To widen a value, bind the tuple first and read the local. To read a child’s result twice, bind it to a local once and use that local. Keep backticks around a quoted keyword or hyphenated child name. A standalone `await name` consumes the observation and drops its results. The foreground binds its results directly. For a worker with no results write `foreground f(inputs)`. The [record example](../tests/concurrency/scopes/records.vive) matches ordinary worker errors separately from launch refusal.

**Lifetime.** Consume every observation exactly once on each ordinary path. Bind the results before a calculation that might refuse. Branches that rejoin must agree on which observations remain. Names expire at the end of the block. A child observation cannot be copied, passed to a helper, captured or returned. A fault unwinds eligible results after the join.

**Worker contract.** The same worker safety, sharing and mobility rules apply as for [two procedures](#join-two-procedures). Workers must retain their inputs and have no refusal payload. A lone child without a foreground can return a [mandatory resource](../tests/component/test_scoped_tasks.py). Bind it with `await` and consume or transfer it. With peers, successful results must permit disposal if a peer refuses or a later launch is denied. Use `match parallel` to transfer inputs, receive mandatory results from peers or bind independent refusal payloads.

<a id="s-task-002"></a>
#### S-TASK-002 - Disjoint mutable byte windows

Workers can edit disjoint windows of one mutable byte view. For a packed view, each cut counts complete cells in the declared layout. A worker may use a type alias for the view without changing the partition. When repeated names or integer literals connect consecutive windows, the calls can appear in any order. Children still launch in written order. The [partial partition](../tests/concurrency/scopes/partial.vive) launches a worker on `edit data[high..]` before one on `edit data[low..high]`. Neither receives the prefix before `low`.

An indexed array field can supply the same partition. For `rows[i].data` of type `u8[8]`, cuts count octets even if a worker interprets its window as `bytes<u16be>`. With `type Cell = bytes<u16be>`, a cut on `rows[i].data.Cell` counts two-byte cells. Over a writable byte view, `data.Cell[..n]` and `edit data.u16be[n..]` share the same layout and split at cell `n`. The layout name is resolved where the operand was written. If any window needs an edit, the workers share the [first selection](#lending-bytes-to-a-call).

In the [nested example](../../core/tests/integration/source_forms/logical_calls/windows.py), passing `grid[i].rows[j].left` and `grid[i].rows[j].right` to separate workers acts like opening `grid[i].rows` once and selecting the fields from that array. An intervening edit to `i` leaves this array fixed. An edit to `j` changes the index for the first cut of `right`. Later cuts of `left` keep its original index. If one worker combines that cut with a new sibling field of the same row and edits either one, the sibling uses the held index. Fields already opened in separate jobs keep their respective selections. If they hold different indices, the new sibling uses the index of the first such field in the worker’s declared input order. Use a different subscript name, as in `grid[i].rows[k].middle`, to select that field independently.

All cuts are checked before dispatch. Adjacent windows can share a cut of a named integer type. Editing the cut forces the next window to read its new value. Empty windows are valid.

Shared readers can overlap. Several workers can read the same prefix. Readers starting at one cut can have different lengths. When a writer follows, leading readers fit before its cut. Later readers fit before the next cut or the end of the view. Other workers can launch between these readers. The [packed reader example](../tests/concurrency/scopes/readers.vive) launches two pairs of readers and edits the remaining cells in the foreground.

For a six-byte view with cuts 1 and 3, the [three workers](../tests/concurrency/scopes/partition.vive) paint one, two and three bytes. Denying the third launch still leaves the first three bytes painted. Reversing the launch order changes which bytes have been written. A reversed interval refuses before any worker starts. [Launch and partial-write tests](../tests/component/test_scoped_tasks.py)

#### Evidence for earlier task profiles

The [scalar pair](../tests/concurrency/scalar-pair/README.md), [ordered holdout](../tests/concurrency/scalar-pair/ORDERED.md) and [qualification](../tests/concurrency/scalar-pair/QUALIFIED.json) cover the two-worker profile, including a Linux `EAGAIN` launch refusal. Separate fixtures cover [joined propagation](../tests/concurrency/joined-propagation/QUALIFIED.json), [Result workers](../tests/concurrency/result-workers/QUALIFIED.json), [mixed widths](../tests/concurrency/result-workers/STATUS.md#mixed-width-workers), [two mutable windows](../tests/concurrency/disjoint-byte-workers/QUALIFIED.md) and [imported workers](../tests/concurrency/disjoint-byte-modules/QUALIFIED.md). Each receipt identifies its own inputs and observations. [Original counts and revision history](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#tasks-observations-and-results)

#### Candidate extension for stored observations

Storing a task observation in a collection remains experimental. The scope would need to own every job and settle every unobserved result on error or cancellation. See the [draft proposal](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/spec/SPEC.md#candidate-extension-for-stored-observations).

## Cancellation and quiescence

<a id="vc-009"></a>
### VC-009 - Cancellation is a protocol

A cancellation token lets one participant ask another to stop. `cancel_new` creates a mandatory `Cancellation` handle. All its clones see the same request. Once set by `cancel_request`, the request stays set. A worker can use `cancel_check` to take its ordinary refusal path and run cleanup. Release each handle with `cancel_release`. A blocked I/O call may continue until its provider returns. The completed join tells the caller that the worker and its cleanup have finished. [Worker example](../../core/std/tests/sync/stop.vive)

#### Recover a shared value

A `SharedRoot<T>` owns recovery of a mobile value. Locking exchanges a `Shared<T>` handle for the exclusive payload and a mandatory guard that stays on the locking thread. Unlocking consumes the guard, publishes the payload and restores the handle. The unlock synchronizes with the next successful lock on the same cell. Closing a root while any handle or guard is live refuses and leaves the root intact.

Use `shared_with` for an isolated callback. Both ordinary exits preserve edits, release the lock and restore the handle. For a host interaction inside the critical section, use an explicit guard. A [restricted call](#restrict-worker-interactions) can bound the permitted interactions.

`AtomicWord` loads, stores, exchanges, strong compare-and-exchanges and fetch operations are sequentially consistent, as are cancellation requests and checks. Word arithmetic wraps modulo 2⁶⁴. The trusted C11 and pthread provider implements these synchronization operations on native targets. The Reference interpreter cannot execute this provider. [Synchronization API and memory ordering](../../core/std/sync.md)

#### Release storage after an external operation

A driver can distinguish a cancellation request, its acknowledgement, completion of the target operation and quiescence. Backing must remain live while a kernel, device, callback or peer can access it, including after a timeout. Correlation tags remain reserved until the driver can safely retire the event identity.

A cleanup shield, deadline, abort fallback or transfer to a recovery owner requires an admitted policy. Long-lived service owners must declare how shutdown or recovery works. The policy can keep a resource valid throughout a wait without guaranteeing that the wait ends. [Pending-read protocol](../../core/std/resource.md#joining-an-outstanding-read)

![An obligation moves through success, refusal or pending recovery without disappearing](../../assets/spec/obligations.svg)

## Communication and synchronization

<a id="vc-010"></a>
### VC-010 - Protocol safety and progress are distinct

A channel contract specifies the payload type, capacity, custody of its endpoints and permitted operations. A send transfers a non-copyable payload only on the declared outcome. Publication requires stable payload storage and the library's release/acquire ordering. Permission to share a payload follows its type and reachable fields, even when it fits in one word. [Core channel operations](../../core/spec/SPEC.md#vc-010)

When Surface selects a Core network profile, it MUST preserve its admitted endpoint and progress guarantees. The reliable network checker covers finite, straight-line networks of single-producer, single-consumer channels with capacity one. An analysis of actors, recursive networks or distributed peers needs its own assumptions and checking budget. Static concurrency checks concern the program's permitted interactions. Parallel compiler checks and runtime scheduling each need their own evidence.

#### Check locks, joins and channels for deadlock

Declare `fn run [deadlock_free](...)` in a framed procedure or `proc run deadlock_free in ...` in Core to require that the modeled interactions cannot deadlock. Implementations inherit the promise from their method or shared module declaration. The checker explores lock, join and channel interactions, including refusal, launch failure and cancellation. It declines unresolved waits, potentially circular lock orders and blocked channel cycles. Schedule exploration is opt-in. The guarantee depends on the provider contracts and model assumptions. Termination, starvation, unchecked peers and arbitrary OS waits lie outside its scope. [Provider contracts and proof assumptions](../../core/std/sync.md#resource-scoped-calls)

The separate Core `JoinPlan` study at `08ad40e` covers heap-only workers and four continuations. Its recombination rule assumes both child exits can be represented in one valid world. Its result is limited to that model and premise. Ordinary Core fork observes the conjunction of its two child results. For the implemented Surface worker calls and their five continuations, see [VC-008](#vc-008). [JoinPlan study](../../core/design/protocol-obligations/fork/README.md)

## Libraries and resource protocols

<a id="vc-011"></a>
### VC-011 - Libraries declare the protocol once

A resource library declares what its handle owns, the states in which each operation is legal and who owns the handle on each outcome. The contract identifies backing storage, access, dependencies, validity, mobility, terminal or recovery actions and host assumptions. A new primitive protocol needs the Core model and the preservation, interference and partition laws required by its admission path. Ordinary libraries reuse those primitives. Applications use functions, records, sums, scopes and containers without restating the protocol graph at each call.

#### Publish or recover an unfinished object

A framed library can keep an unfinished object in a private `resource Draft`. The publisher's signature `take draft:Draft -> result:Handle ! draft` specifies two outcomes. Success transfers the completed handle to the caller. Refusal returns the draft with its partially initialized fields. Call the publisher directly to recover the draft. To discard the draft on refusal, bind the publisher to `publish_pending<Draft,Handle>`, bind a procedure that consumes the draft on either exit to `discard_pending<Draft>`, and call `publish_or_discard`. [Construction guide](../../core/std/resource.md#constructing-an-object-before-publishing-it) · [Core ownership contract](../../core/spec/SPEC.md#vc-011)

#### Preserve phase and instance identity

Two states such as `Pending` and `Ready` can have identical fields and permit different operations. Core's nominal type equality preserves all type arguments, including phantom phase arguments nested in other types. Its pending-read library uses two distinct `ReadJob` phases with the same layout. Type equality and call admission cover those nominal identities. A Surface lowering that needs phase-dependent finalization or instance tracking must use a Core library that checks those obligations, or reject the program. [Pending-read example](../../core/examples/resource/pending-read.vive) · [Core obligation study](../../core/design/protocol-obligations/README.md)

A structural System frame state records which places are occupied. Core rejects duplicate explicitly named layouts within one frame, including field reorderings. One explicit alias for a full or empty layout is legal, as is raw cleanup. A connector that erases the phase into such a layout loses the distinction required by the protocol.

#### Copy a file and close both streams

The [OS library](../../core/std/os.md) returns a `Stream` only when `os_open` succeeds. `os_close` consumes it on either exit. This [copy procedure](examples/files.vive) accepts two paths and a block of scratch space. Mode 3 creates a new file and refuses if the destination already exists.

<!-- vive:check -->
```vive
import std.os (os_open, os_close, os_read, os_write_all_at)

pub fn copy_file(input output:bytes, edit block:mutbytes) ! error:word
  if block.len == 0 fail 22
  invoke os_open input 0 src error ?
  invoke os_open output 3 dst error else close_src
  while true
    invoke os_read src block n error else close_both
    if n == 0 break
    invoke os_write_all_at dst block 0 n error else close_both
  invoke os_close dst error else close_src
  invoke os_close src error ?
  return

  close_both:
  invoke os_close dst ignored_dst either
  close_src:
  invoke os_close src ignored_src either
  fail
```

Empty scratch space refuses before the first open. After a read or write failure, the procedure closes the destination and then the source. It preserves the first error and can leave a partial file. A caller that needs atomic replacement must arrange it separately. The native host grants access to `std@1/os.vive` and trusts the POSIX adapter and OS to honor their declared results.

A serialized descriptor for a family of protocol states remains a proposal. It would name the legal transitions, custody on each exit, terminal or recovery policy, backing, mobility and host assumptions.

The [SSH lifecycle contract](../../docs/vive/07-resources-and-ssh.md#ssh-lifecycle-contract) is a required worked example. Its original notation records the research design.

## Modules, effects and interfaces

<a id="vc-012"></a>
### VC-012 - Public contracts are closed

A caller must be able to check a call using the declaration that the defining module exports. That contract identifies the types, access modes, loan origins, effects and duties on each exit. `pub` exposes the contract to importers. The defining module controls its private declarations and the operations that construct or finalize its resources. [S-MODULE-023](#s-module-023) applies these rules to each selected procedure, including calls across source forms and package implementations.

| What does the caller need to know? | Rule |
| --- | --- |
| Which declaration does this name select? | [Qualified imports and forwarding](#s-module-001) |
| Who holds the backing or owns a returned field? | [Borrowed inputs](#s-module-006) and [owning results](#s-module-012) |
| What may a replacement require or guarantee? | [Package promises](#preserving-a-package-promise) and [spawn authority](#s-effect-001) |
| How is the implementation selected? | [Methods and associated types](#methods-and-associated-types), [dynamic dispatch](#choosing-a-dynamic-implementation) and [lexical captures](#capturing-places-in-a-function) |
| What does a checked edit cover? | [Declaration queries](#inspecting-a-checked-declaration) and [provider-bound edits](#provider-bound-editor) |

#### Resolving an imported name

<a id="s-module-001"></a>
<a id="s-module-002"></a>
<a id="s-module-003"></a>
<a id="s-module-004"></a>
<a id="s-module-005"></a>
**S-MODULE-001 through S-MODULE-005 - Qualified modules and forwarding.**
An ordinary import binds names throughout its file. In a standalone
program, named modules resolve under the entry directory. A quoted
path resolves relative to the file containing that import. A file can
declare its module once on any top-level line. A file containing just
the header is also valid. An indented catalog entry named `module` remains
data. A named import must agree with the header if one is present.
Module names and import qualifiers accept keywords and backtick-quoted
names, as in `` import scope as `my-scope` ``. Packages use their
[manifest bindings](../../core/spec/SPEC.md#package-contracts).

| Declaration | Where the loader looks | Names available in this file |
| --- | --- | --- |
| `import math.units as u` | `math/units.vive` under the entry directory | Public members such as `u.check` |
| `import "units.vive" as u (check as accepts)` | Beside the importing file | `u.check` and `accepts` |
| `pub import std.result (Result)` | Installed library | `result.Result` and `Result`. Clients can also select `Result`. |

In a source graph captured for editing or export, a dotted standard
import has the same logical path at any depth. A quoted path keeps
its own binding for freshness checks, even when it selects the same
installed file. A [source context reply](../EDITING.md) reports each
redirected import in `redirects.local` or `redirects.library`, with its
target relative to the requested path’s parent.

A selection or re-export preserves the defining declaration. A variant
keeps its case order. A procedure keeps its labels, modes, defaults,
result types and required authority. To bind an argument to a constant
or change how an outcome is handled, publish a wrapper with `pub fn`.
[Selection rules](#resolve-names-and-bind-foreign-procedures)

A public callable may carry a type private to its provider. A client
can pass that value to another procedure expecting the same type.
It cannot import the private name or substitute a distinct domain
with identical bounds. To let clients name the type, publish it or
a public alias. This grants no access to an opaque representation.

For example, [`parity`](../../core/tests/integration/compatibility/1.0/parity.vive)
declares a private `Digit` and imports `odd` from
[`complement`](../../core/tests/integration/compatibility/1.0/complement.vive).
In turn, `complement` imports `digit` and `even`. It passes the
result of `digit` to `even`. The two calls agree on the type without
introducing the name `Digit` in `complement`. An input of 10 refuses
at the conversion, before either recursive call.

#### Passing borrowed inputs across modules

<a id="s-module-006"></a>
<a id="s-module-007"></a>
<a id="s-module-008"></a>
<a id="s-module-009"></a>
<a id="s-module-010"></a>
<a id="s-module-011"></a>
**S-MODULE-006 through S-MODULE-011 - Imports over borrowed memory.**
A helper can borrow a whole input or a window under the declared
access mode. A window checks its extent before the call. The caller
retains the backing. An earlier write remains visible on refusal.
When the helper returns a loan, its origin identifies the backing
the caller must keep live.

The [range lookup](../tests/modules/composition/resident-provider.vive)
returns `value:&word@map`. The query can go out of scope after the
call. The map must remain live and cannot be edited until the loan
ends. [Follow two lookups](../RESOURCES.md#follow-two-owners-through-a-lookup)

#### Returning owners across modules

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
**S-MODULE-012 through S-MODULE-022 - Owning results across modules.**
A call may return a resource, a product containing owners, or an
alternative whose active fields contain owners. Opening the alternative
transfers those fields. Each owner retains its defining provider and
disposal permissions. Publishing the type gives clients no extra
authority over its private fields or finalizer.

Arguments evaluate in source order. An edit in a later argument leaves
an earlier scalar read unchanged. If an argument produces an owner,
the caller holds it until the enclosing call takes it. A later refusal
must settle every outstanding temporary, including the active fields
inside a product or alternative. If an owner lacks an implicit
disposer, keep it in a named place and handle refusal with its
terminal operation. [Nested call example](../design/owning-call-arguments.md)

Source visibility, host transport and native authority are separate.
A public wrapper can settle its owners and return a copyable result.
At a native boundary the selected entry must fit its ABI, and the host
must grant any reached foreign provider. [Box library and native disposal](../design/owning-module-contracts.md) ·
[Export rules](#vc-013)

#### Preserving a package promise

Set `contract = "api.json"` under `[package]` to pin selected public promises. A pinned `signature` MUST preserve the reviewed input group and its defaults. A pinned `template` MUST preserve the reviewed public fragment or declaration family, including its ordered parameters and their binding modes, defaults, declared control effects and referenced layouts. A pinned `type` MUST preserve the exported type, including each public alias’s declaring name and resolved target, visible field names and order, constructor defaults, case payloads, reachable layouts and the `permissions` of types the caller cannot construct. Pinned `referencedTypes` MUST preserve the unnamed types of procedure slots even if those types gain public names. A replacement MUST preserve public labels and defaults, the declared frame, exact loan origins and exit duties. It may weaken its requirements or strengthen its guarantees. These promises cover generic requirements, permitted effects and provider authority. A stored owner’s inferred read permission survives an object-only import. A pinned permission must cover every type substitution it previously allowed. The editor and compiler enforce the same package contract. In a value-compatible frame with input `x` and fresh word output `y`, the exits `ok(x,y) err(x)` and `ok(=,y) err(=)` both retain `x`. A call can omit its ordinary refusal path only when every possible implementation permits it, including replacements for a default. [Package contracts](../../core/design/packages.md#pin-a-public-promise)

A receiver or parameterized interface binding that forwards type
arguments to a worker MUST select the same implementation as an
ordinary call with those arguments. Resolve the worker in the scope
that defines the binding. An exact binding for the outer tuple still
takes priority. A compiled supplier MUST retain the choices it relies
on at both steps. Check those choices against the final bindings when
combining suppliers.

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

A reviewed type includes public parameterized alias applications in readable
fields and reachable aliases. The declared supplier and the resolved type
are both part of the public interface.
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

For `bytefields`, `type` MUST preserve the
extent and ordered list of field names, offsets and byte formats.
`type.name` MUST identify the defining layout through reexports.
For a `packed` declaration reachable through the pin, `packet` records
each field’s format and any fixed offset.

For a nominal type or alias, `type.name` MUST identify the supplier and
original label. A nominal has the same qualified name in an alias’s
`resolved` type and as a key in `referencedTypes`.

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

For an integer parameter, the package contract records requirements on its type, carrier and bounds. The promise covers each distinct goal and the set of default selections it depends on. A replacement may relax a type requirement or limit it to fewer callers. A pinned integer or floating type already permits copying and forgetting. Integers are also keys, and every key supports ordering. The archive carries the generic body so a client can check each concrete instance, including instances at domains private to the client. [Inspect and pack an integer procedure](../design/private-domain-generics.md#import-an-integer-procedure)

A call summary can say that an index fits a particular view and width on a named exit. A caller can reuse the fact only on that edge while the index and extent remain valid. The optimizer validates each proposed removal against the transformed access. Without a valid proof, the access keeps its ordinary check. Type admission is independent of these summaries. [Bounds checks in the optimizer](../../core/design/loop-optimizer.md#when-a-check-can-disappear)

#### Declaring spawn authority

<a id="s-effect-001"></a>
**S-EFFECT-001 — Spawn authority.** A public `fn`, `proc` or method that can launch Vive workers MUST declare `!{spawn}`. Write the bound once, after the result and refusal clauses, before an expression body or provider binding. For example, in `pub fn pair(take a b:Job) -> x y:Value ! a b !{spawn}`, `! a b` returns the jobs on refusal. The separate `!{spawn}` authorizes launch. An inline body keeps the same implicit result with or without the authority bound. A [packed-byte map](../../core/spec/SPEC.md#packed-byte-maps) follows these rules as a generated procedure. Write its bound last.

| Declaration | Spawn requirement |
| --- | --- |
| Public, no annotation | The declaration grants no spawn authority. |
| Private, no annotation | Infer authority from the body and the checked call graph. |
| `!{}` | The body and its callees must require no spawn authority. |
| `!{spawn}` | Every caller needs spawn authority, even when this implementation never launches. |

A launch in `scope`, `parallel` or a total Core `fork` requires authority. The requirement follows recursive calls, providers with Vive callbacks and method bindings. Selecting a concrete implementation that needs less authority preserves the bound on calls through the method. Calling that implementation directly uses its own contract. A public method that grants no authority cannot bind an implementation that needs it. A missing grant reports `S_EFFECT` at the declaration.

Imported and forwarded declarations retain their public bounds. A fixed package promise can shed a spawn requirement. Adding it changes what existing clients are allowed to call. [Core authority rule and proof](../../core/spec/SPEC.md#worker-launch-authority)

[Worker admission](#vc-008) still checks capture permissions, separation, provider thread safety and joining. Spawn authority says nothing about wait behavior, freedom from deadlock or effects internal to a native provider. Additional source effect names are experimental.

#### Methods and associated types

An interface declares methods and associated types. The first input is `Self` or `&Self`. The receiver's module owns the implementation, or the interface's module does for a primitive receiver. Each implementation supplies every member exactly once. The receiver fixes the associated types in declaration order, including output types absent from the inputs. A transparent receiver alias fixes the same types. For example, if `Decode.get(x)` yields a `u8`, `word(Decode.get(x))` widens that result after the call. After substitution, target and method must agree on types, by-value copying, both exit masks and loan origins. A method promising read access cannot select a target that needs edit access. Specialization checks the selected static requirements.

A concrete receiver supplies the associated types declared by its
implementation. For a `u16` result, `word(Read.get(&p) +% 1)`
adds at that width before widening. With `methods Read.get`,
`word(p.get() +% 1)` does the same.
[Executable cases](../../core/tests/integration/callable/check.py)

If a receiver fixes `Price` to `u16`, a `Price` argument widens
a `u8` read to `u16`. For a Boolean `p`, fresh arithmetic such
as `p ^ false` also uses `u16` there, even through a shared loan.
For an `Item<Price>` argument, `Item(.(n))` checks that `n` fits
in `u16`. A stored `Item<u8>` keeps its type.
[Executable case](../../core/tests/integration/source_forms/logical_calls/results.py)

A receiver whose type is a procedure parameter stays
generic even if a nominal with the same name implements the interface.
If the operands and result leave an associated type open, supply the
type arguments in declaration order, beginning with `Self`.
For example, `Read.get<P,u16>(item)` supplies `u16` for receiver `P`.
[Method selection](../../proofs/lean/ViveProofs/CoreSyntax/Import/Methods.lean)

Use `pub interface` to export a contract. Name its associated types in
angle brackets, in declaration order. Each indented `fn` declares one
method. Its parenthesized inputs may span lines. Associated names, method names and the implicit `Self` must be
distinct. The declaration needs at least one method.

Backticks can enclose a contract name, an associated type, a method,
or a dynamic descriptor name. For example, ``methods Reader.`get-item` as fetch``
selects the method implemented by `` `get-item` = pick `` in the receiver’s
`impl`. An open interface still requires method names without hyphens.

```vive
pub interface Accumulate<Item>
  fn push(edit self:Self, item:Item)

impl Accumulate<word> for Total
  push = add
```

The caller writes `Accumulate.push(edit total,n)`. Each receiver fixes
one associated-type tuple. With `import accumulate as lib`, write
`impl lib.Accumulate<word> for Total`. The binding refers to the defining
interface under every visible alias. Selecting `Accumulate as Writer` grants
`Writer.push` in logical and physical calls. If `bridge` re-exports
`Accumulate as Writer`, then
`pub import bridge (Writer_push as send)` publishes that method as `send`
with the original dispatch. Selecting a procedure as `Writer_push` alone does not
introduce an interface named `Writer`. If the interface is visible,
declaring or importing a value type or a different worker as `Writer_push`
is a conflict. A selected byte layout can share the method name. A further
re-export of that name carries both the method and the layout.
A private interface and its implementations stay in the declaring file. [Worked examples](../../core/std/accumulate.md)

A shared input group follows the interface name and associated names,
as in `interface Reader<Item>(self:&Self)` or `dynamic Sink(..Context)`.
It follows the same [declaration rules](#share-input-declarations) as a
named input group, including splices of earlier groups.
[Parser proof](../../proofs/lean/ViveProofs/Parser/Frames/Members.lean)
Each method takes those inputs first, in the declared order and modes.
The shared names are in scope for result origins such as `@self`.
The complete method must have distinct input names. An implementation
receives the complete input list. With `fn read(step:word=5):Item`
under that Reader, `Reader.read(&r)` supplies 5 and
`Reader.read(&r, 3)` supplies 3.

A generic implementation such as `impl<T> Read<T> for Cell<T>` applies the receiver constructor to all implementation parameters in order. Associated types can depend on those parameters. Targets correspond by parameter position. Generic and concrete implementations must be disjoint. After alias resolution, sibling methods must agree on the receiver and associated-type domain. The interface query reports the ordered members and method families.

A receiver call `pair.advance(n)` supplies `pair` as the first input. The file can select a declaration with `methods steps.increment as advance` or `methods Counter.advance` when `Counter` is an interface. A comma separates selections. Without `as`, the last component of the selected name becomes the method name. An unknown, inaccessible or repeated selection is an error at the directive, even if unused. The file that supplied the method name controls the selection. In a template, a literal `row.advance()` uses the template's selection even when the caller supplies `row`. Supplying `advance` through a syntax parameter uses the caller's selection. Forwarding or indexing the receiver preserves that choice. It takes precedence over any inherent method and fixes the declaration before type checking. An incompatible receiver is an error. [Selection proof](../../proofs/lean/ViveProofs/CoreSyntax/Import/Methods.lean) · [Imported receiver tests](../../core/tests/integration/packages/import_methods.py)

The file that supplied `row` also determines whether it is a module
qualifier. If the template imports `steps as row`, a literal
`row.advance()` requires an export from `steps`. If the template uses
a local receiver named `row`, an import with that qualifier in the
client leaves the receiver call unchanged.

Without a selection, a [dynamic receiver](#choosing-a-dynamic-implementation) or an interface-typed closure supplies the methods of its declared contract. A nominal type `Pair` can have an inherent procedure `Pair_advance` declared by its owner. A shared reference or transparent alias uses the same nominal identity. Re-exporting the type with `pub import layout (Pair as Row)` preserves its public inherent methods. A caller can use `row.advance(n)` without a separate import of `Pair_advance`. If an inherent procedure is private, a literal method name supplied by its defining file can still call it from an exported template. A helper in the caller, a procedure named after an alias and an additional interface implementation cannot change this lookup. A module qualifier or a reserved instruction such as `owner.grow` keeps its meaning.

With `methods Accumulate.push`, a generic helper can write `state.push(n)`. The qualified call is `Accumulate.push(edit state, n)`. Explicit type arguments in `state.push<Total, word>(n)` specialize the selected procedure. Otherwise Vive infers them from the receiver, its associated types and the arguments.

The receiver can be a named place or a path through fields and indexed elements. Parentheses distinguish a method from a field read. In `rows[next()].advance(n)`, the caller evaluates `next()` once before `n`. An `edit` first input requests exclusive access. A shared reference input borrows the place or passes an existing shared reference through. Both obey the ordinary loan rules. To transfer the receiver, name the function and pass `move` explicitly. [Imported methods and returned loans](../../core/tests/integration/callable/client.vive)

#### Choosing a dynamic implementation

**Closed alternatives.** A bodyless `impl` delegates to an ordinary
variant’s payloads. Each case must have one payload that implements
the interface with the same associated types.

```vive
variant Op
  Sum total:Total
  Max largest:Largest
impl Accumulate<word> for Op
```

Each method dispatches through an exhaustive checked match. A shared
receiver lends the selected payload. An owned receiver restores its
case on each exit that retains it. The same variant can delegate
multiple interfaces. Generic delegation substitutes the variant’s
type arguments in its payload types. Aliases and compiled packages
preserve the defining identities and required generic bodies.

**Inline receiver contract.** Indent the method signatures under
`dynamic Reader` to declare its interface and bind `dynamic Reader = Reader`.
The same visibility applies to both declarations. In an inline open
contract the first input defaults to `&Self` by position. An explicit
type or a named place type takes precedence. A vacant `&T` or
`T[]` with an omitted origin borrows from that first input,
including when an alias supplies the result type or another input
is borrowed. The frontend resolves the type before applying this rule.
It checks explicit origins and slot modes as declared. Use a separate
named interface to fix associated types on an open receiver.

**Open host table.** `pub dynamic Decoder = Decode<word>` fixes the associated types and leaves the implementation to the host. Each method takes `&Self`. An input of type `&Decoder` borrows a host-created descriptor containing an opaque state pointer and a pointer to a table of typed function pointers. The host owns the descriptor. The declaration query lists its table slots in declaration order under `openMethods`. Borrowed inputs, including `bytes[]`, follow the scoped C ABI. Besides `edit b:mutbytes`, a method may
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
`fn samples(self:&Self) -> data:u32[]@self`.
For a public C object, the host writes a pointer through `const T **`
and, for a slice, an element count through `size_t *`. It must supply
valid storage and keep the data immutable for the full borrow, including during other
calls through the table. An ordinary C object must admit all bit
patterns. A result of type `bytes[]` can lend a table of `vv_bytes` descriptors.
The same lifetime applies to the bytes each one names.
A reference to a private mobile owner uses the
[read-only descriptor](#native-wrapper-and-target-admission) for that type.

A shared `&I` or `I[]` can borrow open interface descriptors,
including the receiver type itself. This applies to host inputs,
scoped foreign calls and open method results. The callee can invoke
a method through `&items[i]` without copying the descriptor. The host
keeps the descriptor, its table and its context valid through the last
derived loan. A captured address cannot bypass a live Vive loan.
Pass any edits to such places explicitly. See the [callable list
example](../../core/tests/integration/open_interface/README.md#call-a-list-of-workers).

A result of type `&slots<T>` or `&buffer<T>` uses a pointer to the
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

An interface binding can use [`vive::borrowed::on_loan`](../../core/design/packages.md#reenter-a-store-from-a-host-method)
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
[Store and host example](../../core/tests/integration/open_interface/README.md#reenter-a-package-with-a-store)

An open method can read a mobile record through a parameter such
as `job:&Print`. The host receives the address and disposer domain
of the borrowed value. It may pass that reader to a nested call
in the same package and must release all such borrows before
the callback returns. The lender keeps the value on both exits.
[Shared reader example](../../core/design/packages.md#borrow-a-mobile-record-from-a-host-method)

An open method can also edit a mobile record held by a move-only host
owner. Its fields must admit inline storage and disposal. Each edited record
has its own typed loan. A host may bind the exact live carrier or open a
scoped temporary for a projected field. End dependent borrows before the
visit ends. Closing the temporary restores the edited record even on
ordinary refusal. A nested fault retires the edited owners, prevents further
use of the failed loan and propagates before any output is published.
The method cannot enter a context that excludes such faults. See the
[C and C++ borrowing example](../../core/design/packages.md#edit-a-mobile-record-from-a-host-method).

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

The C++ adapter passes a move-only owner by value. In C, move the value
and its disposer out of the transfer or dispose of it before returning.
Keep the library loaded until the last owner is disposed.

A host method can also return an owner of any of these types. Use the
type itself as a success-only result. A returned `&T@self` still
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

[Store example](../../core/design/packages.md#transfer-a-store-to-a-host-method)
· [Mobile owner example](../../core/design/packages.md#transfer-a-mobile-value-to-a-host-method)
· [Return an owner](../../core/design/packages.md#return-an-owner-from-a-host-method)
· [Checked custody](../../proofs/lean/ViveProofs/Cost/NativeLayout/Slots.lean)

An exported descriptor such as `pub dynamic Port = Read<word>` carries its interface binding through a type alias or re-export. A client that imports only `Port` can call its bound methods even if `Read` is private. The descriptor grants no access to the private interface name or to its other implementations. Use a [variant and a bodyless implementation](#choosing-a-dynamic-implementation) for a closed choice. [Indented interface grammar](../../proofs/lean/ViveProofs/Parser/Frames/Indented.lean)

`nativeC export-vtable FILE VIEW RECEIVER SYMBOL OUT_DIR` specializes an implementation and emits a C header and constant table. It requires C-representable state and fresh results published only on success. Refusal or fault returns false without publishing results. Reachable indirect dispatch requires the declaring module's foreign grant. The host supplies matching state and table, keeps the library and memory live, and honors the synchronous, non-escaping, non-unwinding contract. A host table requires native execution. [Plugin and host](../../core/tests/integration/open_interface/README.md)

#### Capturing places in a function

A local `f := fn(x:word):word => x +% count` captures `count` at the function's declaration. The body can also be indented. Without a body, `x := fn`, `x:word := fn` and `x := fn(arg)` read a place or call a procedure named `fn`. Read and edit captures refer to their original places even under shadowing. Passing `edit counts.hits` in a local function requires edit access to the captured record `counts`. A consuming use transfers the capture at declaration and consumes it on invocation. These uses include matching an owned variant and unpacking an owned record. `move fn` transfers every capture at declaration. The compiler lifts the body to a private worker with ordinary call and loan checks.

A local function needs edit access to a captured place that a storage
primitive writes. For example, `set(x,n)` edits `x` and
`array.exchange(row,0,item)?` edits both `row` and `item`.
`buffer.put(data, item)?` and `slots.put(data, index, item)?` require
edit access to a captured `data`. Opening a mutable window of a
captured place requires edit access to the place. `pack` and `inject` edit their
destination and take the named fields. `unpack` and a successful `case`
write their payload destinations. The destination and any named offer
retain their lexical bindings. Reading the length or testing occupancy
requires only read access to the collection.

Given `read := fn => &n`, `read()` lends the original place `n`. With
`read := move fn => &n`, the loan comes from the transferred value.
For `relay := fn => read()`, inference follows the places bound by
`read`, even under shadowing. Each further call retains those lenders.
An explicit result such as `&word@a|b` reads both captured lenders
even if the body returns only `&a`. The caller keeps both available
until it finishes using the result.

A stored `f:Transform<word> := fn` with an indented body constructs a private nominal environment implementing a single-method interface. An indented procedure puts the body beneath the binding. The closure inherits the method signature without its receiver, or can declare an explicit procedure signature. Associated types and captured fields can use enclosing type parameters that specialization later resolves. A read capture duplicates its value. Edit and take captures move into the environment. A moving closure also transfers read captures. Editing a capture requires a writable receiver, and consuming one requires a taking receiver. The environment and its uses must satisfy ownership and mobility checks. A fragment’s private local or captured backing place keeps its lexical identity and a distinct environment field, even when a method result has the same name. [Private captures](../../core/tests/integration/callable/private.vive) · [Lexical and stored closures](../../core/tests/integration/callable/closure.vive)

A stored function can inherit an input such as `` `else`:&owner ``.
The method's `` @`else` `` grant names that input in the generated
worker and the saved Core procedure. Named calls use the method's labels.

In a logical procedure, `using task:Read := fn` declares a stored
function and registers `using task` after construction. The variant
`using on fail task:Read := fn` registers cleanup on propagation, not on explicit `fail`.
The callable and its captures must permit disposal and remain live
on every exit that runs the cleanup.
An indented function body belongs to the stored callable. Later
statements in the enclosing block can use it until its scope ends.
If an expression on the declaration line supplies the complete
function body, indent the caller's statements to limit the cleanup
scope to those statements.

With no explicit parameter list, `fn =>` inherits the stored callable's
method inputs and exits. For example, `using read:Sample := fn => input`
can implement `fn get(self:&Self, input:u8) -> value:u8` without a
`places:` default. A single fresh result is anonymous, so the method's
result name does not hide a captured place. A returned input keeps its
name. Supply multiple results in method order, as in
`fn => input, input +% 1`.
[Capturing an outer name](../../core/tests/integration/callable/implement.vive)
· [Returning a generic owner](../../core/tests/integration/callable/generic.vive)

A method with `self:&Self` can read a stored record and lend a captured
place. For `fn get(self:&Self) -> value:&word@self`, the body
`fn => &row.key` lends `key` from the stored `row`. After a read capture,
changes to the original record leave that copy unchanged. The caller must
keep the receiver live until the loan ends. A result such as
`&word@self|other` can also borrow the input `other`.

When a stored function copies a read capture, its enclosing function
reads that place even if it has no other use for it. An enclosing lexical
read capture supplies the original place's current value. An enclosing
stored read capture supplies its earlier copy.

For a method with one fresh result, an explicit input list such as
`fn(x, y) => &x` can rename the parameters. Their method types apply
in declaration order. Written annotations and named place types take
precedence. Write the input modes in the list. The result takes its
type from the method, including the loan source under its local name.
For a method returning `&word@first`, the example borrows the first
input `x`. Borrowing `y` fails the origin check.
The input list expands named signatures before binding the result's
lenders. Given `signature Loan data:&word` and
`signature Pair ..left:Loan ..right:Loan`, write
`fn(..Pair) => &left.data` or put `return &left.data` in a block
under `fn`. If the method takes `..Pair`, its inherited
inputs retain the same qualified paths in both body forms, including
when a fragment declares the worker. A written lender such as
`@left.data` can name a path supplied by `..Pair`, including when
`Pair` declares type parameters.
An input group of the method shadows the enclosing group of the same name.
For example, the method can borrow `left.box.data` while its caller uses
`left.box` as a word.
[Renamed inputs and result loan](../../core/tests/integration/source_forms/logical_calls/declarations.py)

#### Inspecting a checked declaration

`./surface/vive core-api FILE` uses the running Surface compiler to obtain Core’s public [checked declaration query](../../core/spec/SPEC.md#declaration-queries). Standard names and paths follow the same project and bundled library lookup as `signature`. Use `./std/` to require a local file. Add `--within` for the entry file’s lexical view. Repeat `--select NAME` to return only the named procedures and the types they depend on. Selection preserves declaration order and happens after Core checks the entire graph. [Query examples and toolchain options](../tests/interfaces/README.md#query-adapter)

Use `./dev coverage FILE PROCEDURE` or `./dev coverage PROJECT MODULE.MEMBER` to inspect proofs and assumptions for one entry. For a resolved graph and selected input-preservation plan, Core's typing decision succeeds exactly when its rules admit a derivation. The Surface decision covers resolved value annotations. Separate certificates relate expanded source, selected bodies and Reference execution. Lexical expansion, external replies and native rendering have separate trust boundaries. For an unfinished expression, the editor can report its type and exit duties using a typed hole. Executable builds require the completed body. [Proof coverage](../../core/design/checked-declarations.md#check-proof-coverage) · [Core typing decision](../../core/design/explicit-typing.md) · [Retained frame](../../proofs/lean/ViveProofs/Parser/Layout/Retained/Replay.lean) · [Typed holes](../../editors/vive/README.md#typed-holes)

Core identifies a borrowed host declaration in checked nominal metadata with `hostView: true`. Surface query and selection tools MUST preserve the marker and the complete reachable schema. Host admission requires explicit metadata, including when reading output from an older tool. Record shape, packing visibility and use sites are insufficient evidence. A host connector needs its own checked ownership contract and ABI qualification. [Core classification rule](../../core/spec/SPEC.md#vc-012)

<a id="provider-bound-editor"></a>
#### Editing a body against a provider

Use `./vive edit` to replace an indented function body or its entire `=> expression` in the entry file. If that file or an import declares `import proc`, select its provider with `--core-library FILE`. Both the original and the proposed graph resolve those declarations using the selected file. Its revision covers the complete Surface source graph and the ordered canonical paths and exact texts loaded by Core, including private bodies and unused imports. Without a provider the revision covers the Surface sources alone. Compiler identity, foreign implementations, tests and intent are outside either revision. The Surface frontend reads the provider by default. Setting `--lake PATH` or `LAKE` selects a separate interpreted reader. An explicit `--core-query interpreted` or `--core-query compiled` selects the corresponding Lake reader. All readers reload the provider for the final check. [Checked body edits](../EDITING.md)

1. Run `inspect` with the source, `--entry NAME` and provider options. Keep the returned revision. With `--context`, inspection uses the same checked model and final source/provider checks to return the selected body, signatures of direct callees and caller names. The context covers signatures. Flow-sensitive custody, effect summaries and `custody_basis` are outside its scope. On semantic failure, inspection returns the diagnostic and `context_status: unavailable-surface-check-failed` without context. Only `inspect --core-library` accepts `--context`. Other routes reject it with `E_ARGUMENT` before querying or writing.
2. Run `apply` with the same selection, `--expect REVISION` and `--body-file FILE`. The writer checks the complete proposed Surface graph and rechecks source and provider freshness before replacing the root file. Its cooperative lock and `fsync` cover one file. An external writer can race the final checks. A successful application reports `core_admission: checked`. Provider execution, native execution and foreign grants require separate commands.
3. Inspect again after an import changes target. Surface and provider revisions include redirected imports even when both targets are already in the loaded files. Source and edit refusals exit 2. Refresh, I/O and malformed-envelope failures exit 3 without using stale results. If writing the response fails after replacement, inspect the current source to determine whether the edit took effect.

## Host data and foreign calls

<a id="vc-013"></a>
### VC-013 - The selected host path must admit the values

A Surface declaration describes the values and places a call requires. Core checks how the caller supplies those inputs and what becomes live on each exit. A native export also needs a representation for every value crossing the boundary. The caller supplies storage with the declared layout, lifetime and separation. A foreign operation requires a grant for its declaring module, including when it is reached through another procedure. [Core host admission](../../core/spec/SPEC.md#vc-013) · [CPU target matrix](../../docs/spec/CPU.md)

| What crosses the boundary | Where to start |
| --- | --- |
| A Surface call to a public Core procedure | [Binding a Core provider](#binding-a-core-provider) for input names, result slots and explicit instances |
| Bytes or words in caller-owned memory | [Borrowed bytes and word spans](#borrowed-bytes-and-word-spans) for access modes, windows, indexed operations and search |
| A collection used through a checked provider | [Word vectors](#word-vectors), [word deques](#word-deques), [word hash maps](#word-hash-maps) and [binding collections to Core](#binding-collections-to-core) |
| A record owned by the application | [Borrowing host records](#borrowing-host-records) and [field selection](#borrowing-application-records-in-framed-procedures) |
| A call out to C, possibly with a call back into Vive | [C providers and synchronous callbacks](#c-providers-and-synchronous-callbacks) |
| A public entry called from Core, C or Rust | [Exporting callable entries](#exporting-callable-entries), [native target admission](#native-wrapper-and-target-admission) and [Rust bindings](#rust-bindings-and-owned-values) |

For commands that build a program or a host library, follow the [build guide](../BUILDING.md). Each rule below describes the named interface. Apply [S-MODULE-023](#s-module-023) when composing procedures across a module graph. Fixture reports describe the revisions they exercised. The [archived chapter](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#host-data-and-foreign-calls) retains the sequence of earlier qualifications.

### Binding a Core provider

<a id="s-library-001"></a>
<a id="s-library-002"></a>
**S-LIBRARY-001 and S-LIBRARY-002 - Checked calls.** Import the public declaration of the function or procedure you need. The caller and the worker share one checked contract. It fixes the type arguments, input modes, live places on both exits and origins of borrowed results. A logical call supplies inputs. An explicit `invoke` supplies the physical frame, including its initially vacant places. Neither form grants authority to call a foreign provider.

These rules replace the draft's separate word prototypes, singleton reconstruction and `= provider[word]` bindings. An ordinary refusal selects the declared refusal exit. A variant such as `Reply` is data. Returning its error alternative can still be an ordinary success. Use [outcome handling](#vc-003) to construct the alternative you want on each exit.

The library rule IDs below identify the corresponding operations on typed places. The [draft 491 provider and collection contracts](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/spec/SPEC.md#binding-a-core-provider) record the older word-only interfaces and their qualification results.

### Borrowed bytes and word spans

<a id="s-library-003"></a>
<a id="s-library-004"></a>
**S-LIBRARY-003 and S-LIBRARY-004 - Read-only inputs.** A borrowed view describes a region of an existing allocation. Its length and indexes count elements of the view. A read-only parameter keeps the allocation live and grants no permission to write to it. Copying a view copies its descriptor and retains its dependency on the same backing.

<a id="s-library-012"></a>
<a id="s-library-013"></a>
<a id="s-library-014"></a>
<a id="s-library-015"></a>
<a id="s-library-016"></a>
<a id="s-library-017"></a>
**S-LIBRARY-012 through S-LIBRARY-017 - Windows.** A half-open window `data[first..past]` includes `first` and excludes `past`. An inclusive window `data[first..=last]` includes both endpoints. A window `data[first,count]` starts at `first` and contains `count` elements. An empty window at the end is valid. Subwindow indexes are relative to the selected region. An editable view can lend its storage for a shared read. An editable loan must exclude conflicting access to the same storage. Check each required window before entering the callee.

<a id="s-library-018"></a>
<a id="s-library-019"></a>
<a id="s-library-020"></a>
**S-LIBRARY-018 through S-LIBRARY-020 - Indexed access.** A read or store requires the whole element to fit. An out-of-bounds access refuses. Earlier successful stores remain visible. The [packet example](#a-complete-source-example) shows both the byte offset of a packed integer and the contents of a short destination after refusal.

<a id="s-library-042"></a>
**S-LIBRARY-042 - Byte operations.** Equality compares both the length and every byte. Lexicographic comparison uses unsigned bytes and puts a proper prefix before the longer sequence. A fill or reversal edits only the selected region. [Byte order](../../core/std/byte_order.vive)

#### UTF-8 validation of borrowed bytes

The [UTF-8 validator](../../core/std/utf8.vive) reads a borrowed byte view and publishes the byte length of the valid prefix on both exits. On success it equals the input length. On refusal, an error step of zero denotes truncation. Steps 1, 2 and 3 distinguish failures at the leading or first continuation byte, the second continuation byte and the third continuation byte.

<a id="s-library-044"></a>
**S-LIBRARY-044 - Sorted search.** All three procedures take a readonly span. For ascending words, the lower bound is the first index with a value at least the key. The upper bound is the first index with a greater value. Either bound can equal the length. If the key is absent, the bounds coincide at the insertion index. [Search procedures](../../core/std/search.vive)

### Binding collections to Core

<a id="s-library-024"></a>
<a id="s-library-026"></a>
<a id="s-library-029"></a>
**S-LIBRARY-024, S-LIBRARY-026 and S-LIBRARY-029 - Reading a resident.** A copied result requires permission to copy the element. A borrowed result names the owning collection as its origin. The caller can use the borrow while the resident stays live at that location. Removing, replacing or relocating it requires ending the loan first.

<a id="s-library-021"></a>
<a id="s-library-022"></a>
**S-LIBRARY-021 and S-LIBRARY-022 - Editing two collections.** Two retained edit parameters require distinct, nonconflicting places. Each owner remains live on both ordinary exits. An operation can move elements between them. The operation's contract determines which edits precede a refusal.

### Word vectors

<a id="s-library-023"></a>
<a id="s-library-025"></a>
**S-LIBRARY-023 and S-LIBRARY-025 - Storage.** Specialize the [owned vector](../../core/std/owned-vector.md) with `word` for a contiguous sequence of words. Length counts live elements. Capacity includes space reserved for future pushes. A push takes the offered value on success and returns it on refusal. A pop returns the last live element or refuses if empty.

#### Reading and searching a vector

<a id="s-library-027"></a>
<a id="s-library-028"></a>
<a id="s-library-031"></a>
<a id="s-library-039"></a>
**S-LIBRARY-027, S-LIBRARY-028, S-LIBRARY-031 and S-LIBRARY-039 - Queries and edits.** An indexed operation addresses the live prefix. Sorted search requires the caller's ordering. Replacing a word returns the displaced word. Removal shortens the live prefix and transfers the removed element. An edit that discards elements requires permission to settle them. [Vector operations](../../core/std/owned_vector.vive)

### Word deques

<a id="s-library-030"></a>
<a id="s-library-038"></a>
<a id="s-library-040"></a>
<a id="s-library-041"></a>
**S-LIBRARY-030, S-LIBRARY-038, S-LIBRARY-040 and S-LIBRARY-041 - Ring storage.** Index zero denotes the front. The logical sequence can occupy two contiguous runs. Growth, rotation and removal account for both runs. The [deque procedures](../../core/std/owned_deque.vive) specify which edits retain the sequence and which transfer a resident to the caller.

#### Borrowed word-deque iteration

The cursor identifies an interval of the original deque. Moving through the wrap preserves logical order. A returned loan keeps the corresponding resident live. Copy a word before changing its backing.

#### Owning word-deque traversal

An owning iterator takes custody of the allocation. Each successful step transfers one element. A caller that stops early must account for the remaining elements and the allocation. [Owning iterator](../../core/std/deque_into_iter.vive)

### Word hash maps

<a id="s-library-032"></a>
<a id="s-library-034"></a>
<a id="s-library-035"></a>
**S-LIBRARY-032, S-LIBRARY-034 and S-LIBRARY-035 - Lookup and insertion.** A map owns its stored keys and values. Choose the write operation by what should happen when a key is already present.

| Write | Equal key already present |
| --- | --- |
| `try_insert` | Refuse and return the offered pair. |
| `insert_if_absent` | Keep the resident pair, dispose of the offered pair and report that no insertion occurred. |
| `put` | Keep the resident key, install the offered value and dispose of the offered key and displaced value. |

A successful write to a missing key stores the offered pair. A refusal returns the offered inputs. The disposal requirements differ. See the [map guide](../../core/std/map.md) for the input modes, copy and borrow operations, and text-key validation.

<a id="s-library-033"></a>
<a id="s-library-043"></a>
**S-LIBRARY-033 and S-LIBRARY-043 - Removal.** `remove` returns the stored value and disposes of the stored key. `remove_entry` returns the stored key and value together. Both borrow the query key and refuse for an absent key. The edited map remains live on both exits.

<a id="s-library-036"></a>
<a id="s-library-037"></a>
**S-LIBRARY-036 and S-LIBRARY-037 - Capacity.** Reservation and shrinking preserve the entries. Clearing disposes of all entries and retains storage for reuse.

#### Owning word-map resource operations

A drain takes custody of the map. Each step returns an owned key and value. Finishing an empty drain returns the map. Attempting to finish it while unread entries remain returns the drain on refusal. Closing it early requires permission to dispose of unread entries.

#### Checking map provider requirements

A specialization must satisfy the selected operation's key, value and disposal requirements. An entry with a mandatory value can be transferred to a caller that settles it. A key collision cannot silently discard a mandatory value. [Collection storage and requirements](../../core/std/owned-collections.md)

### Borrowing host records

<a id="s-library-005"></a>
<a id="s-library-006"></a>
<a id="s-library-007"></a>
<a id="s-library-008"></a>
<a id="s-library-009"></a>
<a id="s-library-010"></a>
<a id="s-library-011"></a>
<a id="s-catalog-001"></a>
**S-LIBRARY-005 through S-LIBRARY-011 and S-CATALOG-001 - Host selections.** Declare the fields a procedure needs in a `host` schema. Nested fields, slice lengths, indexed records and comparisons of borrowed text use ordinary selections. The schema and its mapping replace the draft's separate catalogue of private getters. The host must supply live storage that satisfies the mapped layout and lifetime.

#### Borrowing application records in framed procedures

The unquoted host instruction names `field`, `len` and `get` are fixed
in statements and call tests, including inline statement arms, the
statement after `then` and traversal filters. An inline value arm
is an expression unless it starts with an explicit transfer.
The rule applies to the whole parenthesized read, even across lines.
In operands and generated declaration names, these words can still bind.

Put typed groups on the header or on indented lines. The type `Row[]` describes a borrowed sequence of rows. A field or local capture can use an alias such as `Items<Row>` for `type Items<T> = T[]`.

<!-- vive:check -->
```vive
pub host Detail amount:word ready:bool
pub host Row label:str detail:Detail visits:word
pub host Group rows:Row[]

fn checked_amount(val detail:Detail) -> amount:word ! amount
  amount = detail.amount
  guard detail.ready

pub fn read_amount(view group:Group, index:word):word
  row := group.rows[index]
  return checked_amount(row.detail)
```

`row := group.rows[index]` lends a row to the caller. An index outside `group.rows.len` refuses. `checked_amount` reads a nested field. Both exits publish `amount` because the assignment precedes the guard and the signature includes `amount` on both sides of `!`. The `ready` field selects the exit. The caller returns the amount on success and propagates refusal without publishing it. A comparison such as `row.label == needle` uses the complete byte strings, including embedded zeros. [Declarations](../../core/tests/integration/checked_optimizer/member_fields.vive) · [Caller](../../core/tests/integration/checked_optimizer/members.vive)

In a logical procedure, `view row := group.rows[index]` and
`view rows:Row[] := group.rows` each bind one host descriptor. The
optional `view` marker requires a host record or a host slice. A field
or element supplies its resolved host type to a call or local binding.
A declaration reads its initializer at that point in the procedure.
If `view` names the first of two destinations, write a comma as in
`view, size := pair()`. To initialize both names from one typed value,
bind `view:T := value` followed by `x := view`.

Binding `rows := group.rows` and then `saved := rows` copies the borrowed
descriptor. Both names refer to the same backing and are subject to the
same callback invalidation. [Copied slice](../../core/tests/integration/checked_optimizer/host_callbacks.vive)

The application supplies C member paths at export time. Each selection uses its receiver's public schema. A provider that might replace the underlying rows invalidates a projected `row` on both exits. Repeating `group.rows[index]` uses the current backing and checks the new length. A binding may promise that a particular provider preserves its mapped storage. In nested selections, evaluate the receiver before its index. If selection fails, release intermediate handles in reverse order and unwind the duties still live after evaluating the index. Captures stay inside the call. [C mappings and lifetimes](../../core/spec/SPEC.md#mapped-c-records) · [Native interface report](../../core/spec/SPEC.md#native-export-metadata) · [Nested selection](../tests/host-fields/slices/two-index.vive)

### Borrow a native allocation

In the module defining a private noncopyable record, declare
`extern region fn page_bytes(edit page:PageOwner) -> data:mutbytes@page = address extent`.
The final names select distinct `word` fields of the record. Add
`pub` to make the loan available to callers in other modules.
For one resident, supply only the address field. Write `` = `location` ``
for a field named `location`. A template can supply that field name
directly. Write the intrinsic `= location`, `= layout` or
`= initialize` literally. An issued loan records its readable fields
by role under `provider.region`.
The owner stays live on both exits. Only success produces a view.
Exclusive access to the owner resumes when the last derived loan ends.
To lend editable rows, return `mutview<E>@page` and supply an element
count. The [row type](../../core/design/packages.md#edit-typed-rows-in-place)
must have a plain C representation that accepts all bit patterns.

For shared reads, use `owner:ref<PageOwner>` and return
`rows:slice<E>@owner`. The count is in elements. Choose `u8`
for bytes, `bytes` for a table of byte descriptors, or a plain
C element type. This form allows overlapping reads.

A single address field lends one initialized object as `&T@owner`
from a shared owner. The special targets `layout`, `initialize` and `location`
support [stationary storage](../../core/design/packages.md#keep-one-value-at-a-stable-address).
`layout` takes a shared `&buffer<T>` and returns the native size and
alignment of `T` even for an empty buffer.
`initialize` moves a mobile, disposable value into vacant storage
on success and keeps it live on refusal. `location` returns the
address of a referenced object or the data pointer of a byte view.
With a shared anchor and an explicit address, it lends the object as
`&T@anchor`. The provider guarantees that the anchor covers the
lifetime of the object at that address.

The [native region contract](../../core/spec/SPEC.md#borrowing-a-native-allocation)
requires a separate grant from the host. The owning module guarantees
that the bytes are initialized and stable for every derived loan.
For edits it must guarantee exclusivity, and for shared reads it
must prevent mutation of the storage and any borrowed rows.
See the [allocator example](../../core/tests/integration/allocators/pins.vive).

### C providers and synchronous callbacks

Write the native query, argument markers, return convention and
`via`, `effect` or `nowait` clauses in the template. For example,
`sizeof(C) value` can take `uint64_t` for `C`. A parameter cannot
switch the query from `sizeof` to `alignof`.

A granted C provider can receive fixed scalars, inline arrays and public C products by value. It writes fresh outputs through staging pointers, and each exit publishes the values its contract declares live. A fresh nominal record of words becomes available with all its fields together on success. A Core foreign leaf with the specific transfer grant can take a whole word buffer on success and retain the input on refusal. [Object providers](../../core/tests/integration/object_providers/README.md) · [Record results](../../core/spec/SPEC.md#foreign-word-record-results) · [Core foreign leaves](../../core/spec/SPEC.md#vc-013)

The provider must honor layout, valid representations, writable extents, aliasing, retention and the non-unwinding contract. For a `noescape` provider, an initialized `ref<T>` with a C object representation crosses as a const pointer. A `slice<T>` also supplies the element count. A shared `bytes[]` input lends a `const struct vv_bytes *` and a `size_t` row count. Each descriptor points to read-only bytes and gives their length. The provider must keep the table and every row within the call. Byte descriptors supply the byte count. Borrowed inputs remain live on both exits. Concurrent calls additionally require `threadsafe`. In a logical declaration, `extern c threadsafe noescape` lets a worker lend initialized bytes for the call. One immutable Core `bytes` input can supply two joined workers or two read parameters of a single worker. Each read has its own logical capture. Writable views and owners require exclusive access. [Worker example](../../core/spec/examples/worker-shared-bytes.vive)

Use `via` on a scoped foreign declaration to bind a checked callback. For example, `extern c noescape fn walk<C>(edit state:C, data:bytes) -> sum:word = visit_lines via Visitor.line<C>` supplies `state` as the receiver. The receiver is a nominal value or shared reference retained on both exits. The driver must grant the editing authority the callback needs. At the C boundary a typed boolean callback pointer and opaque context pointer replace the receiver. On each invocation the callback receives that same context first. The other arguments follow the scoped ABI. The callback cannot return borrowed slots or transfer owned buffers.

A provider binding can name inputs from a [qualified signature group](#share-input-declarations).
With `..reader:Reader`, [`*reader.fp(data:const char*) end(reader.src)`](../../core/spec/examples/grouped-provider.vive)
calls the address in the first input and accepts a returned pointer at the end of the selected byte view.
Callback captures and protocol operands use the same paths, as in `via add_weight(ctx.weights, ctx.dst)`
and `effect channel.send@task.id:task.wait`. Each path must identify one declared input.
[How the labels preserve modes and exit roles](../../proofs/lean/ViveProofs/Effects/Package/Labels.lean)

Use `via add_weight(weights, dst)` to bind the named leading parameters to the opaque
context in declaration order. The first parameter may also be a borrowed byte view or
typed slice. Each additional capture is a byte view or typed slice retained on both
ordinary exits. Each invocation sees the same views and any edits to their storage.
The remaining parameters on the driver and callback use the scoped C ABI.
[Weighted line scanner](../../core/tests/integration/foreign_callback/loans.vive)

A scoped driver declared `extern c noescape default_fp` supplies
default floating-point controls for each callback and restores the
caller’s environment on return. The host must honor this declaration.
Only arithmetic reachable outside such a scope requires default
controls from the caller. Each nested callback has its own requirements.
If it needs no deterministic arithmetic, a host call inside it can observe
control changes made by a previous host call there. Use the [standard scope](../../core/std/native-services.md)
when the worker needs deterministic arithmetic inside an ambient host.

Use `extern c noescape saved_fp` for a driver that starts each
callback with the caller's controls and restores them on return.
Accrued exception flags remain visible. A callback with deterministic
arithmetic still requires its caller to supply default controls.

Write `extern c noescape ambient` when the callback must use the rounding
or subnormal mode selected by the provider. The declared callback and its
callees must stay on the current thread, preserve controls and use ambient
arithmetic. Both `noescape ambient` and `threadsafe noescape ambient`
require `via`. The driver receives the ordinary typed callback and its
borrowed context. [Core rule](../../core/spec/SPEC.md#synchronous-callbacks)
and [rounding example](../../core/tests/integration/foreign_callback/rounding.vive)

After the callback context, `edit x:T` receives a writable pointer to a
live scalar, fixed array or ordinary `repr C` product. `edit xs:mutview<T>`
receives a writable pointer to the first element and a `size_t` element
count. The caller must lend initialized, aligned storage exclusively for
each invocation. Both ordinary exits retain the inputs and their edits.
Fresh outputs are published only on their declared exits.
[Mutable callback example](../../core/tests/integration/foreign_callback/edits.c)

A synchronous callback can borrow an open interface as `ref<I>`. Its
methods can lend views tied to that receiver for the duration of the
callback. The host can keep an address-sensitive native object in place
while Vive operates on its views. The callback cannot return a view to
the provider. [Stack-local example](../../core/tests/integration/foreign_callback/README.md#lend-a-native-object-without-moving-it)

An explicitly edited live C object or scalar passed to a direct provider requires `noescape` and a writable pointer in the C signature. Both ordinary exits retain the input and its edits. The provider must return valid values and release its references by the end of the call. `mutbytes` uses the pointer and byte count.

The C provider may call back zero or more times on the calling thread. It must respect exclusive access and end its use of the callback and context before returning. A fault disables further calls on that context and propagates through the driver. The callback contributes method choices, provider grants and worker effects to admission. Execution of the provider is native and trusted. Its callback lifetime is synchronous. [Callback clients](../../core/tests/integration/foreign_callback/README.md)

### Exporting callable entries

Use `emit-core-export` to produce Core source for one entry, or `emit-core-exports` to produce a group. A native consumer selects a C symbol and ABI when it admits the resulting Core. For a packaged native library, see [S-BUILD-004](#s-build-004) and the [build guide](../BUILDING.md).

<a id="s-export-001"></a>
**S-EXPORT-001 - Named callable modules.** `--entry` selects the public declaration. By default the emitted Core procedure keeps its name. Use `--export-name` to rename the selected procedure. In copied Core, its callers use the new name. A portable role header keeps the declaration’s `cold` hint and `[deadlock_free]` promise. A physical header with explicit exit masks spells the promise `deadlock_free`.

A linked product selects the original procedure with `pub import`. Its import qualifiers leave the selected name available. Linking preserves the identity of public methods and policies. It also lets a generic entry select an override for the original nominal type. For example, a renamed `accumulate_bytes` from `std.accumulate` still calls the receiver’s implementation of `Accumulate.push`. Linking keeps row offsets in scope for loops over imported tables. It also preserves a typed `..0` when the importer sees an alias but cannot name the product that grants `derive zero` or one of its type arguments.

An imported signature can supply a private type in an entry slot or
either physical exit mask. If the procedure’s file has no name for
that type, the emitted module imports the original procedure.

A callable export also links to its defining file if the selected signature uses a type, alias or named frame from that file. This includes type arguments erased by storage expansion. If the file declares types, its callable exports and launchers also link when an import refers back to the file or supplies a public method or policy. A private helper can use a local type to select an override without naming it in the public signature. Separate products in a group keep that identity for each signature that needs it. A record returned by one entry can then be passed to another, and a caller’s override for that record still applies.

An explicit `source` buffer in a single-entry request or unbundled one-entry group can yield a snapshot if no other linking rule applies. Its local types belong to the snapshot. `outputDir` relocates imports. To share types across separately saved callables, request the defining file by path. A required link to an anonymous buffer reports `S_IMPORT`. Give its source a `.vive` path and save the edit or supply its text again in `files` when reading the product.

The bare name must match `[A-Za-z_][A-Za-z_0-9]*` and be available in the emitted module. A qualified import leaves the bare names of its members available. Selected imports, value types and numeric tables reserve their names in copied Core. If one occupies `main`, a generated launcher imports the original entry. Pass only the name to `--entry` and `--export-name`. A copied frame names its field types in the emitted module’s scope. The generic declaration keeps its type parameters and bounds. If a parameter shadows a selected type name, copied Core uses the import qualifier for that type in the declaration and its body. The map’s `core_entry` gives the bare name to select in the emitted file. Existing private names in other files do not reserve a public export. A private worker generated for a local function moves to a fresh name if the requested alias uses its name.

<!-- vive:run -->
```sh
output=$(mktemp -d)/reply.vive
./vive emit-core-export core/tests/integration/compatibility/1.0/reply.vive \
  --entry answer --export-name reply_answer --output "$output"
./vive run "$output" reply_answer 1
```

```json
{"status":"ok","result":103}
```

The renamed procedure returns 103. A public function or procedure with typed roles keeps the resolved input modes, group paths, defaults, loan origins and ordered results on both exits. A copied local header binds Core instructions directly. An exported native declaration keeps its trailing provider binding, including any argument hints, callback and effect. Native use requires a host grant for the module containing the emitted declaration. A shared source signature can thus be called by its original labels after import. Emitted text preserves selected names, aliases and re-exports. Relative paths are rebased to the output directory. Installed modules keep their `std.` names. Calls and type annotations refer to those bindings so importing the emitted file from another directory preserves identities. [Frame emission](../../core/Vive/Surface/Driver/Frame.lean)

`nativeC export FILE NAME C_SYMBOL` selects a public procedure of `FILE` and gives it the specified C symbol. For `pub import "math.vive" (step as next)`, use `next` to select the original worker. Its other names and siblings stay in the defining module unless explicitly published. Native group discovery with `--public-prefix` uses the same published names.

A copied module can call its own column reader for `Rate::fee[i]`
even when another file imports the copy. If the column comes from
another file or its physical name `Rate.fee` selects another worker,
the emitted unit imports the defining file.

When a graph uses `import proc NAME`, the product keeps the defining graph and imports explicitly selected providers relative to the output directory. Each parameter resolves to one public worker in the linked graph.

If a frame depends on a sibling's private grant, a compiler-generated private capture or an interface identity required by a generic implementation or dynamic receiver, the product imports the original file. The selected Core name remains callable. Only the defining file can use its private grants. The map points from a generated public import to the declaration it selects. For a copied body it maps the emitted instructions to their source. [File and interface examples](../tests/component/test_named_exports.py)

<a id="s-export-002"></a>
**S-EXPORT-002 - Callable export groups.** Repeat `--entry NAME` in `emit-core-exports FILE --entry NAME ... --output-dir DIR` to select an ordered list of distinct public entries. Use the public Vive name, including any hyphens. The [group planner](../tools/export_groups.py) writes Core source and a source map for each entry. The manifest records the source revision, public interfaces and selected Core names. With `--core-library FILE` for each provider, it also records their joint revision in selection order.

Add `--bundle` to publish `bundle_entry_0`, `bundle_entry_1` and subsequent roots in selection order. The group includes `exports.vive`, which imports the individual products. The manifest's `core_module` field names this file relative to the output directory. Each linked product re-exports the original procedure. Its protocol imports and grants stay in the defining file. Use `nativeC export-many` with explicit entry and symbol pairs to build native callers. The selected entries must satisfy their target ABI.

**Publishing a group.** The destination MUST be absent, including empty directories and dangling symlinks. Every selection and product MUST validate before reserving the directory. The source bytes and logical import targets MUST still match the checked graph before publication. The command publishes `manifest.json` only after writing all products and completing the final freshness check. A validation failure MUST NOT publish a prefix or overwrite existing contents. An abrupt exit may leave a directory without a manifest. Treat the directory as incomplete and use a fresh destination on retry.

#### Native wrapper and target admission

For an ordinary logical input, the exporter rejects a possible write to a
by-value record or array, including through a helper or before refusal.
Declare `edit p:T` to update the caller’s object or `val p:T` to change
a local copy.

For a copyable opaque value, the status wrapper accepts a snapshot.
An ordinary input or `val` supplies a copy. A `take` makes the snapshot
vacant unless the selected exit returns its slot.

For a public `repr C` record or a fixed array with a C object representation, `p:T` gives the worker a copy, `p:ref<T>` lends the caller’s object for reading and `edit p:T` lends it for writing. The wrapper checks alignment, conflicting ranges and field refinements before the worker starts. After entry the caller sees completed edits on both success and refusal. For example, `mark` copies `other.serial` into `p.serial` before reading `p.values[index]`. If the index is out of bounds, the caller sees the copied serial and the original value at the result pointer. [Packet example](../../core/tests/integration/objects/packets.vive) · [C caller](../../core/tests/integration/objects/client.c) · [C and Rust parameter types](../../core/spec/SPEC.md#native-c-wrapper)

An `edit` scalar takes a writable pointer in C and an exclusive borrow in Rust. Its address must meet the same alignment and disjointness rules as an edited product. The caller sees completed writes even on refusal. Use `val` for a private copy. [Core result publication](../../core/spec/SPEC.md#result-publication-and-visible-writes)

The native host must preserve each entry's types, backing, outcomes and validity guards. An external batch checks provider signatures and public names before emitting C files. A package can place several workers in one object. Private declarations still require their own grants. The binding contract covers invalid representations, ownership, aliasing, callback reentry, threads, suspension and unwind policy. A wire codec defines transport independently of in-memory layout. Supply explicit layouts for C objects and use the generated bindings for Rust. [Checked packages](../../core/design/packages.md) · [Core host admission](../../core/spec/SPEC.md#vc-013)

To call `ambient_f32_add` from a logical procedure in a package, select
`ambient_f32` from `std`. In the final host manifest, set
`trust = ["std@1/ambient_f32.vive"]` under `[native]`. The addition uses
the caller’s rounding mode and can set sticky flags or trap on an
enabled exception. If the entry also reaches an ordinary `fp.add`,
its wrapper checks for deterministic
floating-point controls before executing either operation. See the
[paired rule and rounding example](../../core/spec/SPEC.md#declaring-ambient-operations).

A status-only Core C export in the default pointer ABI returns `bool` without result pointers and spells an empty parameter list `(void)`. Preflight checks the views, and each exit follows its declared write and refusal rules. Surface scalar exports publish scalar words or a tag and payload. The optional Core C11 struct carrier places its call status alongside the word results. A successful call can carry a Surface `Err`. Check the call status before interpreting the outcome tag. [Core host results](../../core/bench/host-results/README.md)

**Calling a Core assembly leaf.** Use `asm fn` with ordinary typed inputs and results. A leaf can provide several implementations
of one checked frame. For example, `target x86_64 cpu.avx512f cpu.avx512cd`
requires both features at runtime. The first matching alternative in source
order runs. If none qualifies, the leaf refuses and the caller can take a
portable path. On Linux AArch64, a requirement such as
`__ARM_FEATURE_CRC32.HWCAP_CRC32.crc` admits a baseline build when
the OS advertises the instruction. A build targeting CRC needs no
runtime query. Grant the declaring module's `asm:` origin in `[native].trust`
when building the package. [Core assembly rules](../../core/spec/SPEC.md#native-assembly)

List live word inputs after `operand rm` in a target section to allow
register or memory sources for those words. Their values are captured
before the instruction block and can be read after stores to a borrowed
view. Each named operand's instructions must accept both locations.
Use `operand scratch src src_len` to advance a private pointer and
count inside one instruction block. Select each input individually.
The C compiler gives every selected live word, view address or length
its own initialized early-clobber register. Its final value expires
when the block finishes. The caller keeps the original descriptor
and the block must respect its borrowed bounds. Operand modes are
scoped to the current `target`, with one mode per name.
[Multi-target example](../../core/tests/integration/native_assembly/memory_inputs.vive)

A private instruction leaf can read a `slice<T>` of plain native elements
directly. The leaf gets the original address and element count. A caller
can lend the same slice to its portable fallback. See
[`last_stop`](../../core/tests/integration/native_assembly/segments.vive).

Use `entries:slice<bytes>` for a sequence of read-only byte regions. `block = entries[i]` borrows one region. Its length can be zero. An index outside the sequence refuses. Each byte access checks the selected region’s extent, and its loan retains the input origin. [Segment example](../../core/tests/integration/native_assembly/segments.vive) · [C descriptor requirements](../../core/spec/SPEC.md#vc-013)

An inline export can reach a private assembly leaf under that exact origin grant. Selection uses the header caller’s architecture, feature flags and `VIVE_DISABLE_ASM`. A target-only private leaf with no parameters or results can probe an alternative before a portable fallback. [Header conditions](../../core/spec/SPEC.md#native-export-metadata)

A `local` entry such as `"read.vive#compact"` selects a concrete worker by its package-relative file and procedure name. When reachable from a C export, it has a separate worker unit with the same local import policy. Selecting a worker adds no C entry and leaves the procedure’s visibility unchanged. Callers may still import eligible definitions.

A file and procedure selector in `native.inline` requests early native
inlining wherever a caller already has an eligible local definition.
The request follows indexed edits through eligible workers that select
a resident or adapt its frame for one call. The checks, both exits,
visibility, ABI and separate calls stay unchanged.
The `native.inline_in` table maps a source selector such as
`"lib.vive#twice"` to additional worker names for that entry alone.
A bare name selects a procedure in the same file. A file-qualified
name selects a procedure in the named file. The entry may select itself
to request inlining of the local implementation into its adapter.
[Select a helper](../../core/design/packages.md#inline-a-helper-at-its-vive-call-sites)

For [VC-013](#vc-013), the final package can map a declaring
module’s exact origin to a relative C include name under
`[native.headers]`. The include follows each C unit or inline body
that contains the provider. It appears after the generated types
and before the checked prototypes. The module still needs its
`native.trust` grant. The host supplies the header.

For several files with the same authority and package version, use
the [grouped grant table](../../core/design/packages.md#select-a-native-standard-module).
Under `[native.trust]`, `"asm:wire@1" = "codec crc"` grants only
`asm:wire@1/codec.vive` and `asm:wire@1/crc.vive`. As with `sources`,
use an array for literal paths, including filenames with spaces.

Under `[native]`, `separate = ["arithmetic.vive"]` keeps calls to that file’s shared workers from other generated units on their external ABI, including when `local` is set. Specify a package-relative path from `VIVE_ORIGIN`. Same-file calls may import the body, and an explicit `inline` export embeds eligible bodies in the header up to any linked store worker. The planner selects a compiled worker when a callee takes a store and needs to own or change storage directly. This includes the editor generated for an indexed call. Use `local` to stop expansion earlier.

For an optimized C export, `[native] local` selects host workers that can import eligible callees across packages. For inline exports, `[native] split_headers` puts declarations and code macros in `package-decls.h` and groups inline bodies by declaring source. `package.h` includes the full set. [Core placement and header rules](../../core/spec/SPEC.md#native-export-metadata)

Use `[native] signatures = "packet_api"` to let a dynamic client read the
library's [C function signatures](../../core/design/packages.md#read-function-signatures-from-a-library).
Moving a procedure between Surface and Core preserves its row when its
checked host interface stays the same.

An [inline worker](../../core/design/packages.md) may keep a variant
while it lends or transfers another field. On a fault it cleans up
the active arm of the retained variant.

A status export can retain `slots<T>` and `buffer<T>` owners across
C or C++ calls. Pass an editable handle or a shared `ref` to it.
Both ordinary exits preserve the owners. A fault disables editable
handles until reset. Residents must support disposal and cannot hold
call-scoped loans. A buffer exposes its initialized elements to a
host span only when they have an unrestricted C layout. Other
residents stay opaque. A procedure can lend a public part of an
opaque record or an active variant payload.
[Handle lifecycle](../../core/spec/SPEC.md#copying-a-buffer-or-keeping-a-slot-store)

A result such as `part:slice<Item>@store` or `head:ref<Item>@store`
lends existing data to the host on success. A retained input reference,
slice or handle can back the loan. The caller must finish using the
result before editing, moving or releasing the backing storage.
[Typed C++ caller](../../core/design/packages.md#grow-a-buffer-and-lend-its-contents)

A fresh result such as `image:Image` can place a private mobile
record with owned stores in a vacant C++ `vv_val_Image`. Read it
through `image:ref<Image>` or retain it through `edit image:Image`.
An open method can lend it as `image:ref<Image>@self`. The caller
must end the loan before changing the owner. An overlapping edit
through a callback is invalid.
[Inline ownership](../../core/design/packages.md#own-a-private-record-in-the-caller)

An export can lend a private field of a retained owner. For example,
[`print_parts`](../../core/tests/integration/packages/queue/image.vive)
returns `whole:ref<Print>@job` and `ticket:ref<Ticket>@job`. Both loans
depend on `job`. For a private owner type `X`, a C++ shared input
accepts an owner lvalue or a read-only `vv_ref_X`. With `v` naming
`vive::borrowed`, `v::get_if<v::vive_print_parts>(saved)` returns
the two readers together as an optional tuple. A host method can
return that same tuple, including refusal. A copy of either reader
cannot edit or transfer the value. Keep `saved` live and at the same
address. End both loans before editing, moving or resetting it.
[C descriptors and callback results](../../core/spec/SPEC.md#vc-013)

To pass a private mobile product, variant or fixed array to a `take`
parameter, end its loans and pass the original C++ `value_owner` with
`std::move`. A failed entry check leaves ownership unchanged. Once the
worker runs, the declared exit decides whether the same carrier keeps
the owner. In [`advance_ticket`](../../core/tests/integration/packages/queue/image.vive),
`! newer` returns the ticket on refusal. Success moves it into
`current`. A worker fault leaves both carriers vacant.

A C++20 host can [pin an owner](../../core/design/packages.md#keep-a-version-alive-across-a-callback)
with `vive::local_shared<T>` when a callback might replace it.
Keep every handle on one thread. Copy a handle to retain read access
through the last use of a loan. An edit requires sole ownership.
For a versioned update, the host may also lend a fresh target and
the pinned original. Surface sees ordinary `edit` and `ref` parameters
and can decide whether to publish a fresh version.

For repeated calls from C++, `call_sites` reuses range checks while you supply storage each time. With `bound_calls`, bind all pointers and counts once. Keep the retained storage and output locations valid. With `slice<bytes>`, keep the table and each descriptor fixed until reset. You can update the payload bytes between calls.

A [watched loan](../../core/design/packages.md#watch-the-arguments-that-can-change)
can provide a different reader on the next call. When writable
storage stays fixed, the binder can reuse its separation checks for
unchanged readers. The handle and its package identity are checked
on each invocation.

Bind a taking input as an lvalue. Each call must supply it again at
the bound address, as in `vive::borrowed::call(advance, std::move(newer), expected)`.
[C++ ticket example](../../core/tests/integration/packages/queue/client.cc)

To supply a fresh loan to a bound worker, list the public name of the flat borrowed input under [`native.reborrow`](../../core/design/packages.md#pass-a-fresh-loan-to-a-bound-worker). Pass it and any by-value inputs in declaration order. The worker checks for the same address and count and uses the pointer from the current call. A matching single-method interface can pass the loan directly. A one-element `slice<T>` or `mutview<T>` can supply one shared or edited object of the same type. The adapter checks the count and the bound address. All adapters run the same checked procedure. [Lifetime requirements](../../core/design/packages.md#bind-stable-storage-once)

Core rejects C11 keywords as foreign symbols and granted destructor symbols. Sparse storage reserves the exact helper names `vv_slots_find` and `vv_slots_mask`. Byte-prefix scans reserve `vv_byte_mismatch` and `vv_byte_word_mismatch`. Raw C providers must avoid `main` and the `vv_rt_` prefix used by the frame runtime, generated workers and private helpers. Linking those workers leaves public names such as `vive_init` available. Target admission and declaring-module grants apply independently of the generated Core name. [Core symbol rules](../../core/spec/SPEC.md#vc-013)

**Native arithmetic.** A framed declaration such as `ambient fn scale = f32.region_expr x0 * from_i32(x1)` permits target arithmetic in a checked loop. The signed input must fit its width. Use `ambient fn energy = f64.region_expr ordered x0 + x1*x1` for an ordered recurrence, including an accumulator stored in a byte view. The target compiler controls multiply-add contraction and the exception flags raised by a comparison in the data pass. For example, a vectorized less-than on a quiet NaN can set `FE_INVALID` while producing 0. Core checks the loop's access bounds and input widths before entering the native region. If those checks cannot establish the required geometry, execution uses the ordinary checked worker. [Native loop arithmetic](../../core/spec/SPEC.md#native-loop-arithmetic)

Private `lrint` and `llrint` expressions return integers under the native rounding environment and target C widths. Core's native module selection and private typed assembly require authority from the declaring module. These are Core target capabilities. [Target admission](../../core/spec/SPEC.md#vc-013)

### Rust bindings and owned values

The borrowed Rust binding calls the checked native worker. With a refusal payload, `evaluate` returns `Result` even when both exits return the same place. Otherwise it returns `Option`. Rust keywords use [raw identifiers](../../core/spec/SPEC.md#vc-013) such as `r#type`. It accepts constructible, copyable inline records, variants and arrays. It can lend shared or exclusive bytes, typed views, slices, records and strings for the duration of a call. A returned reference, slice or view borrows its named lenders. Rust accessors preserve each projection's call-scoped lifetime. Attached positions stay in the worker. A word-facing interface may use internal floating arithmetic subject to Core entry checks. The exposed formals still use their declared host types. [Core host bindings](../../core/spec/SPEC.md#vc-013)

Core's experimental `nativeOwn` packages a checked graph with explicit grants for opaque Rust values inside ordinary owners, resident loans rooted at a receiver and synchronous incoming `&[u8]`. Admission requires compatible target geometry, live objects, valid borrowed payloads and non-unwinding providers. Moving an owner across threads requires a thread-neutral provider assertion and the transitive Rust bounds. A freestanding anchored or paired record depends on a live view that this host cannot represent, even if the record is disposable. The dependency occupies no runtime field. Surface must retain the dependency or reject the connector.

The owning API offers by-value inputs and `Slot<T>` companions with explicit live or vacant states. Invalid entry occupancy performs no C call or transfer. Once the worker starts, either ordinary exit can consume inputs. Recover occupancy from the selected exit. Private storage placement and C access qualifiers depend on analysis of complete inline footprints, distinct outputs, disjoint backing, pointer origins and address-observing providers. This experiment covers the named Core host path. [Owning host contract](../../core/spec/SPEC.md#experimental-owning-rust-host) · [Component evidence](../../docs/spec/results/core-owning-host.json)

## Traversal and parallel work

<a id="vc-014"></a>
### VC-014 - Structured traversal preserves access and indices

The [serial byte walker](examples/byte-walk.vive) visits `count` cells
starting at `first`. Each visit passes the private helper an editable
one-byte window and the index in the original input. A bounds refusal
skips the helper and preserves earlier writes. On either ordinary
return the window closes and the caller can use the full input again.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/byte-walk.vive walk hex:0a141e2832 2 3 3
```

The helper adds the index plus one to the byte, then refuses at index 3.
Reference reports `err` and the bytes `[10,20,33,44,50]`. Both writes
survive. Changing the last argument to 6 lets the final visit write 55
at index 4.

The [Lean client](../../proofs/lean/checks/TraversalCalls.lean) checks
the window, callback index and visit order in the selected Reference
program. The draft walker also has [native observations of eight cases](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/libraries/scoped-byte-traversal/README.md#observe-callback-entries-and-returns)
at its original revision.

#### Split an edit across two workers

The [window example](examples/traversal.vive) clears a mutable byte view. The child receives `[0, cut)`. The caller runs the other worker on `[cut, len)`. If the length is odd, the second window holds one extra byte.

<!-- vive:check -->
```vive
fn zero_window(edit values:mutbytes)
  for place value in values
    value = 0

pub fn zero(edit values:mutbytes) !{spawn}
  cut := values.len / 2
  scope
    left := spawn zero_window(edit values[..cut])
    foreground zero_window(edit values[cut..])
    await left
```

The two workers edit disjoint regions. Each loop uses indexes local to its window. An operation that needs an index in the original input must add its window’s starting offset. The scope joins the child before the caller regains access to the full view. [Launch refusal and observation](#vc-008)

<!-- vive:run -->
```sh
./vive run surface/spec/examples/traversal.vive zero hex:0102030405
```

```json
{"status":"ok","result":[],"mutableBytes":[[0,0,0,0,0]]}
```

<a id="candidate-structured-parallel-traversal"></a>
#### Scope of the traversal model

The broader [Core Plan API](../../core/spec/SPEC.md#vc-014) specifies visitation and logical indexes for an automatically partitioned traversal. Its proposed [Surface connector](https://github.com/vive-code-lang/vive/issues/75) would have to preserve those properties, including on launch refusal and serial fallback. The example above explicitly chooses the partition and workers.

Core separately supports serial packed-byte maps with optional reverse source-element visitation and forward destination writes. Each element retains its declared byte order, and reverse maps require separate disjoint views. This Core form adds no Surface syntax or parallel traversal connector.

Use a `static table` of layout names and `static for` to generate a concrete map for each selected combination. [Core layout-family example](../../core/spec/examples/storage-layout-family.vive)

## Elaboration and admission

<a id="vc-015"></a>
### VC-015 - Surface must justify its translation

The [Lean specification](../../proofs/lean/README.md) shows how to certify a Surface module and prove a property of its selected Core entry. Each theorem identifies the source form it interprets and the assumptions on inputs and providers.

A conforming implementation performs source/lexical validation, name resolution, contract inference, ownership/effect/dependency checking, and lowering into an explicitly selected Core profile. It retains source spans and required evidence. The exact generated graph and host entry then undergo Core admission. A Core acceptance result is not by itself a proof of the meaning of the originating Surface program.

![A small token of intent crosses elaboration and admission before execution](../../assets/spec/lowering.gif)

Each advertised connector needs accepted and rejected source examples, retained generated Core, independent outputs/errors, resource outcomes and a declared proof/native boundary. A source feature with no valid implementation in the chosen target is rejected as unsupported. Hand-authored lowering fixtures are useful acceptance witnesses, not an implemented translator.

## Optimization and observable behavior

<a id="vc-016"></a>
### VC-016 - Profiles preserve semantics

Development, size and speed profiles must agree on values, effects, ordering, failure behavior and terminal duties. A required safety check must succeed for compilation to proceed. If an optional optimization runs out of time or cannot establish its premises, execution uses the original checked operation.

For example, a loop that writes fields in successive records might refuse while processing its third record. The caller can observe the first two records and any completed fields in the third. Before combining stores, Core must establish the necessary byte ranges and dependencies, including the extent of each borrowed window. The transformed program must preserve those visible writes and their order.

Range facts, initialization, storage bounds, aliasing claims and native attributes apply only to the subject their evidence describes. A mutation invalidating a fact removes it from subsequent reasoning. Static ownership and scope evidence may be erased when unobservable. Cleanup discriminators, synchronization and observable protocol state must retain their behavior.

For the premises of individual optimizations, see [Core VC-016](../../core/spec/SPEC.md#vc-016). It covers packed byte maps, equality and copy loops, narrower private storage, bounds checks and native rendering. The [earlier Surface notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#optimization-and-observable-behavior) retain the specific modeled proofs and their native boundaries.

## Deployment and implementation limits

<a id="vc-017"></a>
### VC-017 - Runtime roots are explicit

A host can build a package's `[exports]` from C sources with
`vive package emit PACKAGE -o DIR`. The [Core export report](../../core/spec/SPEC.md#native-export-metadata)
lists the generated units and required runtime sources. C and C++ callers
include `package.h` and use the same C ABI and provider grants.

To expose a procedure's checked body to a C or C++ compiler, add its
exported C symbol to `inline` under `[native]` in `vive.toml`. For
`scale = "vive_scale"` under `[exports]`, use `inline = ["vive_scale"]`.
Core checks every reachable worker, including its borrows and ambient
grants, before emitting the header. Eligible workers can borrow byte
views and typed references, slices or views of C values. A direct
`vive_scale(x, &out)` call uses the header body. Taking `&vive_scale`
uses the library symbol. To pass the local header function to a callback,
use `VIVE_INLINE_FN(vive_scale)`.
[Eligible workers and caller requirements](../../core/spec/SPEC.md#native-export-metadata)

For a C++17 host, `vive::entry<Function>` is a typed pointer to
the locally visible header entry or, if there is none, the external
function. Include the desired bodies before instantiating the selector.
C++20 span and handle adapters also have a single address. A handle
parameter accepts an lvalue of the required type and permissions.
It forwards the original descriptor without moving or copying it.
[Passing exports to C++ templates](../../core/design/packages.md#pass-an-export-to-a-c-template)

C++ buffer owners expose `empty()`. A typed buffer lvalue also lends
a reference through `buffer[i]` under the same rules as `buffer.span()[i]`.
[Buffer example](../../core/design/packages.md#grow-a-buffer-and-lend-its-contents)

An inline entry can forward a `slots<T>` or `buffer<T>` argument
or a shared reference to either.
Keep the store live on both ordinary exits. In the
[queue example](../../core/tests/integration/packages/queue/lib.vive),
the entry can test `mode` and call `queue_length(edit state)`.
Both editable and shared handles permit length, capacity and occupancy
queries. A shared reference also permits checked element borrows and
read-only windows. For example, `queue_capacity` reads the capacity
of a deque inside the queue. The private record can hold buffers and
slot stores. The header only needs a resident's type when the code
uses the resident itself.
The [image example](../../core/tests/integration/packages/queue/image.vive)
returns a slice anchored to the shared store. The caller must keep the
store alive and unchanged while the slice is in use. In `paint_pixel`,
an editable owner lends a mutable window into its buffer field for the
duration of a call. To resize the buffer, forward it to a compiled worker.
Select the worker with `local = ["lib.vive#queue_length"]` under
`[native]` and link the matching library. The worker must be callable
without saved banks. Even when `mode` is zero, the entry performs
the [ordinary handle checks](#vc-013). Refusal preserves prior edits.
A fault disposes the editable stores and disables their handles.
[Forward a store from an inline entry](../../core/design/packages.md#forward-a-store-from-an-inline-entry)

**Native projects.** A root `vive.toml` can select programs in `[bin]` and tests in `[test]`. Each entry takes no inputs. Success with no result exits zero. A single result word supplies an exit code from 0 to 255. Refusal and larger values exit 1. The host supplies arguments as bytes. A `std` dependency selects installed modules. Foreign authority still comes from the final host. [Project commands](../../core/design/packages.md) · [Formatting and serialization](../../core/std/serialization.md)

The [OS library](../../core/std/os.md) uses mobile resources for files, TCP streams and child processes. Close consumes a stream on either exit. Wait consumes a child. Refusal outputs carry platform errno. Full transfers can fail after a visible prefix. The provider and OS implement the system calls. The scheduler certificate supplies no guarantee of disk durability or network completion.

Pure kernels require no scheduler, dynamic type registry, garbage collector or networking runtime merely to use Surface syntax. Features with genuine runtime work declare their dependencies and costs. Deployment accounting includes required libraries, metadata, host runtimes and sidecars. A source-level token saving does not establish smaller or faster native artifacts.

Each target advertises supported numeric families, layouts, foreign capabilities and resource/async features. A Wasm numeric control does not imply Wasm support for all Core profiles. Unsupported target features are diagnosed before native emission. Implementation limits are documented, deterministic and distinct from language arithmetic semantics.

#### Build an executable with fixed inputs

<a id="s-build-001"></a>
**S-BUILD-001 - Size optimization for standalone builds.** `./surface/vive build` binds scalar inputs at build time. The compiler binds live scalar inputs in declaration order and checks their declared domains. For an existing closed executable `main`, it compiles the checked graph directly. Otherwise, a generated `main` calls the original entry in its resolved file graph. The caller retains the protocol grants and launch bound. It assigns a raw word row to each scalar result, edit or returned take in formal order on the exits where it is live. A vacant row contains `null`. Signed integers use the 64-bit word encoding, Booleans use 0 or 1, and floating values preserve their bits. Use [`run`](#s-tool-001) for Surface JSON or [`build-lib`](#s-build-002) for arguments supplied at each call.

When binding a service published by another file, `build` and
`emit-core` give the generated caller the protocol imports its grants
require. Procedures written in the forwarding file still need their own
imports to use those protocols.

When `emit-core` copies the procedure, its generated `main` can name a
scalar domain through an alias visible in that file.
A generated `main` that imports the entry needs a public name for each
scalar domain in its frame. `emit-core` uses a public domain or an alias
from the imported files. If neither is available, `S_INPUT` identifies
the slot. `run` and `build` can use a private domain directly.

With no inputs to bind, `build` and `emit-core` can use an executable
`main` with protocol grants, several result slots or none. A file may
publish a service as `main` through one or more imports. A direct build
preserves that entry's status, rows and protocol receipts. Both direct
builds and generated scalar callers report profile `frame`.
[Build a service](../BUILDING.md#build-a-service-with-no-inputs)

`--opt 2` (default) selects `-O2` and `--opt s` selects `-Os`. Both remove unused sections at link time. Linux uses separate function and data sections with `--gc-sections`. macOS uses `-dead_strip`. `--opt 0` selects `-O0`. All strategies MUST preserve the observation protocol and program outcomes. Unsupported flags must fail without silently switching strategies. The driver compiles and links to a temporary file beside the destination, sets executable permissions and renames it into place. A compiler or linker failure preserves any existing target's bytes and permissions. [Native build driver](../../core/Vive/Surface/Driver/Native.lean) · [Size and publication cases](../tests/build/size/README.md)

#### Package callable entries for Linux

<a id="s-build-002"></a>
**S-BUILD-002 - Single entry.** `./surface/vive build-lib FILE --entry NAME --output DIR` builds a shared library with a closed public entry. The source can be a standard module name such as `std.search`. The builder checks for local overrides again before publishing the manifest. The default entry is `main`. Select a public name such as `next-value` with `--entry next-value`. Supply arguments at runtime through the generated C header. The builder rejects nonempty `--inputs` and `--map`. Core checks the complete source graph and renders the selected public entry from that graph using the same value-root ABI as `nativeC export-many --value-root`. The selected ABI governs scalar, Bool, copyable outcome, readonly `Bytes` and `Words` inputs, and [record transport](#s-record-006). The generated C MUST compile against the generated header, and unresolved required providers MUST fail at link time. Native rendering, the C compiler and the platform ABI are trusted.

The C symbol defaults to `vive_entry`. Use `--export-name` to choose an ASCII C identifier beginning with `vive_`. Callers MUST inspect the [Core result flags](../../core/spec/SPEC.md#returning-a-c-struct) before reading payloads. Read success fields when `ok` is true. A successful value can itself be a tagged `Err`. An entry with refusal fields also has a `refused` flag. Read those fields when `refused` is true. Entry rejection, a fault and a refusal without fields return a zero-initialized struct. [Independent C consumers](../tests/build/library/CONTRACT.md)

The bundle contains `libvive.so`, `<symbol>.h`, `api.json`, the Vive license and notice, and `manifest.json`. The manifest records the source revision, public API fingerprint, symbol, call strategy, optimization and byte identity of each distributed member. Specify a new directory with an existing parent. Any existing destination, including an empty directory or symlink, must be rejected intact. The builder compares source contents and resolved import targets with the graph used for export, then publishes the manifest last with no replacement. Readers MUST treat a directory without its manifest as incomplete. On a failed build or stale input the producer removes only files it created. The completion marker provides no guarantee of crash durability or exclusion of concurrent writers. [Bundle publication](../tools/native_library.py)

<a id="s-build-004"></a>
**S-BUILD-004 - Multiple entries.** Use `build-lib FILE --entries NAME... --output DIR` for one or more distinct public entries in selection order. Omit `--entry` and `--export-name`. Each entry must be an ASCII identifier, and generated header names must be distinct ignoring case. The complete graph, including unused declarations, must pass admission. Each selected entry must be visible and satisfy the requested ABI. Core renders all the selected roots from the same checked graph. A local `repr C` record keeps the same C name across single and grouped exports, independent of the checkout directory.

The group contains one `libvive.so`. Each entry has its own `vive_<entry>` symbol, header, API and fingerprint. The umbrella header `vive.h` includes those generated headers. The ordered manifest has status `built-native-library-group` and inventories the distributed files, including the license and notice. The single-entry rules for payloads, freshness and publication apply to the whole group. If a public C header needs host types, the builder includes `vive-abi.h` in the bundle. Both modes accept `--opt 0|2|s`, [call planning](#s-build-006) and [compact layout](#s-build-008). [Group builder](../tools/native_library_group.py) · [Entry validation](../tools/export_groups.py) · [Group cases](../tests/build/library-group/CONTRACT.md)

#### Build with a checked Core provider

For standalone file commands, each `--core-library FILE` selects a
provider. The [frontend service](../BUILDING.md#call-the-frontend-from-a-tool)
accepts the same paths in its `providerFiles` array. An export to
standard output anchors imports in the working directory.

<a id="s-build-003"></a>
**S-BUILD-003 - Check and capture the providers.** [Standard modules](../../core/std/modules.md) import the declarations they use. Pass `--core-library FILE` for each separate provider of an interface. For `build-lib`, the running Surface compiler checks the selected providers by default. `--core-query interpreted` and `--core-query compiled` select a separate declaration query. `--lake PATH` or `LAKE` selects the external toolchain and defaults to interpreted mode.

The provider profile covers ordinary word calls, scalar results and named outcomes, and retained readonly byte or word views. Each binding, including an unused declaration, must satisfy the provider contract. The selected entry must also satisfy the native value ABI. Ownership transfer, mutable or host carriers, stored Core variants, private operation units and native records require separate admission. Provider selection grants no foreign or assembly authority. For source emission, see [S-EXPORT-002](#s-export-002).

1. Resolve each `import proc` to a unique public worker. Capture the client, the providers and their dependencies with their original module namespaces, lexical scopes and private grants. A dotted standard name and a quoted local path can select different files with the same relative name. A provider path or a relative import can resolve through a symlink. Absolute import syntax is invalid.
2. Compute each public API, header and C body from the same checked graph. Temporary edits to source files after capture cannot change the generated code.
3. Check the providers [independently of the client](../../core/spec/SPEC.md#declaration-queries). Their selected roots and file contents must agree with those used to generate the library.
4. Before publishing the manifest, check the source bytes, command lookups and import targets again. A stale input prevents publication. Record the provider revision, the number of distinct provider files and the number of additional client files. [Native tests](../tests/component/test_provider_library_group.py) · [Original relocation study](../tests/build/library-provider/CONTRACT.md)

<a id="s-build-005"></a>
**S-BUILD-005 - Shared providers for a group.** With `--entries`, reject empty selections, duplicate or invalid identifiers, case collisions and conflicting flags before querying the providers. Generate all selected entries and their canonical APIs in selection order from one checked graph. The group manifest reports provider provenance for the entire selection. [Bundled providers and C caller](../tests/build/library-provider-group/README.md#build-with-bundled-providers) · [Explicit provider cases](../tests/build/library-provider-group/CONTRACT.md) · [Earlier refusal and adoption](../tests/build/library-provider-group/ADOPTION.json)

#### Lower calls

<a id="s-build-006"></a>
<a id="s-build-007"></a>
**S-BUILD-006 through S-BUILD-007 - Calls in exported procedures.** The logical reader preserves calls to the selected helpers in the checked Core graph. A group can expose several roots from that graph. Arguments and exits follow the selected declaration, including returned loans and error payloads. [Inspect a callable export](../CALL_SHARING.md)

#### Choose the ELF layout

<a id="s-build-008"></a>
**S-BUILD-008 - Compact Linux libraries.** For either `build-lib` mode, `--link-layout compact` adds `--strip-all` and `-z noseparate-code` independently of optimization and call strategy. The linker receives `--fatal-warnings` so a diagnostic about an ignored option fails the build. Unsupported options must fail before publication. An explicit layout adds `link_layout` to the manifest with its name, transformation flags and diagnostic flags. Omitting the option selects the default flags and manifest schema. Other commands reject this option.

Stripping removes ordinary symbol and debug information while retaining the dynamic exports used by callers. Readonly data may share executable pages. The layout MUST preserve stack and RELRO policy and exclude writable executable segments. Public APIs, fingerprints and generated headers use the ordinary bundle contract. For size comparisons, count all delivered files, including the layout metadata. [Paired layout controls](../tests/build/compact-layout/CONTRACT.md) · [Recorded bundle sizes and limits](../tests/build/compact-layout/QUALIFIED.json)

## Diagnostics and tooling

<a id="vc-018"></a>
### VC-018 - Errors retain the source cause

For a linked type or procedure, prefer a spelling visible at the error site. An imported body can use a different alias than its caller. A declaration named `found` leaves the word `found` in the [diagnostic text](../tests/component/test_module_lexical.py) unchanged.

In an editor diagnostic, a file name can contain colons, spaces or digits. The server uses the longest known path with a valid source address after it and publishes a diagnostic for an open file against its current text and version. [Document choice](../../proofs/lean/ViveProofs/Diagnostics/Editor/Choice.lean)

Native [debug information](../../core/design/debugging.md) maps selected instructions to their authored file and line through specialization. `--debug` retains worker frames except for explicit tail transfers. `--debug-info` permits inlining. Combined instructions can share a source site, eliminated instructions may have no address, and columns and variable types can refer to generated C. Public export names and ABI remain unchanged.

The [language server](../../editors/vive/README.md) resolves visible symbols through checked declarations. With `--project DIR` it uses the package's modules, features, selected implementations and archived contracts. Unsaved editor contents take precedence over disk. A versioned edit proposal does not write the file or buffer. An archive can supply a signature without a navigable definition.

Report the originating source span and the most specific known category. Use a row when no trustworthy token position is available. Preserve relevant declaration sites when known. A frame authority mismatch is `S_FRAME_ORIGIN`, rule `S-FRAME-001`, category `semantic`, not a syntax error. Its related rows identify the requested parameter and the supplying frame when available. A Core rejection with no more specific code uses `S_CORE_REJECTED` on the wire. Surface token errors use the lexical source site, including its column before static blocks are dedented. Generated Core errors are mapped back to the Surface operation and preserved as diagnostic detail. A suggestion is not an automatic semantic change. Structured edits must preserve comments, names, visibility and the canonical source meaning.

A Reference fault reports the recorded file and line and the procedure’s source name. Import qualification and generic specialization retain the lexical name for this message. The issuing frame also identifies the selected worker symbol. [Source of the name](../../proofs/lean/ViveProofs/Diagnostics/Specialization/Restored.lean)

Adapter selection for an exclusive slice or resident edit reports a missing procedure at the requesting instruction or binding. A signature diagnostic uses the declaration site, and a rejected operation uses its own site. [Selection diagnostics](../../proofs/lean/ViveProofs/Diagnostics/SliceIssues/Origin.lean)

The CLI must distinguish syntax, type and admission errors, unsupported capabilities, Reference limits, runtime outcomes and host failures. Use `./surface/vive` for standalone Surface modules and `./vive` for project directories. The [build guide](../BUILDING.md) lists the commands for each source form.

Use `./vive signature FILE` to list visible calls, or add
`--entry NAME` to inspect one. It resolves the declaration headers.
Each nominal type uses its local name or the shortest visible import
qualifier. If neither is available, it keeps the qualified identity.
Logical inputs and results use `&T`, `T[]` and `T[N]` with their
declared lenders. The `frame` lists the physical slot types and exit
masks. Package signatures follow the same spelling. For named places, the query
shows a `binding` with fresh locals and an `assignment` to existing
places, or a `statement` when there are no success results. These
forms propagate refusal. The `explicit` form supplies the entire
frame and names a refusal label. If the file can name ordinary
families or fragments, `templates` lists them in name order. Each row
reports the declaration site, ordered parameters, text defaults, capture
types, whether an indented body is required, and an `instantiate` or
`expand` call. A published signature has kind `signature`. An input group
offers a `splice` with its parameter types, loan paths, modes, defaults
and field openings. A whole signature offers a `header` using `fn` or
`proc` and reports type parameters, both exits, the physical frame,
`result_defaults` and `cold`. Actual arguments are checked at expansion. Imported template rows
use the names visible in the entry file. Select a hyphenated name with
`--entry layout.count-rows`. The returned call uses backticks, as in
``expand layout.`count-rows`(row)``. A package signature also quotes
import components when needed, as in ``import `row-kit`.layout``.
The dependency key remains `row-kit`. A visible
procedure and template of the same name can both appear under `--entry`,
in `signatures` and `templates` respectively. For a private imported name,
the diagnostic can identify the declaring file and its visibility. A
mode mismatch identifies the formal and the required argument form.
[Signature query](../README.md)

#### Integer inputs and results in JSON

<a id="s-tool-001"></a>
**S-TOOL-001 - Typed Reference calls.** File and package `run --entry` commands bind live inputs in declaration order. A file lists public procedure re-exports under their selected names in `api`. A typed call, fixed-input build or callable export by that name selects the same defining procedure through any intermediate selections. A normal return gives `status: "ok"` and `result`. An ordinary refusal gives `status: "err"`, `result: null` and any refusal payload in `error`. One value appears directly. Several appear in declared exit order as an array. An empty success gives `[]`. On either exit, named inline edits appear in `edits`. A worker fault gives `status: "trap"` and exit status 1. The `mutableBytes` arrays show completed external writes in argument order, including writes before a fault.

Inline products and variants must grant copying and forgetting at every
level. Each input requires permission to construct its representation.
Decoding a result requires permission to inspect it. A `pub sealed variant`
permits observation of the selected case and its public payload. JSON cannot
supply such a case as input, even inside another product or variant.

For an input `&T` or `T[]`, Reference borrows a snapshot of one value or
an array of values, respectively. Each `T` must meet the same construction,
copying and forgetting requirements as a by-value input. The borrowed
storage lives for the call. On success or refusal, Reference can report a
fresh loan as a snapshot taken before releasing that storage. A reference
gives its value, a slice gives an array and a byte or typed window gives
a `hex:` string including any padding. No pointer, lifetime, or authority
to edit the original storage crosses the JSON boundary.

A `view<T>` or `mutview<T>` input uses a `hex:` byte region with the
checked C layout of publicly constructible, copyable and forgettable `T`.
A partial final element fails binding. The element count is the byte
length divided by the stride. Restricted fields are checked on read.
Stores preserve padding. The full mutable backing appears in
`mutableBytes`, including writes before refusal or fault.

The following encodings apply at every nesting level.

| Value | JSON representation | Example |
| --- | --- | --- |
| Integer from −(2⁵³−1) through 2⁵³−1, inclusive | Number | `9007199254740991` |
| Integer outside that interval | Canonical decimal string | `"9007199254740992"` |
| `bool` | Boolean | `true` |
| `f32` or `f64` | String with the unsigned IEEE payload | `"bits:2147483648"` |
| Record | Object with exactly the declared fields | `{"left":3,"ready":true}` |
| Variant | Case name and ordered fields | `{"tag":"Err","payload":[7]}` |
| Fixed array | Ordered elements | `[false,true]` |
| Borrowed `host` record | Object with exactly the declared fields | `{"labels":["ok"]}` |
| Borrowed `str` | JSON string, compared as UTF-8 bytes | `"hello"` |
| Borrowed slice of text or host records | Ordered elements | `["a","b"]` |

Bytes in host text are UTF-8. A valid JSON surrogate pair denotes the same Unicode scalar as its literal UTF-8 spelling.

Use one `--inputs` token per input or a single JSON array of inputs. Bare decimal integer tokens accept the full carrier range. Inside JSON, a bare unsafe integer, quoted small integer, fractional integer, malformed decimal string or value outside the declared domain gives `S_INPUT`. Floating inputs also accept decimal literals and hexadecimal bit patterns. Quote a decimal negative zero inside JSON. A byte view takes `hex:` and a word span takes `span:`. By-value aggregates require copy, forget and access to their representation. A borrowed host input is an immutable snapshot for this call. Its text and nested records do not appear in `mutableBytes` or escape as results. [Examples](../BUILDING.md#pass-inputs-to-an-entry)

An out-of-domain integer input reports its inclusive bounds and the nominal name visible at the call site, when available. This also applies to fields inside products and variants.

The [integer codec](../../proofs/lean/ViveProofs/Wire/Integer.lean) characterizes exact input and output and the [binary64 theorem](../../proofs/lean/ViveProofs/Wire/Binary64.lean) covers recovery by a binary64 reader. The [scalar call theorem](../../proofs/lean/ViveProofs/Wire.lean) relates the [typed caller’s](../../core/Vive/Compiler/HostCall/Typed.lean) input binder to its output encoding when an admitted Boolean or integer returns with the same bits and type. For example, a raw signed word of 2⁶⁴−1 decodes to −1. A [standalone executable](#s-build-001) and the [native ABI](../../core/spec/SPEC.md#vc-013) expose their physical carriers. The [positional CLI](../../core/spec/SPEC.md#reference-execution-options) reports scalar slots numerically and aggregates in the same typed JSON as `--inputs`.

#### Inspect a package's public callables

<a id="s-tool-002"></a>
**S-TOOL-002 - Checked package signatures.** Run `./vive signature ROOT [--entry NAME]` on a source package or its `.vpkg` archive. Each public spelling selects the checked declaration that defines it, including a reexport from a dependency. If the package root and its module `packet` both publish `valid`, use `--entry valid` for the root and `--entry packet.valid` for the module. Omit `--entry` to list both. A private or unknown spelling gives `S_SIGNATURE`. Each supplied module descriptor MUST agree with its registered origin.

To inspect one worker, use `--entry file.vive#worker`. Use the implementation file relative to the root package. For a generated worker, select the file that instantiates the family. The reported declaration still points to the defining source. This query returns its local row even for a private worker. It cannot select a file from a dependency. The row’s `public` flag says whether the package publishes the worker.

The ordinary `signatures` list is sorted by public name. Each row gives the defining source location, type parameters, labeled inputs with modes and defaults, results on both exits, physical frame and example calls. In a public call, visible storage groups use their published aliases and the same import qualifier as the worker. Type names use the publishing module's aliases. A nominal hidden by a type parameter uses a qualified name. Without a public spelling it appears as `package@version/path.vive::Name`. The same label identifies an unpublished named frame or a type declared only in an exit mask. Two aliases for one worker each have their own row. The `templates` list describes [published templates](../../core/design/packages.md#publish-source-templates), including their defining locations and calls through the selected import. When a template and procedure have the same name, the query returns both. The query works without the implementation bodies required by Reference.

A declared `!{spawn}` appears as `"effects":["spawn"]` even if the implementation never launches. The compact signature report omits `effects` for other declarations. For a private unannotated function, admission infers any requirement from its body. [S-EFFECT-001](#s-effect-001)

The [query theorem](../../proofs/lean/ViveProofs/Signatures.lean) covers the public [compiler request](../../core/Vive/Compiler/Package/Signature.lean) after the driver supplies module descriptors, declarations and templates. It relates the sorted reply to each selected public alias and its [defining header](../../proofs/lean/ViveProofs/Signatures/Projection.lean). The same proof module relates each template row to a published name and the definition it selects. For unique public names, a permutation of the same selected metadata preserves the reply. For local queries, `worker_origin` relates a match to its package, file and source name. These proofs assume the Python driver's inputs.

## Compilation budgets and agent cost

<a id="vc-019"></a>
### VC-019 - Checking is bounded and reproducible

Source checking is independent of cache hits and worker scheduling. Sharing decisions limit expansion during planning. They impose no source-size, import-depth or frame-width refusal. Host resources, Reference execution fuel and optional optimizer budgets remain finite.

The research target is to solve equivalent tasks with at most half the tokens of idiomatic handwritten Core while preserving the same guarantees. Measure both the complete authored source and all agent work, including setup, tool feedback, repairs and failed attempts. The [study protocol and development results](../TOKENS.md) define matched-source ratios, paired agent-work ratios and cost per accepted task. The held-out comparison for production syntax selection remains open.

## Compatibility and editions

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

This specification, its Core companion and the shared compatibility manifest form one reviewed edition. A change to meaning, outcomes, access, custody, ABI, admission or supported lowering updates both sides in the same logical change. A change affecting one side only records why the companion contract remains compatible. No implementation may claim an unavailable connector on the strength of matching document versions.

Stable rule IDs are retained or explicitly superseded. Breaking changes require an edition/contract revision, migration notes and updated positive/rejection fixtures. Generated HTML is rebuilt from Markdown; it is not edited independently. Relevant Core interface source changes require review of the source lock. See the [maintenance commands and change policy](../../docs/spec/README.md).

<!-- compatibility:start -->
| Contract | Surface | Core target / current boundary | Connector |
| --- | --- | --- | --- |
| [VC-001](../../core/spec/SPEC.md#vc-001) - Meaning and representation | Integers, domains, floats and packed lanes | Typed scalar operations preserve signedness, bounds and the selected overflow policy. | checked procedures |
| [VC-002](../../core/spec/SPEC.md#vc-002) - Evaluation and control | Branches, loops and recursive calls | Each edge must satisfy its destination frame. Recursion need not terminate. | checked procedures |
| [VC-003](../../core/spec/SPEC.md#vc-003) - Every outcome has a contract | Named and anonymous results, products, alternatives and refusal | Calls and matches track the type and live places on each exit. | checked procedures |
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
| [VC-014](../../core/spec/SPEC.md#vc-014) - Structured traversal preserves access and indices | Serial loops, scoped windows and parallel workers on explicitly split ranges. | The formal traversal Plan remains a separate API. Ordinary loops do not inherit its theorem. | Checked calls and workers. Automatic partitioning through the traversal Plan is a candidate. |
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
| [mixed-packages](../../core/tests/integration/packages/mixed_check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015), [VC-017](#vc-017) |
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
| [ambient-rounding](../../core/tests/integration/ambient_f32/check.py) | [VC-001](#vc-001), [VC-011](#vc-011), [VC-013](#vc-013), [VC-016](#vc-016) |
| [bfloat16](../../core/tests/integration/bfloat16/check.py) | [VC-001](#vc-001) |
| [packed-words](../../core/tests/integration/typed_lanes/check.py) | [VC-001](#vc-001), [VC-015](#vc-015), [VC-016](#vc-016) |
| [octet-loans](../../core/std/tests/byte_buffer/check.py) | [VC-004](#vc-004), [VC-005](#vc-005), [VC-006](#vc-006) |
| [typed-modules](../../core/tests/integration/typed_modules/check.py) | [VC-001](#vc-001), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012) |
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
| [family-arithmetic](../../core/tests/integration/source_forms/logical_calls.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-012](#vc-012), [VC-015](#vc-015), [VC-017](#vc-017) |
| [integer-domains](../tests/component/test_integer_domains.py) | [VC-001](#vc-001), [VC-012](#vc-012), [VC-015](#vc-015) |
| [private-value-signatures](../tests/component/test_private_value_signatures.py) | [VC-002](#vc-002), [VC-003](#vc-003), [VC-007](#vc-007), [VC-012](#vc-012), [VC-015](#vc-015) |
| [frame-places](../../core/tests/integration/source_forms/frame_places.py) | [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-012](#vc-012), [VC-013](#vc-013), [VC-015](#vc-015) |
| [ieee-bits](../../core/tests/integration/ieee_bits/check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-013](#vc-013), [VC-015](#vc-015) |
| [package-signatures](../tests/component/test_package_signatures.py) | [VC-003](#vc-003), [VC-012](#vc-012), [VC-015](#vc-015), [VC-018](#vc-018), [VC-019](#vc-019) |
| [source-1.0](../../core/tests/integration/compatibility/1.0/check.py) | [VC-001](#vc-001), [VC-002](#vc-002), [VC-003](#vc-003), [VC-004](#vc-004), [VC-005](#vc-005), [VC-007](#vc-007), [VC-008](#vc-008), [VC-012](#vc-012), [VC-014](#vc-014), [VC-020](#vc-020) |
<!-- compatibility:end -->

## Resource coverage appendix

Each row describes a resource family the design aims to support. Read the middle column for the obligations the checker should track and the last column for the guarantees a driver or external system must supply. The [resource guide](../RESOURCES.md#evidence-and-implementation-boundary) identifies implementations and test evidence by family. The [SSH lifecycle](../../docs/vive/07-resources-and-ssh.md#ssh-lifecycle-contract) works through the proposed contract for sessions and their child channels.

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

When reviewing a change, follow the SF identifier in the first column to the obligation in the [feature guide](../FEATURES.md). The second column links to the shared language rules that govern it. For a specific program, use the [target profile](../../docs/spec/CPU.md) and the corresponding [conformance client](#cpu-conformance) to assess support.

<!-- features:start -->
| Feature guide | Shared rules |
| --- | --- |
| [SF-001](../FEATURES.md#sf-001) - Independent ownership and terminal-duty facts | [VC-004](#vc-004) |
| [SF-002](../FEATURES.md#sf-002) - Dependencies and shared-read/exclusive-edit footprints | [VC-005](#vc-005) |
| [SF-003](../FEATURES.md#sf-003) - Validity distinct from liveness | [VC-006](#vc-006) |
| [SF-004](../FEATURES.md#sf-004) - Representation, relocation, pinning and ABI facts | [VC-001](#vc-001), [VC-013](#vc-013) |
| [SF-005](../FEATURES.md#sf-005) - Transfer, sharing and suspension are separate mobility permissions | [VC-005](#vc-005), [VC-008](#vc-008), [VC-009](#vc-009) |
| [SF-006](../FEATURES.md#sf-006) - Values, owners and effects on every outcome | [VC-003](#vc-003) |
| [SF-007](../FEATURES.md#sf-007) - Compositional products, selected sum arms and generic wrappers | [VC-007](#vc-007), [VC-002](#vc-002), [VC-012](#vc-012), [VC-013](#vc-013), [VC-018](#vc-018), [VC-019](#vc-019) |
| [SF-008](../FEATURES.md#sf-008) - Unique ownership with explicit sharing; resource completion separate from reclamation | [VC-004](#vc-004) |
| [SF-009](../FEATURES.md#sf-009) - Applied, refused and unknown results carry different responsibility | [VC-003](#vc-003) |
| [SF-010](../FEATURES.md#sf-010) - Numeric domains and arithmetic policy separate from representation | [VC-001](#vc-001) |
| [SF-011](../FEATURES.md#sf-011) - Scoped child authority and disjoint editable captures | [VC-005](#vc-005), [VC-008](#vc-008) |
| [SF-012](../FEATURES.md#sf-012) - Scope owns jobs; observations can live in ordinary scoped collections | [VC-008](#vc-008) |
| [SF-013](../FEATURES.md#sf-013) - Linear task results require explicit join or recovery | [VC-008](#vc-008) |
| [SF-014](../FEATURES.md#sf-014) - Cancellation request, acknowledgement and target quiescence are distinct | [VC-009](#vc-009) |
| [SF-015](../FEATURES.md#sf-015) - Publication needs matching release/acquire and valid generations | [VC-010](#vc-010) |
| [SF-016](../FEATURES.md#sf-016) - Actual backing identity differs from pointer or close-token identity | [VC-005](#vc-005) |
| [SF-017](../FEATURES.md#sf-017) - Prefix safety plus explicit bounded session/network progress | [VC-010](#vc-010), [VC-015](#vc-015) |
| [SF-018](../FEATURES.md#sf-018) - Admitted mutable-slice traversal with exact logical indices | [VC-014](#vc-014) |
| [SF-019](../FEATURES.md#sf-019) - Scoped Rust traversal and safe serial spawn-refusal recovery | [VC-014](#vc-014) |
| [SF-020](../FEATURES.md#sf-020) - Finite split-view source and proved serial lowering | [VC-014](#vc-014) |
| [SF-021](../FEATURES.md#sf-021) - Idle-fork elision preserves sibling work and error outcomes | [VC-016](#vc-016) |
| [SF-022](../FEATURES.md#sf-022) - Resolved procedures, explicit outcomes, frames, laws and source maps | [VC-012](#vc-012), [VC-015](#vc-015) |
| [SF-023](../FEATURES.md#sf-023) - Required admission facts versus optional optimization evidence | [VC-016](#vc-016) |
| [SF-024](../FEATURES.md#sf-024) - Dense typed IR, index evidence, replayed lowering and bounded passes | [VC-019](#vc-019) |
| [SF-025](../FEATURES.md#sf-025) - Erase static brands/facts while retaining observable work | [VC-016](#vc-016), [VC-017](#vc-017) |
| [SF-026](../FEATURES.md#sf-026) - Share generic bodies only under semantic/representation compatibility | [VC-007](#vc-007), [VC-016](#vc-016) |
| [SF-027](../FEATURES.md#sf-027) - Matched useful-work, deployment and compiler-cost comparisons | [VC-017](#vc-017) |
| [SF-028](../FEATURES.md#sf-028) - First Defra slices: ordering and K-means traversal | [VC-013](#vc-013), [VC-014](#vc-014) |
| [SF-029](../FEATURES.md#sf-029) - Recursive index eligibility, scoring and order facts | [VC-013](#vc-013) |
| [SF-030](../FEATURES.md#sf-030) - Host-owned pure probe controller | [VC-011](#vc-011), [VC-015](#vc-015) |
| [SF-031](../FEATURES.md#sf-031) - Scan normalization, bounds and residual construction | [VC-011](#vc-011), [VC-013](#vc-013) |
| [SF-032](../FEATURES.md#sf-032) - Resource-bearing pull operators and worker/transaction handoffs | [VC-011](#vc-011), [VC-017](#vc-017) |
| [SF-033](../FEATURES.md#sf-033) - Feature-equivalent product deployment gate | [VC-017](#vc-017) |
| [SF-034](../FEATURES.md#sf-034) - Public Rust-host export for direct ordering views | [VC-013](#vc-013) |
| [SF-035](../FEATURES.md#sf-035) - Surface connector to the admitted traversal Plan | [VC-014](#vc-014) |
| [SF-036](../FEATURES.md#sf-036) - Source-to-Core positive and rejection examples at real call sites | [VC-015](#vc-015), [VC-018](#vc-018) |
| [SF-037](../FEATURES.md#sf-037) - Closed summaries contain every fact imported callers use | [VC-012](#vc-012) |
| [SF-038](../FEATURES.md#sf-038) - Preserve ancestry, source pins and separate proof boundaries | [VC-015](#vc-015), [VC-020](#vc-020) |
| [SF-039](../FEATURES.md#sf-039) - Generic owned records, vectors and indexed/keyed collections | [VC-007](#vc-007) |
| [SF-040](../FEATURES.md#sf-040) - Parallel deterministic type/effect/resource checking | [VC-019](#vc-019) |
| [SF-041](../FEATURES.md#sf-041) - General extensible resource protocols with SSH retained | [VC-011](#vc-011) |
| [SF-042](../FEATURES.md#sf-042) - At least 2x token efficiency versus matched direct Core | [VC-019](#vc-019) |
<!-- features:end -->

## Conformance and open boundaries

The [release checks](../../docs/spec/CPU.md#release-checks) run the current typed clients and preserved 1.x callers. The grammar probe checks syntax independently. Reference, generated C, provider cases and application recovery are separate observations. The scalar-0 controls and the [root numeric frontend](../../docs/vive/18-domain-frontend.md) keep their own evidence.

The general traversal Plan, device and external completion models have separate entry points and assumptions. The held-out whole-agent cost comparison remains open. A CPU application run cannot establish a general native correctness theorem or complete database parity.

## Qualification notes

Use the [CPU conformance table](#cpu-conformance) to find release checks for an implemented contract. For a past run, start with the case that answers your question. Each receipt identifies the source, tool revision and observations to which its result applies.

| Question | Evidence to inspect |
| --- | --- |
| Does an ordering policy return the same outcome when it captures a host root or reads fields directly? | [Source policy](../tests/host-ordering/algorithm/CONTRACT.md), [captured roots](../tests/host-ordering/captured/README.md) and [direct fields](../tests/host-ordering/fields/README.md) reuse 36 stable input histories. Compare root selection, callback counts and trap behavior separately. |
| What did the Source and Core accessor policies return? | The [Source receipt](../../docs/research/results/host-post-scalar-source/summary.json) covers the original histories. The [Core receipt](../../docs/research/results/host-core-comparison/summary.json) also covers 14 controlled histories. |
| Which outcomes crossed a native boundary with compound inputs? | The [compound-input qualification](../tests/records/native-outcome-inputs/QUALIFIED.json) compares Reference, pointer and generated-value callers on twelve reused histories. Inspect the build provenance for each replay. |
| Who may open a private resource? | Its defining Core module can construct and open the type. Importers transfer it opaquely. The [owned-wrapper plan](../design/owned-wrappers.md) tracks the separate Surface design. |

The [full qualification notes at 6110b259](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/spec/SPEC.md#qualification-notes) retain the original counts, tool revisions, failed attempts and limits. Repeated execution of the same input history tests another implementation or build. Count that history once when reporting coverage.
