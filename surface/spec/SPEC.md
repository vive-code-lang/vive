# Vive Surface specification

How to declare a function, use its results and keep borrowed storage live.

<!-- edition:start -->
> **Paired edition 0.1-draft.517 / contract 529.** The [CPU profiles](../../docs/spec/CPU.md) identify the implemented interfaces. The review covers interface source at `145394ecc387c75301a03ee49ca2f38586924670`.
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
  payload := packet(src, edit pos)?
  for i in ..payload.len
    dst[i] = payload[i]
  return pos
```

`[@pos]` counts bytes. Starting at byte 1 of `99 00 03 61 62 63`, the reader decodes 3, sets `first` to 3 and `past` to 6. The guard checks the entire payload before changing `pos`. The result `body:bytes@src` refers to the original bytes in `src[first..past]`. The caller must keep them live while using the result.

`copy_packet` passes its local cursor for editing. If `packet` refuses, `?` propagates the refusal. On success the loop copies the payload and returns the advanced cursor. Run the exported function from the checkout root. The last argument is the starting cursor.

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
`Metric(Metric)?` to convert that local value through `type Metric = u8`.
A worker named `Metric` at the expansion site has no effect on the conversion.
A worker declared inside the fragment takes precedence there.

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
For example, in `namespace lane`, `implements api_run(x) => step(x)?`
looks for `lane_step` before `step`. Private declarations in the
interface are visible within the module. A `pub` declaration is also
available to importers. [Packet example](../../core/design/packages.md#mix-surface-and-core-procedures)

The checker determines admissible values, modes and capabilities at the point of use. Each procedure’s inputs, grants, effects, cleanup and export eligibility depend on that procedure and its calls. A signed value keeps its interpretation beside a byte or word view, provider, host input or opaque resource. Each projected provider formal must match its selected Core declaration. The selected entry’s contract determines the available ABI. Native grants and target requirements include reachable callees.

In the typed CPU profile, this rule supersedes graph-wide exclusions, caller counts, operation placement restrictions and source-size limits in earlier S-MODULE, S-ITER, S-OWNER, S-RECORD, S-OUTCOME, S-LIBRARY and S-INFER rules. Apply the local type, custody, loan, validity and provider checks to each call. For the exact earlier refusals and the revision they describe, see the [earlier reference and fixtures](https://github.com/vive-code-lang/vive/blob/8e1fcd9de5158470e83ce91b6c62d95e38eb4140/surface/spec/SPEC.md).

## Physical frame procedures

<a id="s-frame-001"></a>
**S-FRAME-001 - Physical frames.** Use `proc` to choose where a vacant place occurs among the inputs or to refer to named Core frame states. An `invoke` passes the complete frame in physical order. The [Core file procedure reference](../../core/spec/SPEC.md#file-authored-procedures) defines the entry and exit rules.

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
and array counts as a `fn`. Both `word[2]` and `array<word,1 + 1>`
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
  a, b = b, u8(n)?
```

Here `=` includes all live inputs. An empty mask such as `ok()` or `err()` leaves no slots live. A simultaneous assignment evaluates each expression in its destination type before publishing the row. With `a = 11` and `b = 12`, passing 5 writes 12 and 5. Passing 256 refuses and leaves the original values intact. Use `move source` to consume an owner during evaluation. An indented body succeeds at its end. Use `return` to succeed earlier or `fail` to refuse. Assign the required slots before taking an exit. Both exits close scoped resources. [Shared masks and staged writes](../../core/tests/integration/source_forms/logical_calls/declarations.py)

A suffix `?` marks a vacant typed slot in a mask header. For example, `(val x:word, low? high?:word) ok(=, low, high) err(=, low)` starts with two vacant words. Writing `low = 7` then `fail` returns the first and leaves the second vacant. A type and leading `val`, `view` or `edit` apply to every name in a group. Exit masks and named frame states determine custody. Only a role header accepts `take`. In any indented header, use `view` for read-only access. To lead a shared type group with a literal mode name or `read`, quote the name in backticks. A comma ends that group. A name alone, including `val`, reserves a vacant slot whose type can be supplied on the exit. In `ok(err)` the slot is named `err`.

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
defining identity through aliases and re-exports. A named type and a
frame cannot share a name in one file. A module cannot publish both
under the same name. A published signature or family that mentions a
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
an exit. Use `invoke add(delta, %Counter)?` to pass every slot of
`Counter`. A frame operand takes the complete name, including any module
qualifier. Only entry and exit declarations can select a state.
The `signature` command suggests the visible name or `..` for a hidden layout.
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
`selectedCall`. The header-only `signature` query reports any written
bounds on remaining parameters in `type_bounds`.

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
For example, `sum(&n, n)?` can call `fn sum(p:&word, x:word):word => p +% x`.
If `p` already refers to `n`, use `sum(p, n)?`. For generic `n:T`, an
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
`charge(..page)?` supplies for `limit`.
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
For `type Tag<I> = word`, `type Small = Tag<u8>` and `pub host H key:Small`,
`fieldTypes.key` is `Small` and `aliases.Small.target` is `Tag<u8>`.
Changing that target to `Tag<u16>` changes the API fingerprint because
a caller can infer a different integer width from `h.key`.
For `type Id<I> = I`, changing `word` to `Id<word>` can also change
which operand first supplies a type application in arithmetic.

A named packed view exposes its projections in `packets`, even through
an alias. Each field gives its `layout`. A scalar at a fixed location
also gives `offsetBytes`. The `byteLayouts` array describes public
`bytefields` declarations, including the extent and each field's offset,
width and byte order.

For a whole module, `tables` describes each public indexed table under
its visible name. A numeric table or column gives its cell `type` and
`length`. For packed rows, `offsets` describes the checked boundary
table, with a `name` if that table is also public. Its length is the row
count plus one. A static table gives its row count in `length` and its
column count in `columns`. These shapes contribute to the module
fingerprint. The query omits literal cell values.

The `codes` object lists the ordered `members` of each public code
family, even when a separate type has the same visible name. A variant
publishes its cases only through its nominal. Each code member has a
`name` and its integer `value`, using the
same exact encoding as domain bounds. A family with attributes also
lists its typed `columns`. The `protocols` object maps each public
interface to its method names in declaration order. Both orders
contribute to the module fingerprint.

The `templates` object describes each published family, fragment and
signature. Signature keys start with `..`. An input signature uses
its splice name, such as `..Row`. A whole signature supplies a
`header` of `fn` or `proc`, both exits and `result_defaults`.
If a type parameter shadows a visible name for a declared type
used in that signature, the role and the type inventory give the
qualified name. The parameter keeps its bare name. Each procedure
and signature chooses the spelling in its own parameter scope.
When an import qualifier occupies the local module name, a captured
local type uses the filename followed by `::` and the type name.
Each entry gives its `kind`, ordered `parameters`,
`requires_body` and declared `arithmetic` mode. The optional `roles`
object gives the captured default place type and named input roles,
including their edit permissions and field bindings. Assembly fragments also set `assembly` to true.
An instruction operand such as `v18.{lanes}{cell}` names a register
arrangement. It MUST NOT add a byte layout to the review.
A typed input and a syntax default supplying its type refer to the
definition’s scope. A `signature` displays the caller’s visible
spelling. A syntax parameter at the root of a qualified type keeps
its name even if an import has the same alias. For example, in
`syntax lib=Ink, n:lib.Item`, the input type stays `lib.Item`.
The review follows `Ink.Item` for the default. In the same scope,
`` `lib`.Item `` selects the import named `lib`. Both annotations and
syntax defaults use visible aliases for literal constructors and
their element types. If the alias or its qualifier would select
a syntax or static input, the report quotes that root. A single
bare type name can select a syntax input. Compound annotations
can also substitute static inputs. In a default, only earlier
inputs are in scope. In `x:&T, syntax T=Item`, the review follows
`Item` as the referent of `x`.

An applied default or a required operand also contributes the declared
types used in `sizeof`, `alignof` and `all_bits_valid`, numeric properties
such as `T.bit_width`, conversions such as `T(x)` and `T.from_bits(x)`, and
explicit type arguments in calls. The template or expansion lists them in
`references`. Required operands come first, then applied defaults
in parameter order. Numeric properties in static
selectors and bindings that affect input requirements follow them.
A syntax parameter can select a layout call or numeric property
even when its default names something else. A fixed operand or
the literal parts of a composed name narrow that choice.
Forwarding an operand preserves the scope of its types. A caller-selected
helper can constrain any of its operands. Its entry also records lexical
types passed as syntax, including row elements. An explicit value skips
the default for that input.

A caller's helper may expand a lexical fragment received as a syntax
operand, including a name in a parenthesized argument list. The public
template's `offeredFragments` lists each reachable fragment under its
lexical name with its inputs, defaults and dependencies. On the template
and on each listed fragment, `fragmentOperands` records zero-based
indices into that same list. Repeated uses can share an index.
A caller can also call a lexical worker supplied as a complete name
or an application such as `Rate<T>`. The template’s `offeredWorkers`
reports the worker’s heading, including defaults and both exits. Worker
calls use the selected statement rows. A forwarded name keeps the scope
of the cell that supplied it. For an omitted worker input type, an
exact column supplies its role even through a marked helper parameter.
A separately marked column can leave an earlier input or a literal
role of the same name available. A body edit that preserves the heading
can keep the same promise. If the loop binds `{service}`, the bare
worker name in `service<T>` stays literal. `{service}<T>` selects
that column.
Fragment lookup precedes procedure-local statement selection.
An assembly loop can select a name from a supplied list before dispatch.
Its review includes lexical fragments in list elements and tuple fields.
A selected cell retains the scope that supplied its leading name and
all choices of earlier inputs, including those the caller can override.
Passing the selection through another helper’s list or argument
group preserves the supplier of each name and its row. An inner
list may reorder or repeat the selected fields. Each row keeps its
own target and operands even when two suppliers use the same names.
Each type argument of a stored closure retains the scope of the
cell or literal that supplied its name. If a caller supplies all
of that name, an identically named type in the interface’s module
cannot replace it, even when the caller’s name is unresolved.
For a byte read or write, the review records the layouts selected
where each row obtained the field's leading name.
The review of a type or layout in a forwarded list joins the letters of
a quoted component to the adjacent parts of the same cell.
When a provider sends a completed operand to a caller-selected
helper, the review MUST join quoted components the same way for
lexical types, catalogs, workers and named worker inputs. Braces or
backticks can distinguish an input from a column of the same
name. In an operand or a cell of a later row, the review MUST
preserve the binding used to form the completed name. If a
single-row loop takes a component from a syntax input, the review
MUST retain the default and override choices still available in its
scope. This applies through known helpers and through later rows
that take a component or the complete name. If a later input
defaults to a list of earlier inputs, using the default list MUST
retain each input’s choices and scope in every row, even when a loop
shadows its name or another input has the same default.
A literal cell in a replaceable list default MUST retain its lexical
origin when it completes a selector. The declaring entry MUST include
the matching members when a quoted input supplies part of a member name.
For a composed name such as `{item}_Width`, a numeric or layout
property selects the completed name in the scope of its first part.
The item alone need not be a type. For `{part}_{item}`, if a
private row supplies `part` and the caller supplies `item`, the
review MUST use the private row's spelling and scope. Reading the
completed name in a later row retains the same scope. Columns from a
closed list of tuples MUST keep each row's spelling and supplier together,
even when two cells from different files have the same name. A
later row can choose between a supplied component and a private
literal. The review MUST retain both when another input completes
the name.
The provider's review covers complete names available in its scope.
When a leading component is an evaluated `static` name, review MUST
match the resulting name in the file of that capture. Renaming that
operand in a helper or carrying it through a list or a default MUST
preserve the origin of the name. If two such inputs have the same
spelling, review MUST resolve each cell using its own capture.
A fixed row guard in the call limits this review to the cells it issues.
In `expand F(dst,Lane{(n+2)})`, the provider selects a name even when
the caller supplies `F`. The review MUST include the reachable types,
layouts and catalogs for that name, including through a private helper.
A closed row MUST keep its prefix and amount together. In
`Fee{(1)+Index::i}`, `i` names the literal member even if a row binds
`i`. In `Fee{(1)+Index::{i}}`, the row selects the member.
When a helper receives `` `i` `` as a literal member, review MUST
preserve that spelling even if a private bare column binds `i`.
When a literal binder and its selected value can both reach the caller,
the review includes each available type, catalog and indexed column.
If only a caller builds a new type, catalog or fragment name by appending
text to an operand, the provider may be unable to name that dependency.

If a live input shares its name with a lexical type, `references`
records the type when a layout query, conversion or numeric property uses it.
This includes type arguments and names formed by substitution.
A field read on the live value or place does not add that type.
A numeric property in a static selector or binding reads the type
even if a live input has the same name.
A list default keeps an earlier replaceable input symbolic. For example,
with `tag=A,items=[H_{tag}]`, a loop that uses the item as a generated
parameter type can select `H_B` when the caller passes `B`. The template
reports the selectable types, including element types when a column
supplies a whole array. An unused column adds no type dependency.
A caller can supply rows even when the list has no default or defaults
to `[]`. For a property such as `Lane_{left}_{right}.bit_width`, the
review MUST include the lexical types that those columns can select.
A column and an applied copy of that column share one choice even
when the list defaults to a single row.
A list such as `[T_{Side}]` can leave a component for a private
helper to fill. If only `L` can fill `{Side}`, a typed default using
the item depends on `T_L`. Editing `T_R` leaves that approval intact.
When a list item and another column reach a helper on the same row,
the review MUST keep that pair together through further helper calls.
This applies when a later helper forms the complete layout name.
A worker input uses the signature of the declaration that supplied its name.
When a quoted input names a declaration literally and also supplies a
column in a composed name, the review MUST retain both selections.
A default such as `syntax prior={price}` reads the earlier input
when the fragment is called. If a row binds `price` to `Fresh`,
`prior` keeps the original catalog or type. The bare alias
`syntax prior=price` follows that binding to `Fresh`. Passing
`prior` or `{prior}` to a helper preserves this choice. The review
includes the selected constants in helper defaults and the layout of
a field such as `data.{prior}[0]`.
If a caller passes `key` for `price`, a separately bound `{key}`
MUST leave the reviewed choice unchanged. Supplying `key`
independently for `prior` or forwarding the earlier copy to a
helper MUST preserve its selection. A copy of a replaceable
input MUST retain each selectable dependency, including through
a name such as `Cost_{prior}`.
A selector list supplied whole or by default keeps
its cells' original scopes through nested calls, including a `..`
that forwards a required list by name. For example, given
`syntax T=A, syntax rows=[{T}]`, passing `B` in a caller's
`static for B in [u8]` selects `u8` for the item. A
`static for T in [u16]` in the fragment leaves that choice intact.
The item still selects `u8` if a second helper binds `B` again.
When a row selects identically named private members from different
files, the review MUST retain each selection. This includes the
supplied and lexical members that a `static if` reads to choose the row.
A whole catalog operand keeps the supplier of the selected
argument or default. A name assembled in another cell keeps
its own literal prefix’s supplier.
This rule also applies when an argument or default supplies the
`::` qualifier or `.` field separator, including in a condition
passed to a helper.
When a caller controls a whole syntax operand following a provider's
catalog or member, the operand can finish that read before starting
another one. The review MUST cover the eligible numeric selections
on the first supplier. A catalog named by the caller in the new
expression retains the caller's scope. When a fixed argument or
default supplies that expression, its new references belong to
the argument or default's own scope. When the default is replaceable,
the review MUST retain its selections alongside the caller's eligible
choices on the receiver.
If a guard selects a numeric field of a supplied member, the review
MUST include that field from the member’s original supplier.
The component that names the field keeps its written binding through
a helper call, including when a local column shadows a different
spelling of the input.
If the row reads `(piece.text)`,
the review MUST include that field’s bytes even when `piece` defaults
to a member or another helper receives `piece.text` as an argument.
When a helper default reads a member through an exact column in a
row, the review MUST include that member even if a quoted input
supplied the column’s name.
The same name can refer to the caller’s syntax input in an explicit
operand and to an enclosing column in a callee’s omitted default.
The review MUST include both selected members.
The same rule applies to an input substituted into a larger operand
such as `Fees::X{key}`. A byte view `src.{Layout}` retains the
selected layout and byte order through explicit and named forwarding.
A helper taking `syntax {pick}` reads the same selected column in
`Fee::{pick}`, `src.Lane_{tag}_{pick}` and `src.{pick}_Tail`. Each hole
in a layout name keeps its own selection, even when a protected input
keeps its original spelling. A leading hole leaves the suffix intact,
including a second input in `src.{pick}_{tag}` or `src.{pick}{tag}`.
With `` syntax tag, syntax peer=`tag` ``, the default for `peer`
supplies the literal name `tag`. Even inside `` static for `tag` in [left] ``,
`Fee::{peer}` and `src.Lane_{peer}` MUST select `Fee::tag` and `Lane_tag`.
A quoted component contributes the name inside its backticks after
selection. If `` {`key`} `` selects `` `Left` ``,
`` {`key`}_Tag.tag `` uses `Left_Tag.tag` at the supplying site.
A separate column named `Left` cannot capture that component.
If a receiving helper uses its input to name a new column, a component
supplied through that input MUST follow the new column just as a whole
operand does. The review MUST identify the resulting declaration.
When a default copies another input and both inputs name columns in the
same invocation, each component MUST use the column named by its own
input in either nesting order.
When both inputs reuse a private column’s spelling, a reference
bound to that private column MUST keep the same cell in a whole
hole and in each component of a longer name.
If a helper receives `` `Paid` `` for `syntax key`, a required
`n:Fee_{key}` selects `Fee_Paid` and a default `sizeof<{key}_Fee>()`
selects `Paid_Fee`. Both type bindings belong in the public template's review.
In a statement or inline static selector, `[Lane_{key}]` MUST occupy
one cell if `{key}` selects `` `Left` ``. It selects `Lane_Left` once
even when the separate names `Lane_` and `Left` are also defined.
In a static initializer or condition, the same rule applies to an
assembled code name, including in `n in [Check_{key}::N]`.
A default that copies a whole input or list item preserves the
supplied spelling. Writing `[{T}]` in the default cannot turn
a supplied lexical name into a request for a braced column.
An unfilled hole can still request a column.
In `bindings` and `selections`, the report keeps an applied type
such as `Alias<Lane>` together and spaces comparison operators.
The review binds each written type argument before removing quotes.
A protected input and an explicitly braced column with the same
name can supply different types in one expression.
In defaults like `{key}_Fee::Amount` and `Cell_{key}.bit_width`,
the review MUST follow the column supplied to `syntax key` or
`syntax {key}` through each helper. If the argument is a quoted
literal, an interpolated component can still select a column of
the same name. Expanded defaults MUST show each spelling in context.
When separate rows declare `{col}` and `` `col` ``, the review MUST
distinguish `{col}` from `` {`col`} `` in either order.
A literal array length is a value. When a syntax input supplies
a two-parameter record, both arguments name types, even when
the input is named `array`.
In a generated declaration, `&T`, `T[]` and `T[N]` keep their structural
meaning even when a family input or loop column is named `ref`,
`slice` or `array`. The report preserves the literal notation in
`patterns` when a named constructor could select that input.
Quoting a property owner can select the lexical type when a static
input or a loop binds the same name.

The template then lists the imports selected by its generated declarations.
A leading `%` identifies a frame or state. For example, reassigning the
imports for `x:A, y:B` or `%L, %R` changes `references` even when
the set of reached types and layouts stays the same. A family default
such as `X=A` binds `A` before the generated worker introduces its own
type parameters. The same rule applies when the input supplies the
beginning of a type name, directly or through a row collection.
A literal prefix in the family body uses the generated declaration's
scope. The rule covers generated procedure headers, fields and aliases.

For an open selector, `matchedImports` records the `[name, type]` pair for
each import that matches. For example, `%Tag{suffix}` can use a frame
imported as `TagRead`. Renaming the import to `TagWrite` changes which
values of `suffix` match. A caller-supplied name with no fixed binding
adds no import.
In a fragment, `K_{suffix}.bit_width` uses the module that supplied
`K_`. If `syntax suffix` is open, the review includes each matching
import under its local spelling. If a literal row fixes `suffix`
to `R`, the query selects `K_R` alone. A record field with the same
name does not by itself select a type.
The same rule applies when `K_{suffix}.bit_width` supplies a
scalar default or argument. A known helper can take the name and
read its property, or take the property as syntax and forward it
inside an expression. Review MUST preserve the supplier and repeated
columns at the use, including a completed name or whole expression
offered to a caller-selected helper, even inside a forwarded operand list.
A discarded `_` column leaves a literal underscore in a name unchanged.
A syntax operand ignored by the body and its
defaults contributes no type, even when the call spans lines. A loop
over a fixed empty list selects no names. A public list default of
`[]` still permits supplied rows. A known static guard can determine
whether the operand is used. An explicit input keeps its hole, while
a bare column can fill an unclaimed hole of the same name. A local
record cannot hide a type read before its declaration or in a sibling arm.
In `src.K_{suffix}[0]`, an imported
byte field selected by the receiver contributes its local spelling
and layout. An ordinary record field contributes no such pair.

When a fragment passes `Right` and `(1+2)` for the helper inputs
`syntax stem` and `static idx`, `stem{(idx)}` selects `Right3` in the
file that supplied `Right`. Review MUST use this selection for both
an input type and a layout query in an omitted default. If another
helper forwards the computed index, each code in the expression
keeps its supplying module.
An open syntax or static input MUST preserve independent fixed
selections in the same expression. In `word(stem{idx}.max) +%
word(tag{key}.max)`, if only `key` can vary, review includes the
fixed domain and each domain the caller can select through `key`.
Each prefix keeps its own supplier.
If the caller can change `idx`, the review MUST also cover the other
imports selectable by a decimal suffix, even when the helper declares
a default for `idx`. A fixed `0x3` selects the same name as `3`.
A fixed syntax suffix can start with a digit and retains its spelling.
If a public fragment takes no syntax inputs and passes `Frame,4K` to
a helper, its review of `{stem}{size}.bit_width` MUST select only
`Frame4K`.
A fixed arithmetic operand such as `Amount::Tag` or `(Amount::Tag)`
MUST use the code value from the module supplying it. If its value
is 3, `syntax key=Frame{(size*2)}` with that operand for `size`
selects only `Frame6`. The review MUST include the consumed code value.
For a replaceable book or number, the review MUST cover the names
obtainable through that input, even if the default resolves to 3.
When an assembled name selects a type in a statement, the review MUST include that type.
For example, a private helper can iterate over `K` in `[0 1]` and
read `sizeof<Gate_{(K+1)}>()` under `static if K == 0`. Only
`Gate_1` is selected. A separate literal read of `Gate_2.bit_width`
in the same private statement stays private. An explicit layout argument
MUST use earlier static bindings and only the rows selected by its
caller's guards. After `static K := 0x1`,
passing `sizeof<Gate_{(K+1)}>()` selects `Gate_2`.
In a statement selected by equality, review MUST retain the relation
between a public static input and the column it matches. With
`(P,N) in [(Gate,0),(Door,1)]` and `N == pick`, the query
`sizeof<{P}_{(pick+1)}>()` selects `Gate_1` or `Door_2`.
Equal static inputs can spell a name piece differently. Both `1` and
`true` compare equal to one. A negative integer retains its sign in a
name piece. In `pick == ~0`, the value of the complement depends on
the width of the input. A replaceable syntax operand can change the test
itself.
Review MUST include selected layouts read in a static binding or
condition even when the expanded statement contains only the result.
A copy of a column or of the test preserves the selection for
both `P` and `{P}`.
A protected caller column can both enable the test and supply the
selected operand of a helper. A missing layout on one row MUST NOT
erase the selections made on another.

When a loop supplies a computed index, review MUST use the position
of each row in the original list. In `static for i,key in [A,A,B]`,
`Fee_{(i)}` selects `Fee_0`, `Fee_1` and `Fee_2`.

Suppose a caller supplies `syntax T` and omits `syntax prior=T`.
In `static for T in [Narrow]`, forwarding `{prior}` to a width
query selects `Narrow`. With `syntax prior={T}` it selects the
earlier value of `T`. Review includes the selected type in each
case. An explicit argument for `prior` has its own binding.

A declaration in a static arm shadows a lexical type or frame in that
arm. After a caller-selected conditional, the lexical name remains
available unless both arms supply it. When the condition is constant,
the selected arm supplies the names. A loop that can be empty also
leaves the lexical name available. If the loop selects between collections,
only names supplied by every selection shadow lexical names after the
loop. A fixed loop can declare `Slot1` and `Slot2` using `Slot{i}`.
After the loop, `i` refers to the enclosing input again. If a test varies
by row, the review can include a lexical name even when one row always
supplies a local declaration. A default keeps its defining scope even if the
worker declares the same name.

A closed loop can supply a declaration keyword. If all rows supply
the same keyword, the review reads the resulting declaration before
resolving later selectors in that scope. This includes the declaration’s
name, visibility and any catalog that supplies its column values. A heading such as
`pub rec{suffix} Packet tag:Lane` retains its variable spelling in
`patterns`. Its field types, spread labels and required `places`
declarations contribute to the contract. Physical slots retain their provider
types even when an input supplies `proc`, `method`, `in`, `ok` or `err`.
Templates with a variable table or catalog keyword include their
indented rows. Projected collections keep their branch nesting.
If the same inputs can select either a worker or a catalog, rows
that can declare members also contribute to the review. An input
named `type` can select `codes`, so a declaration using that input
cannot unconditionally shadow a type from its provider.

A template’s optional `constants` object maps scalar code reads to their values,
including masks, column cells and family lengths. If a template can
select either a mask bit or a column of that name, the column key
quotes the suffix. The reader follows
parameter defaults, input types, readable worker headings, static
declaration selectors, initializers and generated code columns.
When caller syntax selects private members in a statement or a
generated worker, `constants` also records the selectable reads.
A fixed syntax argument passed to a private helper also selects
members. Given `` `East` `` for `area`, the review MUST include the
values of `East::At` for `area::At` and `Fee::East_Lane` for
`Fee::{area}_Lane`. The same spelling applies in a parameter default.
When a quoted input selects a different catalog in the same file,
the key MUST name that catalog. For example, `` `pick`::N `` with
`pickX` supplied for `` `pick` `` records `pickX::N`.
For `stem{(1+2)}::Fee`, review MUST resolve `stem` in the supplying
module and append the decimal suffix `3`. For `Fee::{stem}{(1+2)}`,
the catalog stays lexical. A bare prefix after `::` stays literal.
A syntax default such as `name=stem{i}` MUST preserve the module
that supplied `stem` when another default selects `{name}::Fee`.
For an open prefix with a computed suffix, review MUST pair each
row’s decimal result with the prefix of that row on either side
of `::`. An earlier static assignment retains the value it binds in
that row.
When a column reuses a static parameter’s name, a guard comparing
aliases bound before and after a reassignment MUST use the value
each alias read, including across fragment calls.
Review also includes a code value used to compute the suffix.
When a caller supplies that value as syntax, the issued call MUST
retain it even if another input is open or a column passes the
whole code selection to the calculation. Earlier uses of every
selectable layout do not remove this dependency.
Two catalogs can spell a code selection identically. When a column
supplies one and the helper reads the other in the same suffix,
the call’s `constants` MUST retain both prices.
The same rule applies to a selected default and to an amount assembled
from several inputs. The supplier of the catalog determines the
member or column value, even if the set of selected names is unchanged.
When rows pass a catalog and an overridable member together,
review MUST retain the member choices of each catalog in that
row. Passing a grouped selector to another helper MUST preserve
each supplier, even if the helper declares the same catalog name.
Copying a name with an open amount MUST preserve that supplier.
A literal member used only in a private statement stays private
when a different operand of that statement computes a suffix.
With a fixed prefix and an open amount, each selectable suffix is
the decimal spelling of an unsigned word without leading zeros.
A public syntax input in `Fee::{key}` can supply a column along
with the member. Review MUST include selectable unsigned cells
such as `Fee::Item.rank` even if the default supplies just `Item`.
If a separate syntax input follows a fixed member, it can supply the
dot and field together. Review of `word(Fee::Item {key})` MUST include
each selectable column of `Item` even when the explicit hole
selects a protected input. If a helper gets the dot and
field in separate fixed operands, review MUST include the selected
cell. An unfinished dot MUST NOT add an ordinal. If the operand
supplies an index, review MUST include the indexed column's type.
For a selectable floating-point cell, `columnTypes` MUST include its type.
The same review applies to a worker emitted by a declaration family.
A fixed argument or a row supplying `` Item.`mask` `` MUST select the
stored column. With `Item.mask`, only the built-in bit mask applies.
If a list cell reads `src.{col}` with `syntax src=Rate::Item`,
review MUST include each field the caller can select while omitting
`src`. A column or row excluded by the helper MUST NOT add prices.
Passing a public `static` input to a helper MUST leave its selectable
values open, including when the helper reads it in a default.
If `static key` captures a name from `nameof`, a leading `{key}` in
`{key}::Value` or `{key}_Cost::Value` selects a catalog in the module
that made the capture. Review MUST include its selectable prices,
even when a helper receives the captured name as syntax.
The same supplier applies to a bare `key::Value`, the quoted
input in `` `key`_Cost::Value `` and the
leading name in a default such as `word({key}_{(2+3)}::Value)`.
If `static for cell in [key]` reads an enclosing column `key`,
the review MUST use its value for `{cell}_Pos::{member}`. This
also applies when a helper reads the selected catalog in a default.
A syntax input can give a column the name of a later list item.
If `key` receives `Right` in `static for key in [Left]`,
a nested `static for item in [Right]` selects `Left`. With
`` `Right` `` the list still selects `Right`. An approval
for `{item}_Fee::{member}` MUST include both catalogs.
When nested columns repeat the protected input `` {`key`} ``
from the first declaration of that name, a quoted argument
`` `key` `` can select the first column through `{key}`.
The review MUST retain that choice alongside the last column
selected by the plain argument `key`.
Keep the authored spelling of each hole inside a longer name.
For example, `{key}_Fee` can select the inner cell when an
explicit override binds a nested protected column.
When the caller supplies the column names of a fixed tuple,
review MUST keep the selected catalog and member paired on each row.
A separately supplied row can expose other combinations.
An input forwarded through `..` MUST retain the choices of its
supplying static slot even when the public body never spells its name.
A public slot can name another local column or carry an enclosing
column through a protected spelling. For an assembled catalog name,
review MUST follow the selected member at its supplying statement,
including a condition, initializer or range bound.
Forwarding the slot through another fragment MUST retain each
column and the catalog it selects in its supplying scope.
Review MUST follow a protected name in the first operand of a
condition whether or not the condition is parenthesized.
An independent literal on the same row stays private.
A local initializer in a fragment constrains later conditions in
its scope, including when the expression spans lines. Review MUST
keep a distinct caller input open under a fixed protected column.
A syntax input can supply a static binder's name. Review MUST
preserve a later use of that input which resolves to the caller's
column, even when the initializer assigns a literal to the local.
Repeated uses of a private Boolean word denote one value. If an
arm remains inactive for both values, a member that only that
arm reads MUST stay private.
When only the member remains open in a fixed column selection,
the review MUST use the catalog selected at the statement, even
if a helper receives the name and the member separately. Keep
a catalog from another file under the helper’s written selector
so the same name in two files can contribute both values.
For an indexed selection such as `Rates::{field}[i]`, the optional
`columnTypes` object maps each selectable qualified field name
to the type of the indexed value. It also gives the types of byte
and floating-point cells selected by member and field.
A syntax argument that can supply `*.len` MUST expose the current
member count in `constants`, including when followed by an index.
If `field` can supply `Item.data` and `data` is a byte column,
review MUST include `Rates::Item.data`. Its index addresses a byte
within the cell. If a syntax input supplies an entire indexed field
such as `cost[0]`, review MUST include the type of the table column.
When an emitted code member indexes a file table with the same name,
the type comes from the file table. A whole syntax input can also supply
`Item.rank+%Buyer::fee`. Review MUST include `Rates::Item.rank` in
`constants` when the index applies to the caller's `Buyer::fee`.
A selectable flat table appears under its name. A selection of
`T.rows[i]` for iteration appears in the separate `rowTypes` map
under `T.rows` with the element type if `T` has offsets.
An indexed expression in a parameter default contributes its
result type even when the table or column name is fixed.
If a helper receives `book` and defaults `field` to `fee[0]`, its
read of `book::{field}` MUST include only the selected column.
If the default reads an earlier syntax input, the supplied index
keeps its original scope. The helper’s entry reports the type
under that input’s name for a table from the caller’s file.
A syntax input or static row can supply the whole selection.
With `syntax cell=Rates::fee`, indexing `cell[i]` contributes the
column type. This also applies when inputs form the name together
or a helper in another file performs the read. A scalar member
named by the bare default also contributes its value to `constants`.
The index can come from a syntax default too. With
`syntax field=fee[0]`, `Rates::{field}` reports column types
and retains the scalar members a caller can select.
An input that supplies `T.rows` keeps the row requirement
when a fragment indexes it for iteration.
When a flat table and an offset row share a name, a numeric
endpoint uses the flat table. A zipped row source uses the
offsets. Each map keeps its own type under the shared name.
An expansion whose target comes from the caller reports the
types of table names and indexed expressions offered to that
target. A name such as `T.rows` can supply both roles because
the caller can choose how to use it.
A whole lexical catalog also offers its named columns and rows.
For a code family the expansion reports the scalar member values,
integer column values and count that the caller can select.
A live place or value keeps its lexical spelling for explicit
`::` selectors. It still owns its ordinary scalar and field reads.
A literal target prefix such as `Read_{key}` keeps lookup in
the defining file. Its matching helpers supply their own requirements.
These values and the types reached through the declarations contribute
to the module fingerprint. A template’s `signatures` array describes
contracts used in generated headers or closures, in order of use.
A closure can receive `:=`, `=>` or its heading through syntax inputs.
A default heading retains its earlier inputs and the types and
signatures from the file that supplied them.
For stored closures, `methods` lists each selected interface method
once in order of first use. An open selector includes its matching
interfaces in name order. If a helper receives a fixed tag, both
`f:Read_{tag}` and an annotation default such as `syntax method=:Read_{tag}`
select the corresponding interface. A quoted component contributes its
letters to the interface name. In a row, a chain of bare defaults in the
interface name, type arguments or byte layout selector follows the
nearest rebound input. An exported input still offers caller overrides.
When both `key` and `{key}` are columns,
`{key}` reads the protected column in either declaration order.
If callers supply that column in a list, its selections remain open
even when the helper fixes the bare input. An inner list supplied by
the caller can also rebind the same column as an outer literal row.
If a fixed quoted input offers both ``{`key`}`` and `{key}`, rebinding
the quoted name keeps the earlier value of the plain hole.
Copying a protected name or assembling an annotation in a default
keeps the earlier value. The method’s roles and declarations
referenced by interface type arguments contribute to the fingerprint.
A generated worker that inherits a whole signature distinguishes
declared types from parameters using the same names as the signature.
A generic worker that splices an input group also publishes its
captured type names in the inventory.
If part of a composed selector such as `..Hue_{shade}` can vary, each
matching contract includes its `name`. The reader sorts these matches
by name. A caller can supply `B` even if `shade` defaults to `R`, so
both `Hue_B` and `Hue_R` contribute to the review. The
reader uses the earlier signatures in the selector’s scope. A fixed
argument or a literal loop row narrows the selection. With several
independent slots the list can include names that no caller selects.
Listing a name here does not export it.
A quoted signature root matches an identically quoted syntax input.
A bare input leaves that root lexical. If a selector has the same
name as a private signature that no row selects, the report keeps the
worker in `patterns` and the selected contracts in `signatures`.
Only the selected signatures contribute defaults.
The query follows known nested fragments once per target and set of
fixed syntax arguments, implicit inputs and enclosing catalog columns.
A forwarded name keeps the scope of the file that supplied it.
If a composed fragment name can vary, the reader sorts the matching
names in that scope and binds the arguments against each fragment’s
own parameter list. Each match includes its `name`. A static loop
can supply the target, a type, a bound or a value in a default.
Each invocation uses arguments from the same row, including through
a nested fragment or a generated worker.
On a fragment with an authored splice, `signature` and `api`
report `requires_body` and an ordered `control` array. In assembly
the selected rows decide whether the invocation takes a block.
An entry gives a normalized source `form` or the written arguments
of a fixed `expand`. Its optional `parent` indexes the nearest
enclosing reported row, starting at zero. The rows include conditions,
repetitions, handlers, transfers, uses of inputs and the splice.

`signature` shows the direct fragment. The file and package API
also follow known helpers. A helper on the path of a supplied block
can have `control` even when it takes no block. The optional `steps`
on an expansion or exit index that fragment’s ordered rows. Repeated
uses of one requirement can share an entry. Helper inputs give
their binding names in order. Static selections around the block
or its controls report known collection rows. A named collection
keeps one row per iteration even for ignored fields (`_`).
Qualified control operands contribute to the catalog and layout dependencies.

The file and package API report explicit caller exits under
`exits` at their enclosing selection or expansion. If the same
rows can generate members, the transfer may appear in `patterns`.
A `return` or `fail` has `exit` equal to `ok` or `err` and a
written `operands` count.
An inline match arm reports its transfer just as an indented arm
does. An inferred constructor such as `.(x,y)` or an array
initializer with a static element selection counts as one operand.
A closed false static guard imposes no transfer requirement. An
overridable input default alone cannot close the guard.
A forwarded call gives `forward`. A spread gives its zero-based
`position` and `mode` (`fields` or `fill`). A symbolic operand
list can instead give `pattern`. The count covers written operands
before forwarding or spreading. An input supplying the command
gives `command`. If the caller supplies the rows of a static
collection, `command` can name a column under that selection.
Passing an open field to a helper through a whole quote preserves
the field’s eligible commands and dependent prices. A marked
binder can have a distinct role from the plain column.
A supplied label gives `label` and a `use`
of `goto` for a jump or `define` for a definition such as `{name}:`.
An enclosing loop required by `break` or `continue` gives `loop`.
A `yield` that needs an enclosing match or edit gives `value`
equal to `yield`. A `yield fail` that needs an enclosing edit
gives `edit` equal to `fail`.

If the fragment encloses `..body` in a worker, resident edit,
runtime loop or value match, the entry gives the corresponding
`body` (`worker`, `edit`, `loop` or `value`) in that priority order.
The worker has a `heading`. Optional `in_worker`, `in_edit`,
`in_loop` and `in_value` flags describe the active scopes, also
on a caller-selected command or expansion. Unresolved inputs
can select a different scope when instantiated. If the same
heading can introduce a worker or a static iteration, review
MUST keep the worker’s block requirement in the enclosing
scope. A separate guard around the block still applies.
An edit starts a new scope for loops and yields but keeps
the enclosing function.
The exit list excludes the worker’s own returns and implicit refusal
paths such as those of `guard`. These facts describe where a caller
can use the fragment. A procedure generated by a declaration family
owns its private transfers. Checking each expansion determines the
result types and control flow. The ordered review omits unrelated
calculations and may flag spelling changes. It cannot establish
equivalence of arbitrary implementations.

When the caller supplies the target or part of its name, `expansions`
includes the symbolic `target` and the supplied `operands` in their
own entry. This also covers declarations visible only to the caller.
Its `constants` field gives code values read by the operands. When a
caller’s helper can receive a range, `forwarded` lists candidate role
spellings in sorted order. These include inputs, private bindings and
iteration names. The reader follows types and catalogs available through
those names. Expansion supplies only required roles and keeps the
helper’s optional defaults.
When a fragment passes an argument list as syntax and another fragment
unpacks it, the reader resolves the target at the invocation and the
operands where the list was supplied. A range in the list uses the
bindings visible at that site. If the list is a syntax default, the
range can supply only earlier inputs. A later default that names
the list keeps this scope. An expired static binding is absent
from `forwarded`. This rule also applies to known targets when
a forwarded name determines an input type or default.
With nested `{item}` and `` `item` `` columns and no bare `item`
binding in the fragment, a literal `..` supplies `{item}` for a
required `item` input. Review defaults that read this column.
A syntax default of `..` supplies only preceding bindings.
At `expand put(dst,gap)` with `syntax gap=..`, a known target
can receive a range or an explicit replacement for `gap`.
A syntax default naming an earlier value or place can use its
lexical name in a type or catalog selector. The name also survives
inside array and applied types such as `Key[Key::Line.cells]` and
`Box<Box<Key>>`, whether a syntax default or an explicit argument
supplies the type. The count and the element type retain their
lexical bindings even if one name selects both a catalog and a type.
A syntax binding used in a local annotation, layout query, conversion
or numeric member also selects its supplying type. A complete
`Local.from_bits` operation offered to a caller selects `Local`.
A complete byte-field path such as `Packet.tag` offered to a caller
MUST select the `bytefields Packet` layout from the supplying module.
If fixed columns send a sequence of such fields through a helper,
the promise MUST retain the selected declarations in call order,
even when the caller supplies the receiving fragment. A list
fixed by an argument or an applied default at any enclosing
column MUST select the same declarations as the inline list
with the same bindings. A closed `static if` and its `static else`
select the offered fields in the active arm for each row.
A column’s selected declaration retains its issuing scope when
its label shares a spelling with a captured place or with an
input to an enclosing invocation.
If a public input defaults to a row list, its approval includes
the ordered selections made when the caller omits that input.
A caller can independently select an arm by supplying a different
control input. The template’s approval MUST include the reachable
provider fields of that arm, including when earlier static words or
helper parameters convey the control value. A fixed condition
on another row still selects only its enabled arm, including when
a receiving helper tests the value bound on that row. Review each
statement with the layout names and catalog members of its selected rows.
A protected caller column can enable a test even when a local column
binds the bare spelling of the same syntax input. If a defaulted tuple
list reads earlier inputs, each column keeps the suppliers of its own cells.
Equal values in the omitted call MUST NOT fix a column when an
override of an earlier input can change one of its cells.
Review MUST keep the list default when varying earlier inputs.
An explicit replacement of the whole list supplies its own cells.
If a later component of a constructed field name is a public input, the
approval MUST retain the private names and bindings each enabled row
can select. This includes rows passed to a helper as a complete
list. Selecting the same layouts in a fixed row or in the omitted
call does not determine which layout an override selects.
When an input names a protected column, an override can change
which use the column binds. The approval MUST cover the field
selected with an omitted prefix and the remaining independent inputs.
A caller's separate syntax input can select a different field
and MUST retain its choices in the same promise.
A private use of the same spelling independent of the binding,
an unused name, or a field label alone does not select it.
An annotation matches the quoted or plain spelling of its syntax input.
A typed use of a statement column follows the inputs selected by its
cells, including cells in nested loops and argument or default lists.
Each such cell keeps the bindings of its supplier. A helper’s input
of the same name MUST NOT rebind a supplied list or catalog cell
when an explicit typed argument or a later default selects a code
value or type from it. A code expression passed through a syntax
input to a typed input MUST retain the selection made by the
supplier's static branch on each row. A type in a list
argument keeps its plain, quoted or braced spelling. A list default
selects earlier inputs at the declaration, before any statement column
can reuse their names. If a marked column fills an open part of a
name in the list, forwarding the list MUST keep that selection.
Review MUST bind a supplied iteration keyword before deciding which
cells can supply a typed argument.
A typed argument MUST report the code values a quoted input or
a column from a supplied list can select at its use site. If the
caller can replace the whole list, the default cells MUST NOT
restrict those choices. A forwarded list containing a replaceable
row MUST retain the choices for each field of that row, whether
or not the public input has a default.
At a read or a call that forwards an open segment, the nearest
matching column supplies its value. An enclosing `{T}` column fills
an open `{T}` in a list default even inside a bare `T` loop. A nearer
`{T}` column takes precedence. If a whole syntax input names the
column, use its supplied spelling, including any braces. A column
supplied as `T` can fill the slot when no enclosing `{T}` supplies it.
An earlier bare `K` column takes precedence over a quoted input
`` `K` `` at a later `{K}` column. The first segment determines
where the name resolves, for each operand supplied alone or in a list.
A spelling constructed only in the private body does not by itself
select a type.
An operation or catalog selector offered through a list keeps the
supplier of each operand. If the list comes from another template,
a catalog read can use the list input and the zero-based row and
column of the operand’s first occurrence.
When the receiving fragment calls a helper from a fixed list,
the review uses the selected names and their original scopes.
When a tuple supplies multiple helper inputs, review keeps their
names together in each row, including quoted literal names. A
closed condition can select just some rows or skip the call entirely.
A syntax default used as a whole column can declare the enclosing
hole it copies. In a closed call, a list input copied from that
column retains the selected cells and their original positions.
An explicit operand at the call reads that hole
in the caller’s scope. When an enclosing column name is a public
input, review also covers the names a caller can select by filling
that slot before a helper applies and forwards a braced default.
The caller can also receive a list as one argument and unpack it
later. A literal `..` in that list contributes to `forwarded`.
For lists passed on by name, `operandLists` gives each list with
reached roles, types or catalog reads. Its `operands`, `forwarded`,
`references` and `constants` belong to the list’s own scope.
`source` gives the call’s operands before substitution when it
forwards a list or substitution changes their spelling. Two
operands with equal text can bind names in different scopes.
If the call unpacks a list, the helper reports the input
that names the list. Its `argument` or applied default gives
the operands.
Each known target’s entry lists `inputs` in declaration order with
their `mode` and optional `type`. Fixed syntax arguments substitute
into the annotation. A required input
supplied by `..` also gives its `name`. Omitted inputs appear as
`defaults` pairs of zero-based argument position and expression.
Only earlier syntax arguments substitute into a default.
If a body uses that input to name a static column, references to the
same input select the column, including when forwarded to a helper.
For a composed type or catalog name, the template MUST report
only choices that match each fixed component. A component whose
cell comes from an open input MUST remain selectable, even when
the column has only one row. When every hole in a name reads
the same open input, the template MUST match them to one
choice, even if a helper calls them by different names.
A separately supplied input can differ from its default.
An independent operand with the same spelling keeps its own selection
and access requirements, even when both a bare and a protected
column name the other input. The two columns retain their respective
roles when that input selects a column in the caller. This applies
even when the selected column and its value have the same name.
A private column selecting its own spelling MUST retain the written
name for catalog members and field names. In a place root it MUST
retain the private binding.
When a helper uses an independent operand in a name like `Lane_{key}`,
the selected layout determines both the bytes written and the required extent.
A hole filled by a quoted column at
the caller retains that selection, including in a helper’s default.
Two defaults
that supply the same literal independently also retain their own
bindings.
A whole bare name in a syntax default aliases the bare input, even
through a chain of defaults. When the alias names a bare column,
its uses select that column even if the caller filled a hole through
a bare or quoted name. In the same invocation, a literal column
matching that hole can fill the protected role of the same input.
When the input or its bare alias passes that binding to a helper,
an applied default and a field using the same input MUST agree on
its declaration. This includes a component of a longer name in
a syntax or typed default, even when the caller's private column
supplied a quoted name.
A protected column leaves that bare
input unchanged. A braced selection or a name inside a list retains
its earlier value, including through a bare alias. Each column keeps
the declaration site of its selected value even when both names have
the same spelling.
If a helper binds a column named by a supplied quote, a protected
enclosing column outside the supplier’s scope MUST leave that selection
unchanged, including when another helper uses it within a longer name.
The supplier can receive the protected slot explicitly for the
matching input and use that input to name an earlier column.
The selection MUST honor that binding. An unused input MUST leave
the selection unchanged.
When a fixed quote supplies the bare input, template review MUST
retain its earlier selection in a helper’s catalog default. If the
quote supplies a literal in a joined member name, the review MUST
include the member spelled by that literal.
A caller can choose the name of a column. If that name binds a
plain or quoted cell in a supplied list, the review MUST follow the
selected column through the receiving helper. If a row supplies a
catalog and a member, the review MUST include their joint selection.
Explicit holes in the same list keep their own bindings.
When a list passes a hole through unchanged, review MUST retain the
supplier of the later column that fills it.
A guarded call that forwards an assembled name MUST retain the
linked choices for a supplied column and any copy of that column.
If the helper passes `sizeof<Lane_{a}_{b}>()` from a supplied pair,
review MUST include each type the paired cells can select. A fixed
catalog row filter MUST exclude layouts used only by rows it skips.
When a static word controls the read but supplies neither cell, it
MUST leave both cell bindings intact. This also holds when the test
reads a copy of the static word.
When a helper builds a fixed list from an earlier argument, review
MUST carry the bound cell and its supplier together through another
call. This applies equally to an explicit list and an omitted default.
When a body reads a fixed imported width directly or passes it as
an explicit operand, review MUST keep the spelling and supplier at
the invocation that consumes the width.
When separate fixed invocations feed one guarded catalog read,
each invocation MUST retain the layouts selected on its own rows.
A copy of the ordinal used by the test MUST preserve that selection.
If the helper omits an operand, its default MUST use that joint
selection. Each selected name retains its supplier. This applies
to code values, layout queries and indexed column types.
When a caller can replace a list, the review MUST include the
members and types a helper can select with the replacement.
This holds for quoted columns and when a fixed row forwards
a public default through `{rows}` and `{cells}`.
When substitution changes the spelling, the input includes the original
`annotation` alongside its `type`, or the substituted `default`
alongside the expression in `defaults`. A syntax default can
select a type used in the helper or a nested heading. When its
review name differs from the substituted spelling, the input
gives its ordered `references`. Exchanging the suppliers can
change the pin even when both inputs spell `Cell` and the set
of reached types stays the same.
An all-syntax fragment can supply catalog rows or run in a procedure.
If its calls select different types in a procedure, the fragment's
own `references` field preserves those ordered selections. For example,
`static for T in [L,R]` followed by `expand Read({dst},{prior})`
can select both imported widths through `syntax prior=T`. Swapping
the imports changes which width `Read` writes last.
The same rule applies if the loop reads `{prior}.bit_width` directly.
An earlier use of both types leaves the selections through `L` and
`R` distinct. The template’s ordered `references` also cover imports
selected by helpers, including a byte format in `data.{T}[0]` that
only the helper’s module imports.
For `buf.Name{(i+Offset::Tag)}[@0]`, review MUST include the
helper’s byte format with the selected decimal suffix. The prefix
`Name` after the dot is literal, even if a syntax input of that name
supplies the prefix in `Pick<Name{(i+Offset::Tag)}>`. Both reads
of `Offset::Tag` belong to the helper, including inside a static loop.
The same prefix rules apply to `Pick<Name{i}>` and `buf.Name{i}[@0]`.
If a private column binds `i`, the worker’s type argument MUST keep
the module that supplied `Name`. This also holds for a quoted prefix.
A private column with one fixed value MUST retain that value
when a worker’s type argument computes a suffix from it. The
column can read that value through an explicit hole such as `[{i}]`.
When the caller supplies a catalog for `group` in `{(i+group::Tag)}`,
the review MUST read `Tag` from that catalog. The module that owns
the prefix still supplies the resulting type or byte format.
For an explicit operand passed to a typed value parameter,
`argument` shows the expression that must fit the type. It also
identifies operands used in a type or an applied default. A reported
syntax `argument` with a different spelling before substitution
also shows its `source`. If a helper
requires a caller’s operand to be a place or a static word, the reader
identifies the operand that must meet this requirement. A public
input with the same mode already meets it.
The reader omits fixed syntax already displayed by substitution or
an input already identified by `name`. It retains public input
names through nested calls, even when their defaults are identical.
When a list default reads these inputs, an `argument` assembled
from its cells MUST preserve their public spelling through
subsequent calls. Each `source` gives that call’s own operand.
Commas inside a nested type application stay within that argument
even when a type name still needs caller syntax.
For a named static table, the review MUST resolve a bare cell
at the call or default supplying the table, even if a syntax
input or a column has the same spelling.
An operand can also carry `constants` for its lexical code reads.
A syntax input keeps those reads when it forwards a value.
An input’s optional `references` names the declarations in its type
in expression order. For an open name, matching spellings are sorted
within that position.
In a fragment or a generated worker, a static selection can control
the target, a typed input or a default. Its `expansions` show that arm’s
requirements. The review includes the code reads and lexical bindings
that control the selection.
The review keeps the spellings of row positions and columns until
substitution. Suppose a fragment declares `syntax {K}` and uses
`static for (T,{K}) in [(2,3)]`. Passing `Other` binds `T` to
`2` and `Other` to `3`. Passing `T` makes both columns name `T`,
so expansion rejects the duplicate.
A nested row can shadow an enclosing binding. Its selector uses
the enclosing scope. If a fragment binds its bare syntax input
`field` as a column, `{field}` reads the new selection even if the
caller passed `` {`T`} `` for `field`. When a private helper reads
this selection, the public template MUST report the selected
layout or code value even beside a same-spelled quoted column.
A static binding in the body can name the selected type or supply
part of a longer name. When a helper uses that name as a byte layout,
the review MUST include the assembled layout for each selected row.
This includes a column named by a quoted argument of an imported
fragment. A literal prefix or suffix remains part of each layout name.
A syntax default that copies an earlier input carries that selection
through to the field. An unused alias with the column’s name stays private.
When a local column binds an alias in a closed call, an omitted
syntax expression MUST retain that column’s value and supplier
through any earlier input defaults.
In `` E`tail` `` beside `static for tail in [arly, xtra]`,
`syntax {tail}=arly` leaves the selected column private. With
`` syntax `tail`=arly `` the caller can supply the quoted component.
The literal prefix keeps the layout in the file that wrote `E`.
Likewise, a caller can choose a catalog member without reopening a
quoted catalog component fixed by the supplying column.
A protected caller column can keep a field component open through
a same-named loop. If a helper receives `{tail}_{part}` as `key`
and writes `dst.E{key}`, the chosen layout belongs to the helper,
including when `tail` comes from the caller and `part` varies independently.
A protected column can similarly select a stored worker’s interface
or a type argument through a helper. Review MUST retain each
declaration in the file that supplied its prefix, even when the
caller supplies another part of the worker’s type.
In a statically false arm, including in a skipped helper, review
MUST omit the stored worker’s method signature and type arguments.
An input can supply a column’s spelling even when the parameter and
column have different names. A literal prefix retains its issuer.
If the column supplies a computed suffix, review MUST retain
the possible decimal spellings of the selected layout.
A leading input can instead select the declaration of its default
or of the protected column passed by the caller.
When a helper captures that value as a static input or evaluates
it in a static binding, review MUST retain the layout selected in
the helper’s scope. A row `static for key in [{key}]` reads the
preceding `static key` before installing the new column. The
selected name MUST retain the same supplier under that guard.
A protected input can select an arm or change a loop bound
through an interpolated cell, even if a same-named local
column supplies a single value. Passing the input through an
explicit hole can also supply the exact bare or quoted spelling
in the receiving guard. The forwarder can be in the caller’s file.
Copying a selected flag into a static binding before testing it MUST
preserve both the arm and the supplier of the original argument.
A statically false arm excludes its helpers’ field selections,
catalog reads and type queries from approval. Each call still binds
before the arm discards its statements, including nested calls.
For `syntax {T}=First` and `static for {T} in [Right]`,
pass bare `T` to a helper as `key`. Its default
`word({key}.bit_width)` reads the lexical `T` if the caller
omits `{T}` and `Right` if the caller passes `T`.
An exact protected input such as ``syntax {`T`}`` keeps its spelling
when a bare hole selects the same private slot. If `{key}` selects
a helper input declared as `` syntax `key` ``, it keeps the binding
supplied for that input, including a quoted operand that refers to a
lexical type while a bare column of the same name is in scope.
With `type Cell = bytes<u16le>` and `` static for {`Cell`} in [Other] ``,
pass `` `Cell` `` to keep the two-byte layout, or `` {`Cell`} ``
to select `Other`. With a quoted `` static for `Cell` in [Other] ``
column, pass bare `Cell` for the two-byte layout or `{Cell}`
for `Other`. Use an explicit hole when an older draft relied on
the receiving helper to select a column. The same choice applies when a syntax
input supplies the column name. If `` syntax `kind` `` receives the
caller’s `` `Cell` ``, then inside `static for {kind} in [Other]`
pass `` `kind` `` to use the caller’s layout or `{kind}` to use
`Other`. The helper’s formal spelling leaves this choice intact.
A nested column keeps the form written in its own header. For
`` syntax `kind`=Cell ``, bind `` `kind` `` in a row over
`[Middle]` and again in an inner row over `[Wide]`. Pass
`` {`kind`} `` to read `Wide`. Passing `{kind}` keeps `Cell`,
as it does when the outer column has a different name.
A public fragment that supplies this fixed argument records the
selected layout in its API. Edits to the unused layout stay private.
A closed column supplied to a field keeps its issuing file through
nested calls. If `static for {key} in [Early]` encloses
`static for key in [Late]` and no input binds `key`, passing
`` `key` `` as `ty` selects `Early` for `dst.{ty}[@0]`.
With an outer list of `[Early, Extra, key]`, the writes use those
three layouts in order. The last cell names the layout `key` in
the file that supplied it. A public template MUST record each
selected byte layout, including selections inside the receiving
helper's own loop. Imported layouts appear in selection order.
A supplied role keeps its earlier selection
through a helper default. A nested hole in an unfilled default can
still read a nearer column. An enclosing row
that binds none of the spellings does not change the choice.
The same rule applies to `..`. If a helper defaults `syntax ref=field.value`,
then forwarding `ref` to `fn change(edit ref:word)` through `change(..)?`
MUST select the same receiver and check the same live loans as
`change(edit ref)?`. This holds through intervening fragments and
when the receiver, index and field come from different columns,
including quoted columns. A saved selection MUST survive rebinding
the input even if the caller's quoted column has the input's name.
When the caller supplies a complete receiver name and a helper's
private column supplies the member, the receiver MUST keep the caller's
scope. A forwarded member MUST use the same column as a written member,
even if the caller supplied a protected name that a helper rebound.
A helper that builds the receiver name from shorter inputs gains
no access to a caller local by doing so.
If a caller supplies `Cell` for both
`syntax {first}` and `syntax {second}`, then `static for {second} in [Cell]`
can select the local module's `Cell` for the second input. Inside the row,
`expand Write(..)` supplies the caller's `Cell` to a helper requiring
`syntax first`, just as passing `{first}` explicitly does.
With `syntax base,syntax lane=base`, a `static for lane in [Fresh]`
row supplies `Fresh` if the helper requests `syntax lane` through `..`.
The same rule holds for `{dot}{dot}` with local `syntax dot=.`.
If the caller supplies `{slot}` for `lane`, forwarding bare `lane`
MUST preserve that operand even inside a separate `static for {lane}`
row. An unbound `{slot}` cannot acquire the row's layout or edit
permission when the helper interpolates it. This restriction MUST
also hold in required types and defaults. Pass `{lane}` explicitly
to select that row.

When a caller passes `Old,Old,Old` to `key,other,peer`, each whole
input keeps its own binding. Inside `static for key in [Narrow]`
and then `static for other in [Wide]`, `expand Store(data,key)`
supplies `Narrow`. Passing `peer` still supplies `Old`. The template
reports the layout selected by the helper in each case.
This also applies to defaults. With `syntax a=Left,syntax b=Left`,
a new binding of `a` leaves the independent default for `b` at
`Left`. Write `syntax b=a` to follow a new bare binding of `a`.
An explicit argument for `b` replaces that default.
Suppose a fragment binds `static for T in [X]` and passes
`` `T` `` to `syntax {T}` in another module. That module passes
`{T}` to its own helper as `key`. Inside `static for {Other} in [Y]`,
the helper’s default `sizeof<{key}>()` reads the caller’s type `T`.
Inside `static for {T} in [Y]`, it reads `Y` from the new binding.
A required operand such as `n:key` MUST use the same selected type
and declaring module, including when the type is an argument of
another type such as `Nest<{key}>`.
Passing `` `T` `` to the helper in either loop reads `T` in the
helper’s module. The public template records the layout used by the
default in its defining scope.
An annotation `n:{key}` MUST select the same type as `{key}` in
`word({key}.max)`, even if a loop binds the quoted name again.
In that case `n:key` and `word(key.max)` can select a different type.
For a forwarded input, the same spelling in the helper’s body MUST
keep the selection and module of the default until another column
binds that input. A separately declared braced input takes
precedence over the unbraced alias in both reads, including when
the input is supplied by a syntax default.
A quoted input that copies an earlier selection can itself name
a column. Forwarding that input MUST keep its column in the
receiving parameter type, value default and body.
If the original and its copy name different active columns, all
three reads MUST follow the input passed to the receiving fragment.
For a closed call through private fragments, the public template
MUST record the selected default even when the call interpolates
a quoted input or a syntax default copies its column.
If a quoted alias and its hole select different rows, the template
MUST record the default selected by the spelling written at the call.
If an open call reuses a bare local while a separate hole keeps
its enclosing cell, approval MUST cover that cell. A default assembled
from several such holes MUST include their joint selections.
When a helper default copies a supplied name, approval MUST follow that
name and any other input used in the same selection. The names may be
passed as separate operands or joined before the call. Supplying a bare
name beside its explicit slot MUST include the selection made when a
caller column already binds that name. If several caller cells fill
a name assembled by the provider, keep its fixed pieces and review
the available names those cells can complete together. A repeated
cell MUST keep its identity across operands, including inside a longer
name. A leading caller cell keeps the caller’s catalog scope.
A helper body MUST preserve the supplying cell in catalog reads
and byte layouts. Separate inputs with equal defaults can vary
independently.
When an input and a protected column share a name, a composed
operand MUST retain the cell selected by the binder.
This rule also applies to a code label. If two nested columns
select different labels, interpolating one in a syntax or value
default MUST preserve its selection without granting access to a
later column in the receiving fragment. An operand supplied by an
earlier column MUST retain that supplier even when its spelling
matches another column. Interpolating a hole again can add
another pair of braces around one name. Such a name keeps its
whole operand identity. Joined names retain separate components.
An explicit input hole in a computed suffix MUST keep its selected
cell even when the whole input has a different spelling.
Forwarding the whole input through a helper MUST preserve that
cell for an explicit hole in a later receiver. A marked helper
input can carry that cell through a private loop over the bare name.
The last receiver MUST keep the selected cell when a peer is fixed.
Forwarding the computed name to a known helper MUST preserve the
caller’s marked column through the helper’s own selections.
An issued layout choice covers the computed pattern only in its
lexical scope.
This applies to the computed name in a statement, typed operand or
default. A column that did not supply the hole MUST NOT add a price.
An indexed table or column MUST retain its selected result type.
Only a separator outside the computed name selects a column.
The stored cells remain private.
When a closed statement fragment computes a catalog name or member
from a static input, its review MUST include the selected value in
the catalog's supplying file. A catalog value passed as a static
input and read by the body MUST retain its own supplier even when
two different rates select the same member.
A static word bound before the call or before the selector MUST
keep its lexical scope, including when read in quotes or forwarded
by `..` to a required input. A code consumed by the arithmetic
MUST keep its value and supplier even if the same set of names
is selected. An unused public input MUST NOT prevent review of a
fixed selection. A literal prefix followed by a computed suffix
selects the literal name even when an input has the same spelling.
A default that copies an earlier static input MUST select the same
word at every use of that copy on each visit through a list.
If one row supplies a literal and another forwards a replaceable
word, the literal stays fixed in its own row. A braced list column
MUST preserve the same choice of word. Review MUST keep each
resulting catalog and member from the file that supplied it,
including codes used to compute the name.
Continuing a grouped operand, selector or static binding on
another line MUST preserve these requirements.
A supplied syntax operand MUST retain the code values read through
that input, including earlier words copied by `..` or embedded in
an expression. Reading a quoted code column MUST retain the value
supplied by that loop. A range that omits an optional syntax input MUST
keep its default in the declaring scope. Assigning a selected code
to a static word before reading it MUST preserve the selection.
For a literal list supplied to a fragment, review MUST retain
the code values read from its cells in the supplying scope,
including the order and repetition of the selected rows.
A reference in an unused column MUST NOT add its price.
If a protected input supplies a bare column name, an earlier quoted
column MUST leave the whole hole open for that binding. A field
write and an interpolation of that input in a catalog name MUST
use the same column.
With `` syntax {`item`}=item `` and separate columns `{item}` and
`` `item` ``, forwarding `` {`item`} `` passes the protected input's
literal name `item`. In the receiving helper, `dst.{key}`, a
`{key}_Cost::Fee` default and a `{key}_Lane.bit_width` default
MUST keep that name. Forwarding `{item}` selects the braced column.
A supplied hole MUST remain open through a syntax
default that copies it, until its column is available.
When an override names that column or matches an enclosing
hole, the public promise MUST include the member or layout
selected by the override as well as the default selection.
A supplied hole can keep its earlier binding when an inner
row reuses the same bare name.
A slot can remain open across several calls. Inside
`static for {T} in [X]`, an applied `sizeof<{T}>()` default
with no input binding `{T}` reads the caller’s `X` even if
the intervening calls never name the column.
A body hole requires a column in scope or an input from that scope.
When a fragment forwards the hole, the receiving body MUST use
the inputs of the invocation that supplied it. Forwarding cannot
grant access through an unrelated input.
Supply `` `T` `` for a helper’s `syntax T` and
let that helper bind `static for T in [Y]`. With no competing
caller slot, forwarding `` {`T`} `` selects `Y`. Editing
an unrelated private type leaves that layout promise intact.
If the caller binds `` static for {`T`} in [X] `` and passes
`` `T` `` for the helper's `syntax T`, forwarding `{T}` from
`static for T in [Y]` as `syntax key` supplies the caller's
`X` to a default `sizeof<key>()` or an annotation `n:key`.
With `[X T]`, the calls read `X` and the caller's `T` in that
order. The public promise MUST include both layouts.
In `Decide(place dst)`, `static for k in [dst,Peer]` can pass
`k` to a helper’s `syntax x`. A default `sizeof<{x}>()` reads
the types `dst` and `Peer`. Both appear in the promise even
though the captured place also has the name `dst`.
The caller can itself supply `` {`T`} `` to `syntax Q`.
If the helper binds `` static for {`T`} in [Y] `` and forwards
`Q`, the default reads `Y`. The unfilled hole in the caller
contributes no other type to that read.
If an earlier input supplied the suffix of a name whose prefix
is still open, an unrelated row leaves the suffix intact. A
later row can bind the complete name.
A single default such as `word({book}::{item})` can use a lexical
catalog with a selected label, or a selected catalog with a lexical
label. The review includes the prices for those combinations.
A syntax operand can complete an owner or member name. Write
the separators and operators in the helper, or pass the entire
expression as one syntax operand. For example, a helper can read
`value +% {stem}{slot}.bit_width +% Rate::{member}`.
Supplying `Shape,2,Tax` includes `Shape2` and `Rate::Tax`
from their respective suppliers. A constructor or layout query
using `{stem}{slot}` includes the selected type too.
Binding the property in a static word still reads its type.
A whole forwarded name can denote a live place. Reading that
place’s `bit_width` field leaves the same-named type private.
In `static for name in inputs`, `{name}.bit_width` follows the
column. If `syntax saved={name}` captured the original name
before the loop, `{saved}.bit_width` still reads the original type.
A representation such as `Shape2.max.bits` or `Shape2.nan.bits.low`
also reads the type that supplied the endpoint. Supplying only
`.low` after a literal `Shape2.nan.bits` in the helper leaves
that type private. In `Shape2<Item2>.from_bits(65537)`, a supplied
`Item2` selects the argument independently of the receiver. A supplied
owner or constructor spelling selects `Shape2`. If a private condition
such as `false && live` excludes the row, its operands add no facts.
With `syntax slot=1,syntax stem=Shape`, supplying only `2` and
forwarding both slots through `..` lets `{stem}{slot}` select the
provider’s `Shape2`. Supplying `2,Shape` selects the caller’s type.
An operand can also supply the whole expression. If a static input
captures `key` from `nameof(Tags,1)`, forwarding `71+%{key}.bit_width`
selects the type in the capturing fragment’s module. A syntax input
can forward the computation to a static input in a different module,
which then supplies the type. If two imported names select the same
type, the review keeps both bindings. Redirecting one name can
change the result even if the set of types stays the same. Each
module can supply its own binding for the same spelling.
The same supplier rule applies when a static word and another
operand form a code member such as `Sale::Tax`.
If two static inputs capture the same word, forwarding them through
another call preserves that equality. For `Frame{a}::Tax{b}`,
calling a helper with `k,k` or letting `b` default to `a`
includes `Frame1::Tax1` but excludes `Frame1::Tax2`. Supplying
two independent words retains both combinations even when one
replaceable public input defaults to the other.
When the caller can enable either arm, the review follows both.
A protected caller column can supply both the guard and a name
inside the selected arm. For example, with `Y` protected and set to
`true`, a static input that captures `Y` as `key` can select the
receiver’s `true_Size` in `sizeof<{key}_Size>()`. A syntax input
that forwards the leading word selects the caller’s declaration.
Known inner conditions still select their own rows. A literal read
used only inside a private statement adds no such requirement.
A caller can give two columns the same name or supply a name
that occurs in a later selector. With `First` supplied for `T`,
`static for T in [Left]` can make `Ink_{First}` select `Ink_Left`.
A selector can also retain a supplied name while a later helper
reads its rebound value. The review follows both columns when a
default uses the selected catalog and label together. The same
rule applies to the parts of a type in `sizeof<{a}_{b}>()`.
A static binding used by a typed call or an emitted declaration
can combine an input and a selected column. With `syntax T=First`
and `static for {S} in [T]`, `{T}_{S}.max.bits` reads the maximum of
`First_First` by default. The review follows the parts of a catalog
name in `{T}_{S}::*.len` or in an emitted `word[Pair_{S}_{T}::Size]`.
When a single row copies a bare input to a fresh column, the two
holes can repeat the same supplied spelling. The review also keeps
a protected member such as ``End::`T` `` literal. A helper
can forward a supplied name before rebinding it. When a helper receives
`Width` for both `b` and `d` and a row binds `{b}` to `Fee`,
`Right::{d}` still reads `Right::Width`. Review the value of
`Right::Fee` if the operand uses `Right::{b}` instead.
An operand such as
`` `S`.bit_width `` can retain the provider’s `S` under a bare `S`
binder or read a column given that name by a forwarded input.
The report can include choices that no single call uses together.
A caller’s column can fill a member or a hole after a literal prefix
even when an inner statement row binds the same input. For example,
a helper receiving that input as `key` can read `Fees::{key}`,
`Toll_{key}::Rate` or `sizeof<Bytes_{key}>()`. The review includes
matching members, catalogs and types visible in the helper’s file.
An intervening row such as `static for item in [Pick]` can rebind
a forwarded name. A hole can still read the name supplied earlier.
For `sizeof<{key}>()` that name carries the supplying file’s type
scope. A matching type declared in the intervening file cannot
replace it.
In a fragment without syntax inputs, binding ``({`AltBook`}, S)``
to `(Alt, First)` and forwarding bare `S` to `{book}::Price`
selects `First::Price`. An explicitly named helper input can also
keep a whole catalog name while a prefixed type uses a private
column. The review follows each read in its own scope.
An ordinary statement expands its fragment calls before binding its
iteration columns. A declaration row around a generated worker can
supply a fragment name. A row inside that worker can then supply a
different value for an input type or an applied default. The review
follows both uses through intervening fragment calls.
A caller that supplies the name of a worker’s private column can
select an earlier helper with that spelling. An explicit argument can
match a column on its own or after the helper appends a suffix.
An omitted syntax argument takes its default in the helper’s scope.
When splitting a nested call into arguments, the review treats braces
inside a quoted token as literal. They cannot turn a comparison into
a type application that absorbs the next argument.
When a nested call spells `<` and `>`, an open name can change where
its arguments end. With `n=4`,
`{n}<6,4>(3)` supplies two comparisons. With an identifier in
that position the adjacent angles can keep the comma inside one
application. For a known helper, the review includes the input
requirements and applied defaults of both readings when they fit
the declaration. The closing angle of a capture such as
`sizeof<Pair<T,U>>()` stays with the opener. A comparison
needs a right operand. Other syntax can still supply an operator
inside the captured expression. An angle supplied by a known
syntax argument or default can also change which operand or default
fills an input. The review uses both readings of other open angles
in that call. Separate inputs with the same default can receive
different overrides. A helper can forward an earlier input through
`..` in its body or a syntax default. When known syntax supplies
individual dots, the first dot determines which bindings the marker
can forward. A marker in a default sees earlier inputs. A statement
row can rebind those names when the helper uses them. Two readings
with the same argument count can supply the input from different positions.
When the caller selects the helper, a comparison
can expose a complete lexical fragment name as a separate argument.
The review includes that fragment in `offeredFragments`. Each argument
list keeps its original input choices and lexical scope, even when
a relay puts it inside another list. One call can share the fragment
entries for repeated uses of the same bound list.
Punctuation introduced only by a later caller
can form an argument list absent from the report.
When caller syntax can give a column and an operand the same name,
the review includes the requirements of the matching row. If one
input type or default reads several columns, it follows them together.
For a caller-supplied fragment, the review follows matching columns
in each explicit selector and records the reads on the call itself.
The enclosing template reports any matching selections it reads in
a static binding, condition or iteration before the call.
Two plain arms can share an entry in the enclosing scope when their
requirements and selected helpers agree, including nested calls.
Within a scope, the reader records each such entry once, in order of
first use. Distinct helpers keep their own entries even when they
select members with the same spelling and value.
An entry’s `constants` reports code reads in input types and selected
defaults, including choices passed as a complete operand such as
`Fee::{color}` or `Ink_{shade}::*.len`. The supplying file binds the
catalog in that operand.
When a fragment supplies rows to a projected catalog, the entry also
describes those rows under `patterns`, with their `selections` and
scalar `constants`. A shorthand member selects from the enclosing
column’s catalog and appears in the family’s `constants`. An explicit
selector appears in the contributing fragment’s `constants`.
For a projected byte cell, `byteSplices` maps a selected operand such
as `Book::Start.text` or `..Book.text` to a byte literal. The report
uses one `\xHH` escape per byte. A spread concatenates the column in
row order. The family or fragment that contributes the cell reports
the selection. The query follows syntax defaults and fixed arguments
to their defining catalogs. A helper can use its input name to
distinguish a forwarded operand from its own selection. Known loops
keep each row’s arguments together. An interpolated catalog, label
or field can select several values. The query includes the available
choices that match the literal parts of the name. A literal argument
or an omitted input with a fixed default narrows the selection through
nested calls. When a composed operand comes from another file, the
key pairs the written input with the choice, as in `book=Tint_B::Color`.
The fragment’s own `Tint_B::Color` can have a different value.
The same rule covers scalar reads such as `Tint_{shade}::Color`,
`Tint_{shade}::*.len`, an input that can supply `*` in
`Book::{member}.len` or `len` in `Book::*.{property}`,
and the shorthand `Color` in a column of type
`u8<Tint_{shade}>`. A loop such as `static for key n in Tint_{shade}`
reports the matching code families or static tables under `collections`.
`Tint_{shade}(..)` selects record fields. Each entry lists its rows in
binding order and starts its own index. A leading syntax input supplies
the scope of the composed name.
A bare declaration-family parameter leaves a quoted catalog root literal.
A protected parameter of the same spelling supplies that root. Its default
selects in the provider and an explicit operand selects in the caller.
With `Keys=Alt`,
`` static for key n in `Keys` `` reports the defining file’s
`Keys` rows. A column typed `u8<{Keys}>` follows the argument.
A worker with input type `` u8[`Keys`::Start.`mask`] `` reports the
declared column of the literal catalog, including when the worker
inherits the input type from a signature or a `places` declaration.
If an outer row supplies the name of an inner loop’s collection,
the inner selection lists the supplied `collections`.
When an input supplies an entire loop collection, `rows` can show
the defining file’s table or list default. A bare signature name
in those rows keeps its lexical contract. If the caller can replace
the rows, a selector such as `..Hue_{key}` also follows matching
names outside the default collection.
A public fragment can supply rows to a catalog declared by its caller.
When a fragment with syntax or static inputs contains recognizable
member rows, its entry includes `patterns`, selections and lexical
values even without an enclosing schema. This also applies to a
fragment that forwards to a known member fragment or lets a syntax
input select the fragment that supplies the rows. For example,
`return 3` can supply a member named `return` with a cell value of
3. The caller’s schema determines how the cell is read. The report
does not establish that every expansion is valid.
The input types resolve code reads in annotations and explicit syntax
arguments using the file that supplied each name. An explicit argument
replaces the default. A default naming an input signature contributes
its shape under `signatures` when the header uses it.
For a declaration family, `headers` lists readable direct `fn`, `proc`,
`asm fn` and named `signature` declarations in body order. A policy
worker's heading keeps the `policy` keyword. Each gives
its `name`, `header` kind, visibility, input and exit roles, defaults
and physical frame. The name of a spliceable input group starts with
`..`. A complete signature keeps its declared name. Template
parameters stand for themselves. When a placeholder could hide how
the family builds a name such as `{tag}_size`, `patterns` also
retains the declaration as written. It preserves quotes or braces
when removing them would change which input or static column supplies
a name. The same rules determine which private types the review
includes for inline and indented members. The reader uses earlier
signatures and `places` in the declaration's scope. Names in syntax
defaults resolve where the defaults were written. A heading's `arithmetic`
appears when its policy differs from the family's.
For a role signature with an `= core` body, the heading retains the
caller's result labels. A name given to an anonymous result inside
that body stays local.
If the reader cannot resolve a heading or data declaration, `patterns`
retains its written syntax in declaration order. For example, a caller
can supply an input splice, the number in `n:word=initial` or the
keyword in `f{tail} name(..Inputs)`. When a syntax input or loop row
supplies a keyword such as `pub`, `policy` or `fn`, the written
heading, reachable types and signature choices still contribute to
the contract. Patterns
retain relevant local settings and omit inline worker bodies and
private Core result bindings. They also show numeric tables and their
rows, maps, interfaces, implementations, method bindings and provider
declarations. Concrete specialization arguments and receivers can reach
private types. Query the instantiated worker for its typed contract.
`data` lists direct type, code and static table declarations the reader can resolve
with those placeholders. Each string shows the normalized declaration,
including visibility, member defaults and any code rows. Plain code
labels show their numbers. A generated field or label can also appear
in `patterns` with its interpolation intact. The reader expands shared
field types and normalizes spacing in type arguments. Field types,
borrow origins and alias targets can reach private types. Code reads
in their dimensions contribute to `constants`.
When a field spread needs caller syntax, `fieldGroups` lists the
labels of each available code family or static table in field order.
For `..Tint_{shade}:u8`, the labels determine the names and positions
of the byte fields. Only the first column of a static table supplies
labels.
A family's `frames` lists the layouts it generates. Each layout
reports `public` and `names` in slot order because the instantiating file owns every
field, including those it does not expose. Layouts with interpolated
members or states appear in `patterns`.
`selections` lists declaration-level `static for`, `static if`,
`static else` and `namespace` blocks in source order. Each shows the
`selector` and its own `headers`, `data`, `frames`, `patterns` and nested `selections`.
Worker names in a namespace heading are local. For example, `read` in
`namespace scale` publishes `scale_read`. An input group named `Args`
in that block is still `..Args`. A child can replace
inherited place types. Dedent restores the parent's settings.
The reader retains one symbolic copy of the declarations. It keeps
braces in composed names and for a binder declared as `{name}`.
It normalizes operator spacing and reads
literal row groups before displaying a selector. Literal cells keep
their spelling because a cell can supply part of a generated name.
A known collection contributes its `rows`. The selector retains
`(..)` for product fields. A fixed earlier sibling supplies those
rows only when it has the selected kind. A sibling alias can refer to
another product declared before the selector. Its type arguments can
choose the product. The alias can quote the product or a type argument
in backticks. Names inside a provider's own alias keep their
original scope. A sibling table with known projected rows shadows
the file table just as a literal table does. If a branch or a supplied
name, modifier or declaration keyword can shadow the file catalog,
the report includes dependent reads through either collection.
Variant cases that depend on an input remain symbolic.
Aliases from separate branches can contribute several possible layouts.
A collection passed through a loop retains its caller’s scope. Cells and field spreads
follow declaration order. Array dimensions can use a later catalog
from the same invocation. Inputs can supply `codes`, `columns` or
a catalog option. For each schema the caller can select, a bare member
refers to its column’s catalog at the declaration site. For a named
override, the report uses the column’s label in
each known row. If a caller can select several
columns, it includes their possible members and defaults. Array
dimensions omit file catalogs shadowed by definite declarations in
that scope, including names from closed loops and names shared by
both arms of a conditional. A whole column passed to a fragment keeps
its supplying scope. Declaration-level static initializers appear in
`bindings` in their scope. The report keeps declaration branches
symbolic and does not run workers.
It includes static conditions and counted ranges that select assembly
clauses or instructions. An empty range omits its body even when no
operand uses the index.
When a guard reads a local binding, a collection row or a fragment
argument, the report includes that dependency. Each branch retains
its own guarded `expansions`. Private values used only as instruction
operands stay out of the report.
For a scalar code read such as `Book::{label}`, fixed syntax defaults
and known rows supply the catalog and label. Columns of the same
row stay together. A bare label after `::` remains literal. The
reader keeps this distinction in dimensions inherited from a
`places` declaration or a signature.
If a caller can choose the label or column, `constants` includes
the numeric choices in the known catalog, even when the parameter
has a default. Literal prefixes and suffixes narrow these choices.
The report can include combinations that a particular caller never selects.
A referenced private signature contributes its shape and types
without adding a public spelling. Capture types, generated worker and
closure headings, alias targets and record fields can reach private
types, including through a selector forwarded to a helper. For
`Size_{tag}`, a fixed row selects one name. An overridable syntax
default reaches all matching names in the scope of `Size_`. If
the family declares `type Size_{tag}`, that sibling supplies the
type. A caller can supply the declaration keyword. The resulting type,
frame, code family or table belongs to the instance that wrote the row.
When a caller supplies `places` or `signature`, type arguments and fixed
counts in that setting keep their lexical scope. Within a family body,
the report follows the nearest `places:` default if a selected heading
can inherit it, including for an anonymous inline result or an initially
vacant result place in `proc f(x?) -> x`. A typed place or a bare physical
slot in `proc f(x) ok(=) err(=)` is independent of this default. A written input
type also supersedes a named signature role, including a caller-supplied
`edit`. Adjacent typed groups retain each lexical annotation with or
without commas.
The family review follows slot and field types to their declarations,
including on both procedure exits. An inherited place type and a written
annotation can select different aliases even when they print as the same name.
If the caller chooses a slot name, review includes its possible settings.
A supplied `record` or `variant` keyword can introduce indented fields
or cases, including when the caller supplies only part of the keyword.
The `pub` before a type or worker can come from an input in the same way.
The literal `Size_tag` can still reach a separate private
definition. A leading syntax input uses the scope of its argument
or default. This applies separately to the root of `lib.Item`
and to each type in `Box<{lib}.Item>[Count::One]`, even when a nested
call fixes the import alias and the helper supplies the size. A bare
syntax input leaves a quoted root lexical.
For a fragment input declared as `` syntax `size` ``, the explicit
slot `{size}` selects its argument. A runtime place or value called
`Lane` leaves the type in `n:Lane` lexical.

A host-bound procedure has a `provider` object. It records the target
(`leaf`), calling convention (`mode`), explicit C argument and result
mapping (`call`), count of bound callback inputs (`callbackPrefix`)
and declared resource `effect`. These are the same checked facts
used in package source review. They contribute to the fingerprint of
the procedure, including through a re-export. A wrapper that calls
a private binding has no `provider` row of its own. Look for
the wrapper's `bodyExcludes` and `bodyEffects` and the choices
it can call. Package review includes the transitive `workerSafe`
guarantee.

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
Moving a function within its file preserves the
fingerprint. Order within each frame still matters. The API prefers an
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
declare one input. `view:Group` names a place, and `g view x:Group`
names three. To declare two inputs named `view` and `g` in that order,
write `view:Group, g:Group`.

In parenthesized inputs, `=integer` gives every name in the group
the same default. A generated declaration can use an earlier static
integer by name. [LocalRate](../../core/tests/integration/compatibility/1.0/local_rate.vive)
computes `cents` before declaring `rate:word=cents`. The group must hold
ordinary or `val` integers and the value must fit every resolved type. Transparent aliases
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

Each condition runs once if execution reaches it. Only a selected return evaluates its operands. For example, `if valid(key)? return lookup(key)?` propagates refusal from either call. An unnamed result exists only on success. A partial result on refusal must permit forgetting when the caller discards it. Bind it to a named place to observe it in a handler. [Calls and effects](../../core/tests/integration/source_forms/ordered_value.vive)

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
`score(a, b, right.x: c, right.y: d)?` supplies the four inputs in
order. A same-named group in the caller affects the operand expression
only. The label names the callee's member. Each component is a field
name and can use a contextual word such as `view`. After a source group,
`score(..first, ..second, right.x: c)?` and
`score(..first, ..second, x: c)?` both replace the first member of
the second group. In `score(..first ..second right.x: c)?`,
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
`pack(width height)?` separates arguments.

In a parenthesized input list, `..Name` inserts the inputs of an earlier local signature or imported group. [Declaration families](#expand-declarations-at-compile-time) use the scope of the name’s author. A signature can include groups and add its own inputs and exits. Expansion happens once, at the declaration, so a group cannot refer to itself or to a later group. Each reference occupies a whole comma-separated group. The signature must have at least one input and no type parameters, placement hint, frame states, vacant places or exit clauses. Both `..Name` and `:Name` keep the types, edit permissions and field openings declared with the signature. An omitted type uses the defaults at that definition, even after dedenting or expanding the group inside another signature. Results appended by the caller and body locals use the caller’s defaults. Duplicate names are rejected. The caller ABI and both exits are those of the expanded declaration.

```vive
signature Sample(edit total:word, value:word)
signature Weighted(..Sample, weight:word)
fn add_sample(..Weighted)
  total += value * weight
```

A static loop can declare `signature Pair{i}(edit row{i}:mutbytes, size{i}:word)` for each index. A procedure can then take `..Pair0, ..Pair1` in order. [Input groups and both exits](../../core/tests/integration/source_forms/logical_calls/arguments.py) · [Substitution proof](../../proofs/lean/ViveProofs/Parser/Headers/InputGroups.lean)

A logical procedure or named signature can list its input groups directly after its name. In `fn grow edit cap val shift`, `cap` names the caller's edited place and `shift` names a detached value. A mode begins a new group. A type annotation, field selection or named splice completes a group. For example, `fn inspect ..Bounds row(first last) limit` takes the inputs of `Bounds`, the record `row` whose fields it selects, and an ordinary `limit`. A comma can end a group explicitly, including when an ordinary input follows untyped edited names. Grouped names before a type annotation share that type. Procedures with empty frames can use `()`. The reader normalizes both header forms before expanding named inputs, so they share the same type defaults, ownership on both exits and caller ABI.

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
selection or signature splice. In `fn mix(x:u8 y z:word=1)`, `x` is
a required byte and both words default to one. Use a comma to end a
group of untyped names or before a borrowed role such as `&row`.
Commas inside type arguments keep their usual meaning.

Direct and parenthesized lists accept a signed integer or the `min`
or `max` of a built-in integer as a default. This also applies to a
defaulted output suffix. For example, `cap:word=u8.max` defaults to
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
In a statement fragment, the type, mode and opening declared for
a literal worker input belong to the defining file. A syntax input
that supplies the role name uses the settings where that name was
written, even when another fragment forwards it. Repeated uses of
that name in the worker body bind to its input. A default keeps
its defining scope. An imported fragment and its compiled package
retain the same settings. The public template report includes
the worker's selected settings, even for a private helper. Each
call MUST retain only the roles reachable with its arguments. When the
caller selects the helper, an operand that supplies a role name or
a worker heading can supply those settings. The report includes them
at the site that supplied the name. A column selected from a list,
static table or code family can also supply a worker input. A cell
such as `lane_{tag}` uses the settings in the file that supplied
`lane_`. The report follows the names a caller can select with `tag`.
When a fragment passes a selected column to a caller's helper, the
report retains each cell's settings for a worker role supplied by
name, in a list or in a heading. An exact field or input keeps its
binding when the helper interpolates the argument or places it in a list.
In a supplied heading such as `fn(part)`, a bare input name comes
from an earlier syntax input of that spelling or from the issuing
file. Supply `fn({part})` inside a loop to use a column named `part`.
If that earlier input supplies the name of a bare `static for part`
column, passing `fn(part)` in the loop also selects its current cell.
Quoting the default value of `part` MUST preserve this selection.
A quoted input can also name a quoted column. When
`` syntax `part`=prior `` supplies `` static for `part` in [lane] ``,
`` fn({part},{`part`}) `` uses `prior` and `lane` in that order.
The same roles travel through separate helper inputs.
With a separate `` syntax {`part`} `` input, a whole `` `part` ``
worker operand can select a bare `part` column across a nested
`{part}` column. Its review MUST include the bare cell’s settings.
For an ordinary `syntax part` supplied as `base`, a default
`syntax term=fn({part}):word` binds `base` there. If two nested
rows bind `part` over `[first]` then `[lane]`, a heading written
as `fn({base}):word` in the inner row binds `lane`. A quoted default
`` fn(`part`):word `` keeps the literal `part` even beside a later
quoted column. For each selected cell, the public fragment’s
contract includes the role’s settings and the field the worker
may edit. If one provider passes a name to another, use the
settings at the declaration that supplied the name. A private
chain with a fixed selection exposes that role to a caller-supplied
worker. A forwarded heading default retains that binding. Distinct
cells that supply the same spelling from different declarations each
contribute their settings. When the heading's supplier declares
neither the selected role nor a default type, a receiving worker's
declaration of that role applies. Importing this worker MUST preserve
its selected settings. If the spelling also names a captured
place, review MUST use the authored name for the role lookup.
A public syntax input MAY fill part of the role name through a
fragment with no type settings. Review MUST retain the fixed parts,
apply supplier precedence to each matching name and exclude rows
whose fixed logical operands rule out the worker for every choice.
Uses of the same slot in a bound row MUST agree. Equal defaults
on independent public inputs MUST keep their separate choices.
A mode before a template name belongs to that input.
Omitting the comma after a typed input or a
parenthesized opening keeps the next role and its mode separate
from the preceding group. The mode itself MUST NOT select a
signature role. Review follows the inputs of the selected heading
even when a column supplies a mode. If a public input supplies
part of a heading, other inputs MUST keep the settings selected
by their own columns. A protected hole in an issued
name can remain open to a caller’s column. The report MUST retain
the provider’s matching role settings. For a complete heading,
apply supplier and receiver precedence separately to each
matching name, including defaults. The receiver’s declaration
remains in scope when the caller supplies the list of cells.
Other columns fixed by the provider MUST keep their selected
names in the same heading. If an input can name a column, a
literal cell alone does not fix the name bound by that column.
A private helper given the column’s original name as a fixed
argument still binds its literal cell to that name.
Forwarding a whole worker input MUST preserve its supplier.
If `{slot}` reads a quoted syntax parameter and the caller supplies
an open operand, forwarding `pre_{slot}_tail` MUST keep that
operand open in the supplying file.
An unused copy of the input adds no role settings.
If an operand supplies an opening or a default such as
`owner.size`, `owner(size)` or `count=Limit::Max`, review MUST
apply the worker heading rules to select the root role.
In `{base}[{index}].size`, the supplied root and the index MUST
retain their respective scopes. The index closes the group even
when followed by a field name. A call excluded by a fixed static
condition selects no role or default value from the forwarded input.
If a single operand supplies the parenthesized list in
`fn {inputs}:word`, review MUST preserve each input's issuer and
the grouping of names and written types. In `{path}(size)`, if
`path` supplies an indexed place, review MUST follow the role of
that place through the opening. A borrowed input such as `&left`
closes its group. Review MUST follow `left` to its supplier even
when the borrow marker arrives separately.
A written type covers all names in its group or the root of a
selected field. Unused role declarations remain private.

If a public syntax input can supply the hole of a different column
in that scope, the report MUST cover the worker settings of the
selected cell, including its opened fields and edit permission.
A helper forwarding the selection MUST keep its supplier.
A fixed hole narrows this selection to its column.
If a caller supplies a column name matching a quoted worker operand,
the report MUST cover the selected cell. When a helper receives an
earlier selection, a later binding of the same column MUST preserve
that selection's value and supplier.
If the supplied name makes a later bare cell select an earlier
column, the review MUST include the worker settings from that
earlier column. A hole forwarded in a heading default MUST keep
its selected column when the helper consumes the heading.
A fixed `static if` or `static else` arm MUST preserve the enclosing
columns. Settings supplied only by a heading in the inactive arm
MUST remain private.
If a row ordinal alone determines the arm, only its selected rows
contribute worker settings. A separate syntax input such as
`{idx}` keeps its own binding beside a bare ordinal `idx`.
Even if a public syntax input defaults to a number, the report
MUST include any worker settings a caller can select by supplying
the ordinal’s name. When an explicit hole in the condition reads
a caller column, the report MUST include settings from each
row that the caller's value can enable. If a later column takes
the name of an earlier hole, the report MUST account for the
values it can supply to the condition, including inside a
composed operand. A local bare name takes precedence over a
quoted input when the condition interpolates the bare name.
A later binder that matches a public input can name an earlier bare
ordinal and expose a marked condition input from the caller.
The report MUST retain the rows that input can enable.
When the caller chooses the receiving fragment and the provider
fixes the heading and its enclosing rows, the report MUST use only
the settings selected by the bound controls in those rows.
If the name of that fragment also supplies a column, the report
MUST account for the rows that the supplied name can select.
If a caller can enable a nested call, the report MUST include the
settings selected when the call runs. Apply the helper’s own
static inputs and defaults in the row that supplies them.
An omission and an override can issue the same role name in
different scopes. The report MUST retain each provider setting
a caller can select through either route. This includes a caller
passing the name of a local hole as a cell in a later list.
When an omitted input copies the name of a column, bind that
name before choosing the supplier of its cell.
If a supplied cell and another hole use the same column name,
resolve both under one assignment, preserving quoted spellings.
In an indexed, nested or tuple row, each caller-named field MUST
keep its own position and supplier under that assignment.
For a caller-named tuple, each position that can supply the
tested hole contributes its possible values. A required tuple
input MUST preserve worker settings supplied by other columns.
If the caller can name a tuple position after a worker role,
the report MUST include the settings from each selectable cell
in its supplying scope. Use the complete role after substitution,
including any suffix on the selected name.
An interpolated capture MUST keep its authored role and supplying
scope unless the issued heading selects a column in its place.
When a heading default receives a hole for another column in
the tuple or an enclosing row, the review MUST include that
column’s settings.
When a joined quote selects a column, the worker role MUST keep
the selected cell’s supplier and the rest of the name.
A heading supplied by a default before the loop keeps its earlier
input binding through the loop and nested calls.
Explicit annotations also keep separate bindings for a bare
input and its marked column when both occur in a supplied heading.
For a joined name such as `` Price_`T` ``, a quoted input supplies
that piece even inside a loop with a bare `T` column. A fixed piece
narrows the review to the resulting name. Repeated occurrences of
the same piece retain a single selection. This also applies when other
pieces remain open. A delimiter in the name may be part of a supplied
piece. Review MUST retain each name with a consistent assignment.
Passing the joined name to a helper MUST preserve the quoted
input’s selection in a catalog read or a value default.
When that input leads the name, its supplier owns the lookup.
See the [selection grammar](../../proofs/lean/ViveProofs/Parser/Headers/Selection.lean).

A module can declare common parameter and result types with `places src:bytes, at count:word`. A later signature can use `src`, `at`, or `count` with its declared type. An explicit annotation in the signature takes precedence. A place declaration introduces no value and allocates no storage. Modes and refusal outputs belong to each procedure. Generic type names are resolved in the scope of the procedure that uses them. Imported procedures expose their fully resolved signatures.

For a generic call with one success result used as an argument, a known parameter type of the enclosing call can fill in missing type arguments. For example, if `visit` expects a `view<Row>`, `visit(byte_view(data)?)?` infers `Row`. An unbound parameter of the enclosing call supplies no type. If the result type remains undetermined, give the inner call an explicit type argument or bind it to a typed place.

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
  accumulate(n, edit total)?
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
exit for an out-of-range index. A call such as `rate(edit amount)?`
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

`lane_next(255)?` yields zero. `next(255)?` yields 256. Each import uses the defaults and prefixes of its defining file. [Nested and generated groups](../../core/tests/integration/source_forms/logical_calls/native_calls.py)

A file selects receiver methods independently of ordinary procedure names. For example, `methods lane_advance as advance, Reader.read` selects exactly those two procedures for `.advance(…)` and `.read(…)`. See [Methods and associated types](#methods-and-associated-types).

Mark a declaration template `pub family`, `pub fragment` or
`pub asm fragment` to publish its name. Each declaration generated
by a family has its own visibility.

A logical module binds a C provider with an ordinary logical signature. The binding is private by default. Prefix it with `pub extern c` to let direct importers call the bound procedure. For example, `extern c fn parse(job) -> width size ! failure = ff_parse` takes one live word and publishes width and size on success or failure on refusal when the module declares `places: word`. Use `proc` in place of `fn` to position a vacant argument among the live inputs. The ABI preserves that order. A failure-only result can use a named place type or the module default. The C provider must return normally. The optional `noescape`, `threadsafe`, `threadsafe noescape` and `transfer` contracts select the corresponding Core foreign calling convention. A host grants the declaring module authority to use these symbols. Direct calls and provider aliases use the same argument order and success and refusal places as the Core declaration.

In `extern c fn add(x:word step:word=1):word = add_step`, the outer
`=` binds the C symbol. A logical call `add(x)?` supplies one for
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
`return pair(x)?` forwards the results to the caller's declared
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
This includes type arguments carried only by the written type of a
forwarded field or group member. Multiple fields supplied by one
range contribute separately.

A checked integer field or numeric constructor supplies the width of
arithmetic involving generic calls on literals when neither a typed
operand nor a matched type argument fixes it. With
`fn id<T>(x:T):T => x`, `u8(id(255)? +% 1)?` yields zero.
`u8(id<word>(255)? +% 1)?` checks the completed sum and refuses.
A receiving interval without a bit width cannot supply a wrapping
width. [Checked fields](../../core/tests/integration/source_forms/logical_calls/constructors.py)

In an ordinary generic function, a parameter can be the complete type
of one or more read or value inputs, including through transparent aliases.
If these are its only uses among the inputs, typed integer arguments
select a supplied type that can receive every typed argument by identity
or lossless widening. The selection respects nominal identity and
signedness. It constrains literal expressions before the destination.
If types conflict, the diagnostic uses names visible in the caller,
as in [`Count` and `Other`](../tests/inference/package-numeric-schemes/controls/mixed-nominals.vive).
An explicit type argument fixes the specialization.
Matching constructors supply type arguments even when alias expansion
erases them. Keep the first matched spelling in declaration order.
Resolve remaining parameters in each input before moving to the next
input or result. If an expanded slot fixes a different Core type for
an erased argument, use that type for the worker and its results.
This applies to typed inputs and typed vacant slots of a complete
call. Widening an expression result preserves the worker's type.

Given `type Mark<U> = u8`, define
`fn width<I>(x:Mark<I>, n:I):word => sizeof<I>()`.
In `fn open_width<P>(x:Mark<P>):word => width(x, 0)?`,
`P` could be a record, so `0` defaults to `word`. The slot for `n`
fixes `I = word`, and the call returns 8 even for `Mark<u16>`.
With `P:integer`, `0` can take type `P`, so the same input yields 2.

Given `type Same<U> = U`,
matching `Pair<Mark<I>,Same<J>>` against `Pair<Mark<u8>,u16>`
infers `I = u8` and `J = u16`, even though `Mark` omits `U`.

A numeric conversion supplies the type arguments of its selected alias.
For `type Key<I,V> = V` and
`fn extent<I,V>(key:Key<I,V>, n:I):word => sizeof<I>()`,
both `extent(Key<u8,word>(1), 0)?` and
`extent(Key<u8,f32>(1.0), 0)?` yield 1. To choose the eight-byte
argument, write `extent<word,f32>(Key<u8,f32>(1.0), 0)?`.

The operands and result of `sqrt` or `fma` share one precision.
An inferred result keeps the first written application at that
precision. Given `type Sample<I> = f32`, `x:Sample<u8>`,
`y:Sample<u16>` and `z:f32`, the results of `sqrt(x)` and
`fma(z,x,y)` supply `Sample<u8>`. Reversing the last two operands
to `fma(z,y,x)` supplies `Sample<u16>`.

At each corresponding field, element or loan, match written
applications before using the fully expanded storage. Follow
transparent aliases to the nearest application they share. For
`type Tag<P,Q> = Mark<P>`, `type Flip<A,B> = Tag<B,A>` and
`type Byte = Flip<u8,u16>`, matching `Byte` with `Tag<P,Q>` supplies
`P = u16` and `Q = u8`. Matching `Byte` with `Mark<P>` supplies
only `P = u16`. With `type Held<I> = &Mark<I>`, an
`&T` input can infer `T = Mark<u8>` from a `Held<u8>`.
Returning that loan preserves the referent's arguments. A shared
or editable window supplies its parent's element arguments before
the result destination can constrain a literal input. Two different
scalar aliases with identical storage supply no matching arguments
on that basis alone.

A fresh copy keeps the type arguments of its source or referent.
A take, a loan, an edit and a cut keep the arguments of the stored
element. Opening a compaction cursor or reserving a destination
slot also preserves them. A scalar input can read the loan from
`compact.last(cur)?` just as it reads a named loan. Core checks
the same storage and permissions.

With `type Tag<I> = word` and
`fn bump<I:integer>(x:Tag<I>, n:I):I => n +% 1`,
`bump(buffer.take(rows)?, 255)?` returns zero if `rows` contains a
`Tag<u8>`. Binding the item to a fresh place before the call gives
the same result. Use `bump<word>(...)` to select word arithmetic.

An inferred constructor uses typed field storage first. Match
remaining parameters in field declaration order, then apply numeric
literal defaults. Retain a matched spelling that resolves to the
selected storage, including inside a structured field. A type argument
supplied by a matching input fixes the result even if that type is
also the literal default. This rule applies to computed inputs,
including a field or element selected directly from a returned
aggregate. Match a scalar constructor by its established result
type. A method's receiver is its first input. Looking up a type
does not evaluate the producer or the index. Use the same
integer widening and first matched spelling for a nested result
as for its worker. An unrelated parameter can stay open while
identifying the selected field's written arguments.
If a field alias expands to a bare parameter, take that parameter
from the matching argument. Given `type Key<P,T> = T`,
a field `value:Key<P,T>` initialized with `x:Key<f32,word>`
supplies `P = f32` and `T = word`. A choice between the projected
field and `x` keeps `Key<f32,word>`.

With `type Tag<I> = word`, let `a:Box<Tag<u8>>` and
`b:Box<Tag<u16>>` be inputs to a worker
`step<I:integer>(x y:Box<Tag<I>>, n:I)`. If `id` returns its input,
`step(id(a)?, b, 255)?` chooses `u8` for `I`. Binding the first
input to a local gives the same result. Passing `u16(255)` fixes
the storage of `n` and selects `u16`.

The receiving type identifies a variant case such as `.Some(...)` or
a record written as `.(...)`, even through a generic call. Match
its fields as for the qualified case or named record. When a
parameter is shared by two aggregates, a known peer gives earlier
literal fields their types. For example, `keep(Row(0,x),id(b)?)?`
with `x:Tag<u8>` and `b:Row<u32,Tag<u16>>` infers
`Row<u32,Tag<u8>>` for `keep<T>(a b:T):T`.
A named constructor of literals can supply the family while typed
fields of a contextual peer supply the arguments. For example,
`keep(Box(255),.(u8(1)))?` selects `Box<u8>`. Use
`keep<Box<word>>(Box(255),.(u8(1)))?` to select word storage.
With `type Echo<A> = A`, `a:T` and `b:Echo<T>` share the same
parameter. A shared reference to an aggregate can supply the
referent’s arguments. If a field alias names another parameter
that its storage omits, match that argument independently.
When one parameter stands for a whole aggregate, its first matching
application must describe the complete storage after alias expansion.
A field or cell selection reads the storage of its producer. To give
a list a specific element type before indexing it, declare the array
first or supply the type on a named constructor such as `Box<word>(1)`.
For `y:u16`, `word(y +% y)` keeps the addition at 16 bits and gives
the field word storage.
A named constructor in either arm can identify the family of a fresh
choice. With `record Byte n:u8`, `if flag then .(7) else Byte(0)`
selects a `Byte`. When the arms share a record family, each can supply
typed fields before either defaults its literals. With `x:Tag<u8>`
and `y:Tag<u16>`, `if flag then .(0,y) else Row(x,0)` selects
`Row<Tag<u8>,Tag<u16>>`. Only the selected arm runs. An empty case
can take its arguments from the receiving variant.
In `[Row(x,0),Label(0,y)]` with
`type Label<B,A> = Row<Tag<A>,Tag<B>>`, the second element receives
`Label<u16,u8>` while the array keeps the first element’s spelling.
[Computed aggregate inputs](../../core/tests/integration/source_forms/logical_calls/constructors.py)

If two or more scalar inputs share the selected storage, keep the
first supplied type application for that storage. This applies to a
bare call parameter, repeated fields, array elements and the scalar
result of a choice. A typed scalar expression keeps its arguments
when used inline. Each arm computes with its own input types. When
the choice retains a reference, the first arm supplies the referent's
type spelling. A generic value input that reads this reference keeps
the referent's arguments.

A choice between named windows keeps the first arm’s written type
when it matches the selected storage. A cut constructs a fresh
window with the parent’s element arguments. A byte selector supplies
its own layout, so `data.u16be.bytes` yields a fresh raw `bytes`
view even if the source has a generic alias. Given
`type Tag<F> = word`, `left:Tag<f32>[2]` and `right:Tag<f32>[2]`,
`if first then left[..] else right[..]` borrows the selected array
with element type `Tag<f32>`. A generic input `row:Tag<F>[]` infers
`F = f32` whether you pass the choice directly or bind it first.
[Window choice example](../../core/tests/integration/source_forms/logical_calls/scalars.py)

For `a:Key<P,T>` and `b:T`, compare the two arguments for `T`.
Given `type Flag<I> = bool`, inputs `Key<f64,bool>` and `Flag<f32>`
supply `P = f64` and `T = Flag<f32>`. A match for `P` survives
different spellings of `T`.
An implicit loan matches the written referent just as an explicit loan
does. Given `type Check<P> = Key<P,bool>` and `key:Check<f64>`,
either `key` or `&key` supplies `P = f64` to an `&Key<P,T>` input.

The same rule applies within and across aggregates. With
`record Pair<A,B> a:A b:B derive copy forget`, a parameter
`Pair<Key<P,T>,Key<Q,T>>` can match
`Pair<Key<f64,bool>,Key<f32,Flag<f32>>>`. It supplies `P = f64`,
`Q = f32` and `T = Flag<f32>`. An open decimal passed as `Q`
uses f32 precision. An input already typed `f64` fixes `Q = f64`
because expansion of `Key<Q,T>` leaves only `T`. If the two fields
have different storage for `T`, the pair does not match.

Given `type Label<P> = word`, `a:word`, `b:Label<f32>` and
`c:Label<f64>`, `[a,b,c][2]` carries `Label<f32>`. The value comes
from `c`. A later `Label<P>` input infers `P = f32`.
With `[c,b,a][2]` it infers `P = f64`. If `c` instead has type
`Other<f32>` from `type Other<I> = word`, `[c,b,a][2]` keeps
`Other<f32>`. That spelling supplies no argument to `Label<P>`.

Arithmetic keeps the first written application whose storage matches
the result. With `b:Label<f32>` and `c:Label<f64>`, both `a +% b`
and `b +% c` carry `Label<f32>`. Reversing the operands to `c +% b`
selects `Label<f64>`. The same rule applies inside generic procedures and
when a call borrows the result. Static integer arithmetic and choices
follow the same rule. Both `static k := word(1) +% Label<f32>(2)`
and `static n := if true then word(1) else Label<f32>(2)` carry
`Label<f32>`. Their values are 3 and 1.
Only the data operand of a shift contributes. Predicates produce `bool`.

Specializing one input can fix the storage of another. Given
`type Byte<K> = u8` and `fn read<K>(k:K, v:&Byte<K>):&Byte<K>@v => &v`,
a `word` argument for `k` fixes `K`. With `fn id<T>(x:T):T => x`,
`read(k, if p then 255 else id(255)? +% 1)?` lends a temporary
holding 255 or 0. The open call and the addition use byte precision.
Choosing between `read(k, 255)?` and `read(k, id(255)? +% 1)?`
keeps the selected reference. An existing loan keeps its referent
type. A Boolean choice can initialize a fresh word with 0 or 1.
A value input with fixed integer storage can widen a typed argument.

An implicit borrow also keeps the referent’s written type when the
parameter is an alias for a loan. Given `type Mark<I,V> = V`,
`type Loan<I,V> = &Mark<I,V>` and
`fn extent<I,V>(tag:Loan<I,V>, n:I):word => sizeof<I>()`,
bind `pair:Mark<u8,word[2]> := [1,2]`. Both `extent(pair, 0)?`
and `extent(&pair, 0)?` yield 1. A typed `u16(0)` supplies the
storage of `I`, so `extent(pair, u16(0))?` yields 2.

A field, element or loan can fix the storage of an integer parameter.
A narrower value input can widen to that type in either declaration
order. For `fn next<I:integer>(n:I, tag:&I):I => n +% 1`,
bind `k:word := 1` and `n:u16 := 65535`. Both `next(n, k)?` and
`[next(n, id(k)?)?, u16(1)][0]` yield 65536. If `k` has type
`Tag<u8>` and `type Tag<A> = word`, the result retains `Tag<u8>`.
The same rule applies through transparent aliases on either input.
For `type Label<A,I> = I`, widening a `Label<u8,u16>` argument
to satisfy `n:Label<A,I>` with `I = word` keeps `A = u8`.

Lending a computed scalar keeps the same type arguments as lending
a local of its type. Given `type Tag<I> = word` and
`fn bump<I:integer>(tag:&Tag<I>, n:I):I => n +% 1`,
bind `x:Tag<u8> := 1`. Then `[bump(id(x)?, 255)?, u16(1)][0]`
yields 0. The addition wraps at eight bits before the array element
widens. Use `bump<u16>(id(x)?, 255)?` to compute 256.

An open numeric call can take the fixed integer width or floating
precision of the temporary lent to the next call. With
`fn sample<I:integer>(v:&I):I => v`,
`n:u8 := sample(sample(255 +% 1)?)?` yields 0. In checked arithmetic,
`w:word := sample(sample(-1)?)?` refuses when the signed result must
convert to a word. [Scalar arguments](../../core/tests/integration/source_forms/logical_calls/scalars.py)

A Boolean can share a bare generic read or value parameter with a
structural integer that admits both 0 and 1. The same rule applies
to inferred fields and array elements. Given
`fn first<T>(a b:T):T => a`, `first(true, u8(7))?` yields `u8(1)`.
The integer supplies the width and any matching type arguments.
Use an explicit conversion for a nominal domain or a range that
excludes either Boolean value.

For `fn sum<T:integer>(a b:T):T => a +% b`,
`word(sum(u8(255), 1)?)` returns 0.
`sum(u8(255), u16(1))?` and `sum<word>(u8(255), 1)?` return 256.
[Integer call examples](../../core/tests/integration/source_forms/logical_calls/scalars.py) · [Uniqueness of a common integer type](../../proofs/lean/ViveProofs/Arithmetic/Widening.lean)

For other bare parameters shared by the result and its inputs, declared
places take priority over computed inputs. Peers at the chosen priority
must agree on the type.
With `fn first<T>(a b:T) -> value:T => a`,
`item := first(9, u16(n))?` infers `u16`, and
`first(1.5, f32(2))?` infers `f32`. The same rule applies to
named inputs and transparent aliases. A type parameter's name cannot
select a type in the caller. For `fn bump<Tag:integer>(x:Tag):word => word(x +% 1)`,
`bump(u8(255))?` returns 0 even if the caller defines `type Tag = u32`.
[Argument type rule](../../proofs/lean/ViveProofs/Surface/ArgumentTypes.lean)
With `record Cell repr C value:word derive copy forget`,
`first(.(9), Cell(n))?` infers `Cell`. A conditional evaluates only
the selected arm. In a runtime expression, integer literals in both
arms must fit the receiving domain. A static integer choice uses both
arms to infer its type and checks literal bounds only on the selected path.
Reading a type does not evaluate an index, acquire a loan
or transfer a value. Inputs still evaluate in source order. The checker
verifies the complete call with the actual types and modes.

The same specialization determines the result type in an arithmetic
expression. With `fn second<T>(a b:T) -> value:T => b` and
`item:u16`, `v := second(9, item)? +% 1` binds a `u16`. If
`item` is 65,534, `v` is 65,535 and `v +% 1` is zero. Declaring
`v:word := second(9, item)? +% 1` widens the result of the
`u16` addition. Then `v +% 1` yields 65,536.
[Width and wrapping example](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A consuming input can take a computed value. For example, `xs[i]`
reads a copy under the ordinary indexed access rules and transfers
that copy. It leaves `xs[i]` in place. Passing an existing local or
owned field still requires `move`.

A [call](../SYNTAX.md#read-both-exits-of-a-procedure) can put results
directly into distinct vacant places of the same types. These include
the caller’s outputs at entry, a local just declared and an inferred
binding. A consumed input returned on success, a type conversion,
repeated destinations or a possible backedge still require staging.
Both exits keep their declared ownership obligations.

A call reads each scalar or by-value input at its position in the operand list.
This holds for result calls, `invoke` and call tests, including inputs
whose types are aliases or parameters. In
`combine(n, ready, bump(edit n ready)?)?`, the first two arguments
retain their earlier values. The edits remain visible to the caller
on either exit of `combine`.

In a result call, a scalar value input can name a place also passed for
edit. For `fn step(previous:word, edit n:word):word`, `step(n, edit n)?`
saves the value of `n` at the first operand. The same rule applies when
a lexical worker edits a captured scalar. A live loan of `n` still
prevents the edit.

An unmarked input supplies a value to an editable physical slot in a
result call when its type is known to be scalar. This includes a parameter
bounded by `integer` or `float`. An unbounded parameter or one
bounded by `key` or `ord` keeps the frame's place semantics even
when a later call specializes it to a scalar.

Suppose `proc swap<T>(a b:T, tag?:word)` exchanges its inputs. For
`x y:u32`, `tag := swap(x, edit y)?` sets `y` to the old `x` and leaves `x`
alone. Use `tag := swap(edit x, edit y)?` or `invoke swap(x, y, tag)?`
to exchange the original places. In either form, `u32(x)` supplies
a value at the operand's position even if `x` already has type `u32`
and the call infers its type arguments.
[Checked caller](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A record, variant or fixed array with copy and forget permission can
supply more than one read or value input. An ordinary aggregate read
denotes its place at entry. For example, in `values(r, r, r, revise(edit r)?)?`
with `fn values(val before:Row, a b:Row, tick:word)`, `before` keeps the
earlier value. Both `a` and `b` see the revised row. The same rule
applies to a declared aggregate field such as `box.row`, including
when forwarded by `..box`. An edit or consuming input requires
exclusive access to the place at entry.
[Field and forwarding example](../../core/tests/integration/source_forms/logical_calls/arguments.py)

Given `r:&Row`, `invoke inspect(r.item, out)?` can supply a field of
type `Item` to `view item:Item` or `val item:Item` when `Item` permits
copying and forgetting. A value parameter can edit its private copy.
Both forms leave the shared record intact on either exit.
A local function that captures a read-only `row` can also pass
`row.item` and lend its array in the same call, as in
[`lookup(row.item, row.item.names)?`](../../core/tests/integration/source_forms/logical_calls/arguments.py).

In an expression call to a procedure that accepts `p:&Row`, passing a
copyable `box.row` lends a snapshot taken at that operand. Passing
`&box.row` lends the original field, so a later operand cannot edit
its parent while the loan is live. In a physical `invoke` frame,
the bare record path `box.row` in a reference position names the original storage.
[Field loans and snapshots](../../core/tests/integration/checked_optimizer/snapshots.vive)

When a later argument can edit an earlier input of type `T`, saving
that value requires a copy. If a mutable field still has abstract type
`T` in the calling body, an ordinary read saves its earlier value even
when the body is later instantiated with a record. When the caller
already knows the field has record type `Row`, it reads the place at
entry. Naming either type through an alias preserves this timing.
The compiler infers the copy requirement from
the declared permissions, including forwarded inputs and captured edits.
The caller releases a private copy on refusal. On success, a result
that can borrow the copy keeps it live until scope exit. Otherwise the
caller releases it after publishing the results.
A record can derive `copy` alone when its fields permit
explicit disposal. An unrelated owner can remain borrowed.
[Copy and transfer examples](../../core/tests/integration/source_forms/logical_calls/arguments.py)
Edits, transfers and physical places without a read or value mode
retain their storage identity. To read the updated scalar, evaluate the
edit in a separate statement before the call.

A field borrow becomes live when its argument is evaluated, except when it [shares an indexed selection with an edit](#open-records-and-borrow-their-fields). In `inspect(&b.x, bump(edit b)?)?`, the second argument cannot edit `b` or `b.x` while `&b.x` is live. An edit confined to a disjoint sibling `b.y` is permitted. A formal whose type aliases `&word` can likewise receive `&rows[i].x` in a call that edits `rows[i].y`. To read after a conflicting edit, perform the edit in a separate statement, retain its result and then call `inspect`. [Argument cases](../../core/tests/integration/source_forms/frame_places.py)

```vive
places: word
pub extern c fn select_vps job id -> present base layers = ff_hsei_select_vps
```

In an importing module, `present, first, last = select_vps(job, id)?`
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
propagation. For example, `first, second = pair(x)?` publishes both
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
and fields. A parenthesized count in a type argument can span lines in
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
template declares a type named `prefix`.
Backticks can protect a type name or a name in its count. For example,
if a family supplies a number named `array`, use
``sizeof<`array`<u8,array>>()`` to protect the constructor.
In ``if try type.size(m,u8[K.`len`]) then type.size(n,u8[1+2])``,
each query uses its own count. After `import metrics as type`, the value
expression ``type.size(3,xs[K.`len`]?)?`` calls `metrics.size`. If a
local array shares the name `K`, this index uses the array’s length.
In `n = match key`, the same call can supply an arm’s value.
A statement arm such as `0 => type.size(n,array<u8,K::*.len>)` uses
the catalog count in the layout instruction. A fragment or declaration
family reports layouts selected by its inputs in instruction operands,
including instructions inside generated procedures. If the same input
selects the operation and the operand, both must match on one row.
When the family itself declares the selected type, the layout read
does not expose a private namesake in the supplying file.
A value arm that passes a place to `metrics.size` leaves its namesake
layout private. A tested query such as
`for item in pair where try type.size m array<u8,K::*.len+1>` uses the same rule.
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
In `row.first<u16[2],word>(n)?`, `u16[2]` remains
a type even if a place has the same name as the element type. A space
before `<` always selects comparison. For example,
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
`span(low high) := decode(input)?` initializes `span` and then introduces
`place span.low, span.high`. `span(..) := decode(input)?` opens every direct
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

An explicit frame call can forward a contiguous run of same-named places. In `invoke send(header, .., written) ?`, the first and last operands are explicit. The caller supplies each intervening place under the corresponding formal name. Locals and scoped field bindings obey ordinary lexical lookup. `invoke send(..)?` forwards the entire named frame. A storage group such as `%State` occupies one position in this range, including in a signature imported from a source or packed package. Core expands its fields in declaration order, just as for `invoke send(%State)?`. An empty argument list supplies no caller places, including on either arm of `invoke parallel`.

In an instruction body, a statement fragment MUST receive each named
caller place as a syntax input, including vacant slots with inferred
types and locals declared after `tabulate`. In `return {dst} Hit {src}`,
the case name `Hit` stays literal. Supply the destination and payload.
In `match call else arg with …`, the worker is named `else`. Supply
the input `arg` even when its name is quoted.
This rule also applies to each place in a call window.
Passing `buf` alone does not give a fragment access to the caller's
`off` in `{src}[off,1]`. A default is written in the fragment's
scope and obeys the same rule.

A statement fragment MUST receive the caller’s storage group explicitly. A literal `%State` or a `..` that would select the group cannot capture the caller’s fields. For example, `fragment Fill(place delta, syntax members)` can use `invoke assign(.., members)?` for a worker taking `delta` and `%State`. With `expand Fill(seed, %State)`, the forwarded `delta` is `seed`, even if the caller also has a place named `delta`. [Grouped call example](../../core/tests/integration/source_forms/frame_places/inputs.py)

In a logical call or constructor, a single `edit` or `move` marks
consecutive places up to the next comma. For example, `pair(edit a[i].x
b[j].y, mode)?` edits both fields. Each place retains its own evaluation
order, permissions and loan checks. Use commas between computed arguments.

A call result can supply the record, indexed element or window for the next
read. In `total = advance(edit counter)?.value`, the call runs once, with the
usual refusal continuation, and `value` is read from its result on success.
In `digits(counter, advance(edit counter)?.value, counter)?` the first and
last arguments see the counter before and after the edit. A returned view
can supply `lend(data)?[i]` or `lend(data)?[start,count]`. In
`read(&borrow(&row)?.cell)?`, the field loan lasts through the call to
`read` and retains its original backing. The selector uses the permissions
and lifetime of a fresh local bound to the result. [Evaluation, refusal and loans](../../core/tests/integration/source_forms/logical_calls/results.py)

A result call on a function or a masked procedure binds the live inputs in
declaration order. Vacancies between inputs do not occupy operand positions.
For `proc stamp(edit part:mutslice<word>, total, view key:word) ok(=,total:word) err(=)`,
`score := stamp(.., part: edit rows[i,1])?` forwards `key` and binds
`total` to `score`. Use `invoke` to pass a named storage frame.
[Window and interleaved result](../../core/tests/integration/source_forms/logical_calls/windows.py)

A result call can forward any one contiguous run of matching input names. In `next = read(.., width)?`, lookup binds required places in the prefix in input order. With `read(..packet.bounds, width)?`, the same input names select fields of `packet.bounds`. A projected source is a named place followed by zero or more field selectors. The receiving signature supplies the edit mode. A transfer requires an explicit operand such as `item: move item`. A forwarded shared-reference input borrows its place before the next operand is evaluated. For example, with `data:&buffer<u8>` as the first input, `read(..packet, n)?` supplies `&packet.data`. A place that is already a shared reference passes through unchanged. Explicit operands retain their own modes and evaluation order. The call still publishes its result and refusal payload through the enclosing expression.

A caller with qualified inputs can write `read(..left, width)?`.
Each forwarded name selects a member of `left`. A single range
fills the positions left open by explicit inputs. With multiple
ranges, each qualified group supplies its declared number of inputs.
One remaining range can fill the other positions. In
`compare(..a, ..b, ..)?` the group names can differ from the
callee’s qualifiers. The receiver’s member order and access modes
apply. A named override such as `read(..left, x: 0, width)?`
substitutes just that operand. The same alias and occupancy checks
apply to the expanded call. [Example](../../core/examples/page_log.vive)

In a result call, `..` forwards required inputs. A statement such as
`rows[i].bump(..)?` leaves fresh results unbound. Their types must
permit forgetting. Matching local names do not bind outputs.
If an unbound owner is still live at an exit, the vacancy error
identifies the producing call and any declared result name.
Bind the value, then consume or return it.
To receive the results of `fn pair(val key) -> low high ! low`,
write `low high = pair(key)?`. On refusal `low` receives the published
value and an initialized `high` retains its previous value.
[Result bindings](../../core/tests/integration/source_forms/logical_calls/results.py) ·
[Indexed call](../../core/tests/integration/source_forms/logical_calls/members.py)

In a result call without a range, a positional prefix can be
followed by named inputs in declaration order. This is the same rule as
for a record constructor. Supply each required input, give each name
once and keep explicit modes such as `dst: edit row`. Only a declared
default can fill an omitted position. For a procedure with inputs
`(seed:word, fee:word=7, scale:word=2)`, `price(seed, scale: 5)?` supplies
7 for `fee` even when the caller has a visible `fee`. A method receiver
supplies the first input. [Named operands and defaults](../../proofs/lean/ViveProofs/Parser/Arguments/Binding.lean) · [Forwarded places](../../proofs/lean/ViveProofs/Parser/Arguments/Order.lean)

Named operands immediately after a range override individual positions. In `request(.., count: limit)?`, the `count` input comes from `limit`. In `Row(1, ..bounds, middle: value, 2)`, the first and last positional operands select the ends of the record. The range fills the fields between them by name from `bounds`, using `value` for `middle`. Each override names one position inside the range, in declaration order. After several fixed input groups, labels for trailing operands can follow the last group’s overrides. The source can omit the overridden field. Explicit operands keep their usual modes and evaluate once at their position. This rule also applies to constructor literals, as in `Row(..0, count: width)`. [Executable cases](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A result call may repeat a scalar literal. In `port.read(1, ..0, count: n, 2)?`, the receiver and the first and last positional inputs bind as usual. Each intervening input takes the literal `0` except `count`, which takes `n`. Each copy of the literal is typed as if written at that position. For a `val` or `take` input, `..0` may initialize a fresh value using the same type evidence and initialization rules as a typed place. An earlier fresh owner is dropped if a later input refuses before the call. A fill cannot edit or move an existing place. Use a named operand with its mode for that position. [Executable cases](../../core/tests/integration/source_forms/logical_calls/arguments.py)

The range `..source` supplies matching fields of that record,
including named projections of nested fields. A qualified input
uses its published path. For an input named `price.base`,
`charge(..order)?` reads `order.price.base`. An absent field takes
its declared default or requires an explicit operand. A selected name
uses its default if the caller cannot read the underlying child field.
With `child(*):Price`, if only `Price.cost` is
readable, `charge(..box)?` supplies the cost and keeps the default fee.
A caller with access to `Price.fee` supplies that field instead.
[Imported and local callers](../../core/tests/integration/packages/import_types.py)

A record range does not look up matching locals. For example,
`request(..packet, limit: limit)?` uses the local `limit`
whether or not `packet` has a field of that name.

A procedure statement or test without `invoke` supplies live inputs.
A range in `f(..)?` forwards inputs only. To write several results,
use a tuple, as in `low high = split(..)?`. To create two locals use
`low high := split(..)?`.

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
forwards `%State` and writes the answer to `echoed`.
In a complete frame, individual inputs also accept expressions,
windows and explicit modes alongside groups and capabilities.
An input can select an element or window of a computed sequence, as in
`invoke echo((values(k)?)[i], out)?`.
For example, `invoke score(%State, values[..1], edit total, seed +% 1, first)?`
lends the first element of `values`, edits `total` and writes `first`.
Suppose `%G` has fields `left` and `right`. If the caller takes `%G`,
the marker passes that frame. Otherwise it supplies the caller’s
ordinary `left` and `right` places in order. Other frames in the
header do not change this rule. For example, [`invoke mark(edit rows[0], %G)?`](../../core/tests/integration/source_forms/logical_calls/places.py)
binds `left` to `edit lo` and `right` to `view hi` inside a closure.
The same cut works in `edit.call`. Slots in a grouped signature retain their
declared identity across imports.
An enclosing `%G.Input` lets a local function borrow the group with that
state. Borrowing an exposed member of an imported frame keeps the same
group identity, including for a quoted word such as `` `true` ``.
A local binding that shadows a member keeps its own
storage. The worker must return the borrowed slots in the declared state.
A stored function that reads an exposed word copies its value.
In a shared method, `invoke first(%G, out)?` passes the captured members
even if a local shadows one of them. A reference input can lend a
stored member back to the method for a result anchored to `self`.
In `invoke parallel sum(%G, a) | sum(%G, b)?`, if neither the caller
nor `sum` declares `%G`, each worker receives the ordinary members in field order.
The caller copies scalar reads before launch. Both workers can read
the same scalar while editing [disjoint places](../../core/tests/integration/source_forms/logical_calls/places.py).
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
Given `fn sum<T:integer>(a b:T, k:word=6) -> out:T` and a two-field
frame `Pair`, `invoke sum(%Pair, out:x)?` supplies `a` and `b`,
uses 6 for `k` and infers the type of `x` from their types.
A direct call lends the storage in `%Pair` when the worker starts.
An edit to a member during argument evaluation is visible to the worker.
[Input positions and snapshots](../../core/tests/integration/source_forms/logical_calls/places.py)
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

In an indented logical procedure, a standalone operation can separate its places by whitespace. For example, `select.eq tag mode 0 cold hot` has the same operands as `select.eq(tag, mode, 0, cold, hot)`. `select.nz tag mode hot cold` expresses the same eager selection with the nonzero arm first. The whitespace rule also applies to `invoke send header .. written ?`. A selector or byte window stays attached to its place. An explicit successor stays after the last operand. Parentheses group expression arguments and empty argument lists. Static rows apply this syntax to the authored operands before substituting their values. If the selected word turns a compact operation into a `let`, `using` or indexed `edit` declaration, its authored punctuation is retained.

In a call statement or a `try` condition without parentheses, `edit` or `move` before a place name marks that operand alone. For example, `advance edit dst count ?` means `advance(edit dst, count)?`. Keep a label attached to the mode, as in `advance dst:edit total by:n ?`. Write `if try choose move first move second n` to transfer both owners. Keep a borrow attached to its place as `&src`. Bindings named `edit` or `move` cannot change the operand count. To pass either name as a separate place before another name, use a comma, as in `invoke pair(n, edit, saved)?`. Use `take` to declare a parameter and `move` to mark its operand. [Scoped modes and ownership on both exits](../../core/tests/integration/source_forms/frame_places.py)

Binding a worker input MUST preserve the operand boundaries of a compact
operation. When a fragment defaults a worker's group qualifier to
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
call, as in `` `set`(x, 2)? `` or `` select.`nz`(x, flag, 9, 4)? ``.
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
`` `f32.from_bits`(n)? `` or `` lane.`avg`(n, 3, 8)? ``.
For a method whose spelling matches an instruction, use a quoted
selector in a statement or outcome test, as in `` select.`nz`(n)? ``.
[Qualified calls](../../core/tests/integration/source_forms/logical_calls/members.py)

In an indented procedure, each word input to a parenthesized storage
instruction accepts a word expression. For example,
`slots.move(rows, i, rows, i + 1)?` computes its destination index.
Quote a hyphenated place in backticks. An unquoted `x-y` subtracts `y`.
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
`if try slice.find_byte(at, part, u8(n)?)`, a failed conversion propagates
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

In a logical call or constructor, spaces can separate a group of names, literals and paths such as `rows[i].value`. For example, `Point(x y)` initializes two fields, `max(p.x p.y)` reads the larger one and `if try ordered(a b)` tests a call with two operands. Commas separate these groups from other arguments, as in `update(edit dst, x y, count + 1)?`. An operator keeps its expression together, so `max(x -y, 0)` compares the difference with zero. The reader uses the static row syntax after substituting values, so a template can supply an argument mode. The callee’s signature then checks the operand count. [Call examples](../../core/tests/integration/source_forms/logical_calls/arguments.py)

A bare name in a vacant formal position can introduce a local at that call. If a call in a nested block introduces a scalar, its storage begins vacant on every visit to that call, even when another arm assigns the same name. An existing place must satisfy the vacancy requirement on entry. The callee’s signature determines which exits can read the result. Its type comes from the visible frame, including explicitly substituted type arguments. When a generic result type is still undetermined, supply a place type or the type arguments. An anchored result names its caller’s actual root.

The same vacancy rule applies to fresh scalar residents inferred by
`buffer.take`, `slots.take`, `cell.take`, `compact.next` and `compact.next_back`.
In `while try buffer.take(rows, item)`, a fresh scalar `item` starts vacant
each time the condition runs. A predeclared `item` must already be vacant.
An owner taken on one visit must be settled or transferred before the next.

A fresh scoped position can come from a choice of calls. For example,
`pos := if front then start(src)? else back(src, 1)?` infers the same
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

Each `_` in a result or field list discards one eligible value without binding a name.
In `_ middle _ := triple(x)?` and `unpack row _ middle _`, the first and last
slots keep their separate types and only `middle` becomes a local.
Use `_ middle _ = triple(x)?` to write an existing `middle`.
For a child returning a pair, `_ last = await child` consumes its
observation and writes the second result to `last`.
Tuple expressions still run in order, including those at discarded positions.
In `_ middle _ := match tag` or `_ middle _ = match tag`, the first
yield establishes the discarded slots' types. Later yields supply the
same positions. An assignment selects the outer writable places before
an arm can shadow their names. A discard cannot be read and grants no
permission to forget an owner.
With a shared type, `_ n:word := tick()?` evaluates the initializer once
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

In value position, `owner.new(n)?` allocates `n` zero words.
`owner.from(a, b)?` allocates one word per argument. Arguments evaluate
left to right before allocation. Each word keeps the value read at its
argument position, even if a later argument edits the same place.
Refusal leaves the destination vacant.
Assigning `data = owner.new(2)?` while `data` holds an owner is invalid.
Both spellings keep their meaning if a module or receiver named `owner`
adds a matching procedure. Write `` owner.`from`(x)? `` or
`` owner.`new`(n)? `` to call that procedure.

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
In `if try slots.put(dst, i, make()?)`, a failure of `make` propagates
to the enclosing handler. Only refusal by the put takes the false branch.
Inside a fragment, `buffer.put(dst, Metric(page.start)?)?` looks up
`Metric` in the fragment’s scope. If `page` selects `start` from a child
record, the offer reads the same field as `value := page.start`.

`buffer.take(stack)?` removes the last item. `slots.take(table, i)?`
evaluates `i` once and removes the item at that index. The result has
the element type of the editable store. A fragment can name its private
storage, including a record field. If the buffer is empty or the slot
is vacant or out of range, the take refuses. It leaves the store and
any earlier scalar result intact. Edits made while computing the index
remain visible. An owner needs a vacant destination.
In `if try slots.put(table, i, buffer.take(stack)?)`, an empty stack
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
`compact.next(cur)?` takes the first unread item and opens a hole for
a keep. `compact.next_back(cur)?` takes the last unread item without
opening a hole. Exhaustion refuses and preserves any prior scalar.
`compact.last(cur)?` lends the last kept item, refusing if none was kept.
The source may be a cursor, a shared cursor reference or a readable
cursor field. End that loan before changing the cursor. The statement forms with
explicit destinations infer fresh place types from the source, including
on open and close. Quote the member to call a procedure with a reserved spelling.

In `if try compact.keep(cur, compact.next_back(cur)?)`, exhaustion
propagates. If there was an item but no hole, the keep takes the false
branch. The caller drops the item and the cursor retains the shorter tail.

`buffer.init<T>(cap)?` creates an empty `buffer<T>` and
`slots.init<T>(cap)?` creates `cap` vacant slots. Both evaluate the
capacity once and require a vacant destination. Refusal leaves it vacant.
A matching destination or argument type supplies `T` when omitted,
as in `using data:buffer<word> := buffer.init(src.len)?`. Passing the
result to a shared parameter lends the fresh storage for that call.
The qualified spellings are reserved in value position. Quote the
member to call an export or method, as in `` buffer.`init`<word>(n)? ``.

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

pub fn pair(n:word):Row => Row(owner.from(n, n + 1)?)

pub fn read(row:&Row, i:word):word => row.data[i]

pub fn from_slot(items:&slots<owner>, r i:word):word => items[r][i]

pub fn bump(edit row:Row, i:word)
  row.data[i] +%= 1
```

For a `span` input, `head(xs[first..last])?` and `invoke head(xs[first..last], x)?` lend the same half-open range of words. The source can be a span, a word owner or a reference to that owner. [Subspan example](../../core/tests/integration/source_forms/logical_calls/windows.py)

Write `for i in ..limit` to count from zero up to the exclusive upper bound `limit`. It expands to `for i in 0..limit`, so `for i in ..0` skips the body. A logical count loop evaluates its bounds once from left to right. In `for j in n..tick(edit n)? +% 1`, suppose `n` is 5 and `tick` increments the slot and returns its old value. The loop captures 5, evaluates the upper bound as 6, and visits index 5 once. The slot `n` holds 6 inside the loop. [Source and native result](../../core/tests/integration/source_forms/logical_calls/scalars.py)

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

On a named `view<T>` or `mutview<T>` place, `rows.stride` is the native object size of `T` in bytes, including padding. On plain `bytes` or `mutbytes`, the stride is 1. On a packed byte view, it is the width of one encoded field in bytes. In each case the stride is constant after type specialization and available before opening the view. A record field named `stride` retains its ordinary meaning. [Borrowing a whole byte region](../../core/std/primitives.md#work-with-strided-rows)

For `src:owner` or `src:&owner`, `for value in src` reads each
word in index order. A transparent alias uses the same element
type and permissions. The allocation remains in place.

For a fixed byte layout such as `for i, value in data.u24be`, the count is `data.u24be.len` and the read is `data.u24be[i]`. The index counts complete cells from zero. Write `for value in data.u24be` to leave the index private. Both forms leave a trailing partial cell unread. A declared field with the same name takes precedence over a layout. [Worked example](../../core/tests/integration/source_forms/logical_calls/traversal.py)

In `for i, cell in data.u24be over start..stop`, `i` is the absolute
cell index. The loop evaluates both bounds once. It checks each
selected cell as the loop reaches it, so a break leaves the rest
unread. The [source correspondence check](../../core/tests/integration/tooling/SurfacePrograms.lean)
follows the same bound evaluation, index and read on both exits.

An advancing field write also captures the cursor before it evaluates the value. If `pos` is 1, `write lane[edit pos] u8(tick(edit pos)?)` writes byte 1 at offset 1, then advances the saved cursor to 2. The edit inside `tick` precedes the write. [Native case](../../core/tests/integration/source_forms/logical_calls/scalars.py)

### Update places and branch on a condition

An assignment `x = expr` requires a place in scope. A named output is already in scope, even when vacant. An unknown destination is an error, including in a tuple, a chain or a call assignment.

`x := expr` binds a local in the current block. Its initializer sees the enclosing names. In a nested block, `x := tick(edit x)?` edits the outer `x` before binding the returned value to the inner `x`. To use one place across branches, declare `let x:T` in the enclosing block and assign `x` on each path that reaches a read. A fresh destination introduced by a physical call, primitive or packed read stays in its lexical block.

In a frame operation, a local can shadow another place. Tags, field
selectors, branch labels and tabulation layouts keep their written
names. In `match(c, Done, n, ->, selected, |, Missing, ->, absent)`,
only `c` and `n` name places, even if the block binds `Done` or `selected`.

A tuple assignment evaluates its right-hand sides before publishing its destinations. Chained assignment, such as `left = right = step(x)?`, evaluates its expression once. On success it copies the same value to each place from right to left. The rightmost destination supplies the type for the expression. On refusal the chain performs no writes. Edits the callee made to explicit arguments remain visible. A bound fallible call such as `first, second = pair(x)?` publishes a declared error output into the corresponding caller destination before propagating refusal. `return` and `fail` select the physical continuation. On a value return the named outputs receive the supplied values.

Append `or return` or `or fail` with the values for the chosen exit to handle refusal from one initializer, assignment, guard or match arm. An expression body can use the same clause, as in `fn safe():word => score(x:5)? or return 0`. The fallback can refer to names already in scope. On success, new bindings and any `using` cleanup remain in the enclosing block. A later refusal takes the enclosing handler. Use `then` for an inline branch such as `if ready then return step()? or return 0`. The clause starts at the first `or return` or `or fail` after any destination names. An argument named `or` and grouped declarations such as `let or fail:word` still name places. As with an explicit `fail`, `or fail` bypasses enclosing refusal handlers. Scheduled block cleanup still runs.

A comma-separated assignment can mix local names and nested record fields.
In `limits.low, limits.high = ..source`, the last field names select
`source.low` and `source.high`. A `:=` binding introduces new names.
To assign several fields of an indexed element, name the resident in an
[edit block](#edit-one-indexed-resident) and assign its fields there.

Within a multiple assignment or binding, a single expression can use
`each [a b]` to supply one operand per destination. For example,
`x y := f32.from_bits(each [a b])?` expands to
`x y := f32.from_bits(a)?, f32.from_bits(b)?`. The cells are unsigned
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
as in `any [first second].advance()? == first`. Each call uses ordinary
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
`add(p.x ..)?` still needs a space or comma before `..` when you
break the line after `p.`. The same rule applies to the result group
in `return x{(i)} y`. [Token boundary proof](../../proofs/lean/ViveProofs/Parser/Cursor.lean)

In a logical procedure, simple result names can form
a space-separated group, as in its header. `first second = pair(x)?`
writes both results. `first second := pair(x 3)?`
binds two block-local results from two inputs. Commas also separate names
and arguments.
An assignment or binding can use the same positional cells as a call
on its right side. `first second = second first` swaps two values.
Existing destinations keep their types. Copying a record and replacing
its previous value require `copy` and `forget`, respectively.
The same groups work in explicit returns on either exit, as in
`return 1 row.low row.high` and `fail start stop, length - start`.
If the first destination is a statement keyword, use commas throughout
its list, as in `read, write = flags(x)?`.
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

An integer input or call result can widen to a [containing integer
type](#fixed-integers-and-ranges) of the same signedness. To narrow a `word` to a `u32`, use
`x y:u32 := u32(n)?` or `x y:u32 := u32(read(n)?)?`. The initializer
checks the conversion once. On refusal neither local is initialized.
[Typed call example](../../core/tests/integration/source_forms/logical_calls/declarations.py)

In `invoke` and the trailing arguments of `edit.call`, `split.call`
and `ranges.call`, a read-only or `val` integer can widen at its
declared position. When those inputs alone determine a generic
integer parameter, they select a supplied type by the same rules as an
expression call. A vacant result uses the specialization selected
after widening. In a complete call or storage handler, typed places
and type arguments carried by aliases constrain a read-only literal
before it defaults to `word` or `i64`. The literal must fit the
selected type. A decimal literal rounds once to the selected floating
precision and defaults to `f64` if none is supplied. [Width examples](../../core/tests/integration/source_forms/logical_calls/scalars.py)
A named frame occupies one position. Edits and
transfers keep the caller's place and type.
[Grouped example](../../core/tests/integration/source_forms/frame_places/inputs.py)

In a logical procedure, `a b := p(x)?` binds both results in the
current lexical scope. In `a b := u16(x), u32(y)`, the expressions
supply the types. They evaluate from left to right with the enclosing
names still in scope. Each result gets a fresh place, subject to the
usual rules for moves, loans and cleanup. Duplicate names in the
same block are an error. [Example](../SYNTAX.md#read-both-exits-of-a-procedure)

A tuple update publishes its operands together. In
`a b = a, bump(edit a)?`, the first operand copies the old value of
`a` before the call, even when `a` is a record.
For example, `a b = move b, move a` exchanges two owners without
copying either one. Each move vacates its source as it is evaluated.
An `if … then … else …` expression selects one operand. In
`x y = if test then a else b, c`, the second operand is always `c`.
To select all the operands together, use `x y = match test` with
`true` and `false` arms.

A returned tuple reads scalar operands in order and stages their values before publication. Suppose `pos` is 5 and `bump(edit pos)` returns its old value, then increments it. `return pos, bump(edit pos)?, pos` returns `(5, 5, 6)`, including when the first result is named `pos`. A private temporary holding a scalar call result is vacated when its value has been published, so the result place can be used again in the next loop iteration. [Tuple and nested-call cases](../../core/tests/integration/source_forms/logical_calls/results.py)

An individual loan opens in its destination slot. A partition that requires several grants publishes all its results together after the last cut. If a later operand of the same return propagates refusal, cleanup drops the earlier grants in reverse order, except those kept by the failure exit. An explicit recovery handler controls its own cleanup. Returning a result already in its named slot keeps the existing grant. For example, `return src[..cut], src[cut..]` lends two windows of `src` on success and leaves both result slots vacant on implicit refusal. [Borrowed results](#vc-005)

In a logical expression, `if test then a else b` evaluates the test once and evaluates only the selected arm. It may appear inside arithmetic, another condition or a call argument. A computed operand takes its usual propagation edge on refusal. Parentheses make the extent of the else arm explicit in larger expressions. Short-circuit guards, indented matches, word ranges and borrowed byte iteration use the same Core control flow. A default match case is written `_ =>`.

A record, variant or fixed array input gives both arms their expected type.
With an input `extra:Maybe<u8>`, `read_tag(if ready then .Some(7) else .Empty())?`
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
  Write `[(k - 2)]` for the single member 0.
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

A selector can be a call, as in `match choose(edit count, key)?`. The declared result type determines the patterns. The call runs once and refusal skips every arm. [Variant selector](../../core/tests/integration/source_forms/logical_calls/results.py)

In a statement match, a complete statement after `=>` has the same meaning as that statement on an indented line. This includes space-separated operands, as in `Left(item) => unpack item n`. For example, `Tag => save(edit item)?` propagates refusal and continues after the match on success. Write `Tag => return save(edit item)?` to exit on success. [Arm layout](../../proofs/lean/ViveProofs/Parser/Layout/Rendering.lean)

<a id="match-values"></a>

A **value match** supplies a new local (`x := match tag`), a typed local (`x:T := match tag`), an existing place (`x = match tag`, `rows[i].rate = match tag`) or an exit (`return match tag`, `fail match tag`). Its selector and matching rules are the same as for a statement. An indexed assignment evaluates its coordinates once, before the selector. If an arm yields, the store updates the selected place, retaining changes the arm made to other fields. A transfer out of the match skips that store. An integer or byte match must end with `_`. A Boolean match covers `true` and `false`, with `_` allowed for the remainder. Cover every variant case or call exit.

Use `a b := match tag` to bind two results or `a b = match tag` to
update two known places. Each yielding arm supplies both values in order
or forwards a single call with both results. For example, an arm can
end in `yield move item, count`. A shared annotation in `a b:T := match tag`
selects one value of type `T` and copies it to `b`, just like an
ordinary [grouped initializer](#update-places-and-branch-on-a-condition).

A value after `=>` supplies the arm's result. In an indented arm, use `yield value` to supply it or `yield match ...` to select it in a nested match. Each path must yield or transfer control. `yield fail` follows the enclosing refusal handler. Write `if done yield value` or `if stopped yield fail` for a conditional exit from the arm. `return` and `fail` take the function's own exits. The destination is resolved outside the match. A new name becomes visible after the match and takes its type from the annotation or the first yielded value. Every yielding path must satisfy the same destination type and custody obligations. [Example](../SYNTAX.md#get-a-value-from-a-match)

A guard can test several predicates in order, as in `guard start <= end, end <= src.len else short`. The first false predicate takes the named refusal edge. Effects from earlier predicates remain observable. A failure while evaluating a predicate follows its own continuation. For example, `2 | 5 | 6 => return 1` selects one result for three color-space identifiers, and `"Blob" | "Boolean" => return 1` classifies either type name. The subject is evaluated once, the first matching arm runs once, and the default occupies its own arm.

Conditions in `if`, `while`, `until`, `where` and `guard` require `bool`, as do operands of `!`, `&&` and `||`. A shared `&bool` supplies its value when the operand is evaluated. A scalar receiver reads an explicit loan expression at the same point as a named loan, [before any later operand edits its origin](../../core/tests/integration/source_forms/logical_calls/native_values.py). Write `n != 0` or `n == 0` to test an integer. Each reached operand is evaluated once. A predicate or a choice between two Booleans infers `bool` in an untyped local. A structural integer that admits 0 and 1 can receive a Boolean as 0 for false or 1 for true. This applies to predicates, places and a call’s sole fresh result on success. To use a Boolean in a nominal integer domain, write a conversion such as `Code(ready)` or `Code(x > 0)`. `if !ready()?` negates the returned Boolean and propagates refusal. `if !try ready()` tests for refusal.

`guard i < limit` takes the procedure’s refusal exit when the test fails. `guard i < limit else exhausted` sends failure to a local label. `guard i < limit -> inside, exhausted` names both successors. Checked assignment publishes its destination after the right-hand side succeeds, including when the destination occurs in the expression.

### Select word arithmetic and floating precision

In call position, `word`, `u8`, `i8`, `u16`, `i16`, `u32`, `i32`,
`u64`, `i64`, `f32` and `f64` denote built-in conversions. An unqualified
function or closure cannot use one of these names. A qualified function
keeps its full name. A parameter or result named `word` is legal, and
`word(word)` converts its value. Names are case-sensitive.

Declare the default type for unannotated places with `places: Type`.
A declaration family or `static for` loop can supply the directive.
Brace the parameter before the colon.
When `setting` stands for `places`, write `{setting}: Lane` to give
unannotated places type `Lane` or `{setting} x:Lane` to give `x` that type.
When it stands for `signature`, use `{setting}: x:Lane` for the named role.
Use `arithmetic mode` to select the arithmetic policy independently.

Parentheses in a `family` or `fragment` header and in the arguments to
`instantiate` or `expand` allow line breaks. The indented definition starts after
the closing parenthesis. Within a template or namespace, a continuation
inside parentheses can start at any column. Its first word remains an operand
even if it spells a file directive. A leading `|` in the group is the
bitwise operator and the following names retain their bindings.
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

The statements `place++` and `place--` apply the compound assignment
`place += 1` and `place -= 1`, respectively. The two signs are adjacent.
Each statement evaluates the place once and uses the current arithmetic mode.

A call assignment such as `slots[i] .= advance(step)?` saves the indices and supplies the selected value as the first argument of the direct call. It assigns the result back to that place on success. Edits made while evaluating later arguments survive a refusal. [Source locations for saved indices and operands](../../proofs/lean/ViveProofs/Parser/Layout/Updates.lean)

A header can pin the body to `[checked]`, `[wrapping]` or `[trap]` immediately after its name, type parameters and optional `cold`. For example, `pub fn next [wrapping] (n:word):word => n + 1` returns zero for the largest word. The override applies to that procedure, including its lexical closures, and leaves subsequent procedures alone. It has no ABI effect. The [batch editor](../EDITING.md) preserves the resolved mode when moving a procedure between files.

`arithmetic trap` and `[trap]` use the same integer widths and checks as checked arithmetic. Overflow, a zero divisor, an invalid shift or a failed integer conversion causes a [Core fault](../../core/spec/SPEC.md#vc-001). Explicit wrapping operators still wrap. The policy applies to the operation after its operands are evaluated. Calls use their own policies. Bounds checks, guards and ordinary callee refusals still follow the enclosing refusal handler. A fault bypasses that handler and unwinds the call stack. Earlier writes to borrowed storage remain visible.

A logical frame can use `+`, `-`, `*`, `/` and unary `-` on places declared `f32` or `f64`. Both binary operands have the same precision. Each operation evaluates at that precision, including intermediate results. Write `sqrt(x)` for the square root and `fma(a, b, c)` to compute the exact product of `a` and `b` plus `c` with one rounding. Each argument is evaluated once from left to right. The inputs and result have one floating precision. Decimal operands take that precision, or default to `f64` if no operand or receiving place specifies it. Assignment between floating places copies the bit pattern, including the sign of zero. The `.bits` property on a floating place returns its representation as a word. For an unsigned word, the numeric constructor invokes the conversion for its lexical arithmetic policy. A floating value may be returned directly, including from a single-expression body. A tuple assigned to declared floating places snapshots its right-hand operands before publishing.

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
same type. Inference preserves evaluation order.

`T.from_bits(raw)?` imports an exact encoding. At binary32 it refuses
a word with nonzero upper bits. `T(x)` converts an integer or float
to the selected precision. Under strict arithmetic, the type of `x`
can itself be a parameter with bound `integer` or `float`. An integer
rounds once, even in a nominal interval without a bit width.
A float of the same precision keeps its bits.

In a logical function, an explicit integer conversion `I(x)?` accepts
a float. It truncates a finite value toward zero and checks the resulting
integer against the bounds of `I`. This includes named domains and
specializations of `I:integer` and `F:float`. Both zeros and magnitudes
below one become zero, which must also fit. NaNs, infinities and
out-of-range results refuse. Under `[trap]` a failed conversion faults.
The operand is evaluated once. The conversion reads its encoding and
neither uses the host rounding mode nor changes floating exception flags.
It requires an explicit integer constructor even in a checked aggregate.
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
An extremum evaluates both operands once, in source order.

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
both `id(0.1)? + x` and `fma(id(0.1)?, x, 1)` round the literal
directly to binary32. In `id(id(0.1)? * 2)? + x`, the nested
argument and its product also use binary32. An explicit argument for the result’s type
parameter fixes the call’s precision. A typed input also fixes it when
the input and result share that parameter. [Inferred precision](../../core/tests/integration/ieee_bits/literals.py)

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
To call `adjust(x)?`, the sibling must import `row.vive` directly
or transitively. The two headers must originate in the named files.
An ordinary local or public binding takes precedence. If the lookup
needs a grant and two imported helpers grant the same name, the
call is ambiguous.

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
integer or an integer-valued built-in scalar member as its default.
The value must fit the resolved type of every field in
the group, following the rule for an input default. A generic declaration
must resolve every defaulted field to a known integer domain at the
declaration. Given `type Narrow<T> = i8`, `delta:Narrow<T> = -1` has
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

The labels after `paired` and the field after `anchored Type via` identify
the same fields with or without backticks. For example,
``paired `left` right`` retains the origins in that order. Backticks
around a `dispose via` worker preserve its defining scope. The symbols
after `allocator c` and `dispose c` may be quoted and must still be valid
C names. Quoting grants no authority to call a provider.

A place record can share an explicit type across consecutive fields. In `record Address repr C base count next:word tag:u8`, the first three fields are words in the order written. The same form works in resource declarations. It uses no place defaults and preserves constructor arguments and native layout. Leading `read` and `order` markers apply to every field in that group. A readable field of an imported private type is also readable through an indexed element. Such a projection preserves the declared type arguments and grants no right to write, construct or unpack the record. After the first bare field name, a marker or layout keyword such as `read` or `paired` names another field in the group. Quote a marker at the start of a group or `derive` anywhere in a group to use it as a field name. For example, ``record Flags read `read` `derive` end:word`` declares three readable word fields. A selection such as ``flags(`derive` end):Flags`` uses the same field names. A field named `else` can be read as `page.else` or borrowed as `&page.else`, including within a longer path. [Core field names and grouping](../../core/spec/SPEC.md#records-and-recursive-storage)

In a record, resource or variant case, `..Fields:u8` declares a group of byte fields at that position. Name an earlier or imported static table or code family and supply the type. The labels come from the first table column or the family’s member names, in declaration order. The collection must be unambiguous and each label must be a valid field name. A template selects a literal name from its defining file or its own generated siblings. In `..{Keys}:u8` an argument for `Keys` selects the collection where the argument was supplied. Ordinary field markers, scope and uniqueness rules apply. Reordering the labels changes both the positional constructor and the native layout. [Pixel encoder](../../core/examples/byte_pixels.vive)

A typed child in a place record may name projections of its direct fields. Parenthesized field selections and `derive zero(...)` entries can span lines. The next field or declaration starts after the group closes. In `record Page repr C bounds(start limit):Span tag:u8 derive copy forget`, `page.limit` and `page.bounds.limit` identify the same storage. Write `bounds(*):Span` to select the direct fields of `Span` readable where `Page` is declared. A newly readable field can conflict with another name on `Page`. Renaming an unreadable field leaves the selection unchanged. Each caller still needs permission for the full path. Use an explicit list when the parent should expose a fixed set of names. The named child must resolve to a product that declares each listed field. The selected names must be unique across the parent's stored fields and selections, including unused selections. Reads, edits and escaping loans use the full path, including through an indexed parent. Constructing or enumerating a `Page` uses the stored fields `bounds` and `tag` in declaration order. When a call or constructor takes `..page` as its source, a target input named `limit` selects `page.bounds.limit`. A constructible public parent exports these selections. An opaque parent's `read bounds` grants access to `page.bounds` without exporting the short name `page.limit`. Its clients can use `page.bounds.limit` or forward `..page.bounds` when `limit` is readable. Moving `limit` to another child redirects existing reads, writes and loans even if the stored fields and native layout stay the same. A compatible revision must preserve the child each public selection names. [Pinning `Page.type`](../../core/design/packages.md#pin-a-public-promise) checks that mapping. [Package case](../../core/tests/integration/packages/import_types.py) · [Executable cases](../../core/tests/integration/source_forms/logical_calls/members.py)

A borrow can be bound or returned as a value. In `needle := &key`, the frontend infers the reference type from the local place. In `return &visit.key`, the declared result supplies the reference type and the Core checker verifies its loan origin. A field read such as `tag := bucket.hash` reads the scalar value. A writable field can receive that value directly. For example, `p.serial = other.serial` reads through `other:&Packet` and updates `edit p:Packet`. To assign a borrow such as `dst.loan = &src.value` to an anchored record, the source must satisfy the field’s declared origin. Field visibility and the right to duplicate the value come from the record declaration. An explicit local reference type can supply the field type when the declaration lives in an imported module. A private record anchored to an immutable view can own several positions on that exact view alongside ordinary stored state. The checker validates each field’s origin on both construction and destructuring.

Given `opaque record Row anchored bytes at:word data:bytes`, a function
with inputs `src:bytes, row:Row@src` can read `row.data.u16be[@row.at]`.
The offset is in bytes within the stored window. The window keeps its
original backing even if the record is nested inside another position.
See [positions tied to views](../../core/spec/SPEC.md#positions-tied-to-one-or-two-views).

When a destination has scalar type `T` and the source has type
`&T`, an assignment copies the value of the referent and retains
the reference. A bare shared scalar name supplies this value type to
a new local, a tuple element, the first yield of a value match or
an inferred private result. With `src:&i16`, `saved := src` copies
an `i16` and `r := &src` lends the place. A scalar read preserves
the referent’s written type arguments for later generic calls.
An integer local, logical result or read-only argument
can widen the copied value when its domain contains every value of `T`.
A bare generic read or `val` parameter infers the scalar type from
`src:&T`. With `n:&u8` and `fn sum<I:integer>(a b:I):I => a +% b`,
`sum(n, 1)?` uses `u8` and `sum(n, u16(1))?` uses `u16`.
Writing `&n` passes a reference. [Read before a later edit](../../core/tests/integration/source_forms/logical_calls/scalars.py)
A call that returns a fresh shared scalar reference can supply
its referent in these positions, including a scalar destination,
generic field or array element. With `fn hold<T>(x:&T):&T@x => &x`
and `v:u8`, `sum(hold(&v)?, 1)?` wraps in `u8` before widening
to a `word` result. Use `sum<word>(hold(&v)?, 1)?` to add in `word`.
With shared inputs `x y:&u8`, `sum(if flag then x else y, 1)?`
adds in `u8`. It also adds in `u8` when the arms call `hold(x)?`
and `hold(y)?`. Only the selected arm is evaluated.
A reference destination receives the loan. For example,
`r := if flag then hold(x)? else hold(y)?` keeps the selected loan.
Core checks its possible lenders when the loan escapes.
With local words `x` and `y`,
`r := if flag then hold(&x)? else hold(&y)?` also keeps a reference.
Only the reached arm runs. An explicit `&` operand or borrowed method
receiver opens the loan there, including any bounds check, unless it
shares the selection of an indexed resident for editing. A bare scalar
argument lends its evaluated value at call entry. If a later argument
edits that scalar, the call uses its saved value. A bare record or
array name passed to a shared reference input lends its storage at
call entry. An edit by a later argument is visible to the callee.
After the last use of a returned loan and its descendants, the caller
can edit the lender and bind a new loan to the same local name.
If several inputs borrow the same array name, including a shared
reference and a slice, each borrows the original array. A bare array
field passed to a shared reference input lends its evaluated value.
Use `&row.items` to borrow the field itself. A repeated shared
reference or slice can reborrow at entry too.
The arms share temporary input slots of matching storage types.
For example, one callee may take a word reference and then a record
reference, and the other may take the same types in reverse order.
Each call still evaluates its arguments in the written order. A shared
argument can itself be a choice, such as
`r := hold(if flag then hold(&x)? else &y)?`. Each call infers its
type arguments from its own operands. The possible lenders of `r`
come from the caller's arguments even when the two callees name
their inputs differently.
A nested call such as `hold(hold(&x)?)?` retains the loan it passes
to the outer call. A shorter arm can lend its result through any
remaining slots of the same storage type. For example, if `larger(a b:&word):&word@a|b`
returns a loan of either input, `r := if flag then &x else larger(&x,&y)?`
retains both possible lenders through the last read of `r`.
An `integer` or `float` bound supplies `forget` for that type parameter,
including its uses in arrays and products that derive `forget`.
For example, given `fn advance<T:integer>(x:T):T => x +% 1` and
`x y:T`, the choice `r := if flag then &x else hold(advance(y)?)?`
keeps the computed number alive through the last read of `r`.
When the chosen reference borrows fresh owned values, their storage
types must match in acquisition order across the arms. Only the
selected arm acquires them. Cleanup releases them in reverse order.
[Selected local and indexed loans](../../core/tests/integration/source_forms/logical_calls/scalars.py)
An explicit conversion such as `u8(src)?` checks the copied value.
Built-in numeric names are reserved on functions, closures and physical
procedures. A place can still use such a name. In `u8(u8)?` the argument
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
For a call returning `&i16`, `r := get(&box)?` binds the reference.
`x:i32 := get(&box)?` copies and widens the integer. An assignment
to a record field uses the field's declared type.
[Native and source checks](../../core/tests/integration/source_forms/logical_calls/arguments.py)

If `key` is already a shared `&T`, `&key` reborrows the same
`T`. The new reference retains `key` as its immediate parent.
It neither copies `T` nor takes ownership of the original reference.
A branch can assign `&left` or `&right` to a common reference
while both parents stay live.

A public alias can refer to a record declared in a transitively imported file. Field lookup follows the alias to the defining record in the caller’s import closure. The package loader uses the same scope when replaying the retained declaration. [Import cases](../../core/tests/integration/packages/interop_codes.py)

A typed view supports nested paths such as `rows[i].entries[j].stamp`. On a read, each enclosing element is read before the next index. If an inner index can edit that element, the selected value comes from its earlier snapshot. On a write such as `rows[i].entries[j].stamp = next`, evaluate every destination index once from left to right, then evaluate the right-hand side. The compiler checks the current row and writes only the selected endpoint. If the right-hand side names a slot of the endpoint’s type, including through a type alias, the store reads its representation and leaves the slot live. This write does not require `copy`. Each index must be in bounds and the complete row must have a valid representation, including its sibling fields. A failed operand or check skips the store. Earlier operand effects remain visible. Allowing the same index on both sides preserves the result of the earlier read. [Projection examples](../../core/tests/integration/object_views/README.md) · [Core rules](../../core/spec/SPEC.md#vc-007)

Import `view_sort_unstable` from `std.view_sort` and call `view_sort_unstable(rows)?` to order a borrowed `mutview<T>` by its declared comparison. Swaps exchange whole values in place. A refusal can occur after earlier swaps. [Storage rules](../../core/spec/SPEC.md#vc-007) · [Example](../../core/tests/integration/object_views/access.vive)

An inline array supports `batch.entries[i].row.on = batch.entries[j].row.on`. The destination index precedes the right-hand side. The checked update reads and copies the element, releases its read loan, edits the field and exchanges the value with the resident. Copy and forget permissions are required. `batch.entries[i] = item` leaves a copyable local live. `batch.entries[i] = move item` transfers it. [Indexed array cases](../../core/tests/integration/object_views/README.md)

A logical buffer element supports the same field paths through a checked callback. In `groups[index].samples[i] = mark_group(edit groups, edit index)?` the two indices are evaluated before the call. The editor opens the current resident at the saved index, checks the inner index and writes the selected sample. Other changes the call made to the group persist. On a read, evaluating an inner index that edits the group uses a snapshot of the enclosing array. A stored buffer field can be reached through its owning record. [Buffer examples](../../core/tests/integration/objects/storage.vive) · [Callback rules](../../core/spec/SPEC.md#vc-004)

An inner index that edits only separate scalar places can read the
original storage, including a noncopyable resident. In
`rows[pos][step(edit pos)?]`, the first lookup selects a row before
`step` can change `pos`. If that lookup refuses, `step` does not run.
If the second lookup refuses, the edit to `pos` remains. The same
rule covers a packed read from an array of octets. An exclusive view
allows writes to the storage it borrows, even when the procedure keeps
the view itself unchanged. When a later operand could change the
selected value, a snapshot requires copy permission.

A call can edit one resident per store. For example, `insert(edit store[i].values, edit store[i].edits, item)?` selects two fields of one resident. `pair(edit a[i].left, edit b[j].right)?` selects a field from each of two stores. Arguments evaluate from left to right. The first selection of each store captures its index. An omitted endpoint reads the length from that same resident. A tested call checks the captured store and index before entry. An inner binding that shadows a name used by a place alias does not change either selection. A single selection may compute the index. Repeated selections of that store MUST use the same index name or equal integer literals. The ordinary rules for conflicting accesses still apply.

A caller can lend a window alongside the indexed edit. In
`set_hi(dst[..n], edit rows[j].values)?`, `dst` names storage in the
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
to the child. A call such as `append(edit row.values, &row.count)?`
selects the row once and lends its disjoint mutable and shared fields.
[Child-place example](../../core/tests/integration/source_forms/logical_calls/windows.py)

Selected operands can include windows of the same element. In
`mark(rows[i][..cut], edit rows[i][cut..], step(edit i)?)?`
the read and the edit refer to one row, selected before `step`.
The same rule applies to cuts of an array field in a fixed array,
buffer, slot store or mutable view.
For example, `stamp(rows[i].data[..a], step(edit i)?, edit rows[i].data[a..b], rows[i].data[b..])?`
selects `rows[i].data` once before `step`. Each written bound is
evaluated in argument order. A scalar read
preceding an edit observes the earlier value, including in `invoke`. The shared
and edited windows MUST be disjoint. Both exits recover the row
at its captured index. See the [indexed call tests](../../core/tests/integration/source_forms/logical_calls/windows.py).

A path may select several residents, as in `swap(edit books[i].pages[j].image next)?`.
With `books:mutview<Book>`, a tested edit checks both indices before
entering the callee. A bad index follows the caller's failure path.
Vive captures the coordinates from the outside in. Arguments sharing
`books[i]` select that book once. This also applies to windows of disjoint
fields on a typed view when a window under that book is edited. In
`stamp(books[i].cover[..], next(edit i)?, edit books[i].pages[j].data[..])?`,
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
with one coordinate selects a resident for an `edit` input. It can name
a field of that resident. For example, `if try invoke insert(store[i].values,
store[i].edits, item, count)` binds the output `count` on success.
A chain of subscripts follows the same selection rules. An optional
`edit` or `move` marker on a frame argument MUST agree with the
receiving formal. `take` also denotes a move in this position.
For an unmarked physical scalar input in `proc bump(cell:word,out?:word)`,
`invoke bump(rows[i],dst)?` reads the indexed value. To write back through
that input, use the [result call](../../core/tests/integration/source_forms/logical_calls/places.py)
`dst = bump(edit rows[i])?`.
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
rows[i].data.u16be[b..], edit rows[i].n, mode)?` counts two-byte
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

- `paint(rows[i].a, bump(edit i)?, edit rows[i].b)?` reads `a`
  immediately, so a bad index skips `bump`. The edit uses the new `i`.
- `paint(&rows[i].a, bump(edit i)?, edit rows[i].b)?` selects one
  row for both fields. It runs `bump` before checking the saved index.
  The receiver in `rows[i].a.paint(bump(edit i)?, edit rows[i].b)?`
  shares that selection too.

The [same distinction](../../core/tests/integration/source_forms/logical_calls/places.py)
between a scalar value and an explicit loan applies in `invoke`.
Reading a bound can require access to the row sooner. For example, in
`if try invoke paint(edit rows[i].data.u16be[..], bump(edit i)?, edit rows[i].score, out)`
the omitted endpoint reads the length of the selected field. An invalid
`i` skips `bump`. With `[0,2]`, both coordinates are literals, so
`bump` runs before the caller checks the saved index. In both cases
a bad row takes the caller's failure path. The
[window example](../../core/tests/integration/source_forms/logical_calls/windows.py)
also shows the edits retained on an entered refusal.

A `cell<T>` has a single resident. `&box[0]` lends it and
`visit(edit box[0])?` edits it. An index other than zero refuses.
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

For an expected `Report`, a bare `Value(n)?` can construct its
`Value` case. If a procedure or closure named `Value` is also
visible at the call site, the compiler MUST diagnose the bare call
as ambiguous. Use `.Value(n)` for the case or `` `Value`(n)? ``
to call the lexical declaration. The leading dot MUST select only
a case of the expected variant. It requires a destination or another
source of the expected type and can select a case that shares the
name of a built-in operation. For a bare name in a fragment or its
default, check for a procedure in the definition’s scope. For a
name supplied by the caller, check in the caller’s scope.
[Variant arguments and branches](../../core/tests/integration/source_forms/logical_calls/constructors.py)
Each payload has its own expected type. For example, in
`fn wrapped(n:N):Result<N,E> => Result.Ok(Ok(n)?)` the outer `Result.Ok` constructs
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
A matching destination supplies any required borrow origin. When the qualifier names the
destination's alias, the written type arguments also supply parameters
that the alias body omits. Callable names and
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
widening, as in a generic call. With `x:u8`, `Pair(x, u16(1))?` infers
`Pair<u16>`. Use `Pair<u8>(x, u16(n))?` to check that `n` also fits in
a byte. For other parameters, declared places supply structural type
information first. Computed fields supply the remaining types.
A bare generic field or inferred array element can read a shared
scalar. With `src:&u8`, `Pair(src, u16(1))?` infers `Pair<u16>`
and `[src, u16(1)]` infers `u16[2]`. Each read happens in operand
order, so a later edit cannot change an earlier field.
A `.(...)` or `.(...)?` field uses the resulting type.
Numeric literals and bracket lists of literals take that type or
supply their ordinary types if the parameter is still unknown. `Pair(7, 8)`
infers `Pair<word>`, and `Pair(7, u16(8))` infers `Pair<u16>`.
Bindings at each step must agree. If a parameter is absent
from all fields or the types conflict, supply the full type list or
declare the destination type. Inference evaluates no field. The
resulting field types determine the conversions.

An inferred element or bare parameter field keeps the selected type's
written arguments. A projected field or element of an aggregate alias
keeps the arguments in its declaration. For example, with
`type Mark<I> = u8` and `type Row<I> = Box<Mark<I>>`, the value field
of a `Row<u16>` keeps `Mark<u16>` even though it stores a byte. A call
matching `x:Mark<I>` can infer `I` from that argument. When this fixes
an integer result, surrounding literal arithmetic uses that width before
a wider destination receives the completed value.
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
`pick([3 5])?` with a `u16[]` parameter both lend a `u16[2]`.
In `pick(if flag then [3 5] else [7 9])?`, the parameter supplies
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
move. `[v0, v1, ...]?` and `.(...)?` check integer conversions. The constructor packs its result
after all operands succeed. Refusal skips later operands and preserves
earlier edits. Use `..0` as the initializer of the whole array to fill
it with typed zeros. For a type parameter `T:float`, `..0` supplies
positive zero at the caller’s precision. With `T:integer`, the caller’s
domain must admit zero. Both rules apply to fields inside a product.
[Generic array initializer](../../core/tests/integration/source_forms/logical_calls/constructors.py)

Append `?` to a record or variant constructor to check integer conversions.
For example, `Sample(..)?` and `.(..)?` initialize records. Given
`variant Token = End | Letter byte:u8` and a destination of type `Token`,
`Letter(n)?` converts `n` to `u8`.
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

Append `?` to use the checked integer conversions of record construction
for each field. Given `value:u8` and `next last:u16`,
`set row(value: x, next: row.value +% 1, last)?` first checks and writes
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
refill it, the new value has that place's priority. Taken fields still live in
other slots follow their own registrations or Core's reverse slot order.
Enclosing records close from innermost to outermost and require live fields.
The usual visibility rules apply to both taking an arm apart and
putting it back. [Example](../SYNTAX.md#edit-an-arm-of-a-nested-variant)

A block can direct propagated failures to a shared local handler with `on fail goto label`. The handler observes the current values and previously published writes. An inner scope unwinds records opened after the handler was installed. An explicit refusal edge still chooses its own label. `with move` opens the same fields for a consuming operation and reconstructs the original record on refusal. Core verifies each field’s liveness, type and borrow authority.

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
  using first := claim(page)?
  on fail return first.page
  using second := claim(page)?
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
  push(edit rows, from_slice(src)?)?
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
pub fn inspect(n:word):word => first(owner.from(n)?)?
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
result. If only one arm retains a new owner, bind the owner before
the choice or finish the read in that arm.

A scoped result can name the shared view created for a value or list.
A shared scalar input supplies the type for a literal or predicate.
A typed peer or result can supply the precision for a generic input.
For example, with `fn sample<T:float>(pick:&bool, x:&T, y:T):T`,
`value:f32 := sample(!flag,16777217.0,0.0)?` lends a Boolean and
the binary32 value 16777216. For integers,
`read(511)?` supplies a `u16` to `fn read(x:&u16)`. The caller
stores the value before taking the reference. If you pass a bare scalar
and a later input edits it, the implicit reference lends its earlier value.
A typed argument can also supply the width through a parameter. With
`fn shared<T:integer>(a:&T, b:T):word => word(a +% b)`, `shared(2, u8(255))?`
lends a `u8` and returns 1.
The [`marked_code` caller](../../core/tests/integration/place_values/values.vive)
unpacks a paired result anchored to a field snapshot and a list.
To pass a directly anchored position with its view to another call, bind
`view := &item` or `view:word[] := [n]` and use `view` in both calls.
A second `&item` is a different descriptor.

### Release owners on refusal

A direct call can inherit the absence of refusal through local helpers
that use `?`, including calls to a dependency whose checked interface
excludes refusal. The checker can then admit a live output across the
call. This requires a fixed implementation and a complete set of operands.
A checked window can still refuse before entry. See the
[Core rule](../../core/spec/SPEC.md#vc-003) and [example](../../core/tests/integration/source_forms/propagate.vive).

<a id="framed-refusal-cleanup"></a>
In a logical procedure, `on fail` installs a handler for subsequent
propagated refusals in the current lexical scope. Its body can be a
statement or an indented block. Install each handler after acquiring the
owner it releases. For example, [the mutex constructor](../../core/std/native/mutex.vive)
uses `on fail mutex_free(handle)?` to release a new handle if initialization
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
In a declaration family or `static for` loop, a bound name can supply
a keyword or part of one. Catalog headings and schemas support
`pub`, `static`, `codes`, `table`, `c`, `lookup`, `by` and `columns`.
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

Backticks in a code family header protect its name from substitution,
as in ``static codes `Labels` ``. They do not become part of the name.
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
For a projected row from a fragment, the location is the expansion site.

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

When a public template selects the family or a member in a membership
test, its review MUST include the selected member values. A selected
`Color_{kind}::*` includes every member of each selected family.
Apply the same rule to a membership test in a reviewed argument or
default. A separate, wholly literal test inside a private body stays private.

See the [procedure](../SYNTAX.md#choose-a-code-family-for-one-procedure)
and [file](../SYNTAX.md#share-code-names-across-procedures) examples.

In a word match, `match tag as Color` resolves bare arm labels such
as `Red | Blue` in that family. An unknown member is an error. Numeric
literals, qualified codes and the final `_` retain their meaning. The
subject and arm bodies use their enclosing scopes. Each nested match
chooses its own scope. The subject can still hold any word.

`maskof(Color, Red, Blue)` is a word literal with the bits at those
assigned code values set. With just the family name, `maskof(Color)`
includes every member. In `maskof(Color, Red, Blue: enabled)`, the
`Red` bit is set unconditionally. The `Blue` bit is set if `enabled`
is true. Member names resolve in the selected family. The expression
after each colon uses the ordinary value scope.

Template review follows the membership rule above. For the selected
members it MUST record their one-bit masks, including conditional
members. When a mask determines which rows a `static codes` declaration
emits, the review MUST include its bits even if all member names are
literal. If an input supplies both the family and the member, both
names use the same binding. If a helper receives a qualified member
and selects its mask in a static word, column or guard, the review
MUST include the bit from the module that supplied the member.

In a logical body, a code member's `.mask` projection is its one-bit word mask.
For example,
`Color::Blue.mask` is `maskof(Color, Blue)`. The code is checked against the same 64-bit bound
before expansion. `Color::Blue` still denotes the assigned code, including
when it indexes a column named `mask` as in `Color::mask[Color::Blue]`.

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

A visible variant also supplies a code family. For `variant Answer = Empty | Data value:word`,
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
Backticks also protect catalog paths in `static for`, including paths
selected from a list. Quote the root to keep its literal name when a
parameter or row has the same spelling. In `root.{field}`, the enclosing
scope supplies the namespace and catalog. A selected catalog retains
its name and scope in length, member, `nameof` and `maskof` queries.
A quoted root retains the declaration’s scope even when the caller
supplies the same name. A static `nameof` accepts a qualified path from a row.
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
A single count accepts the same integer spellings as an expression.
For example, `u8[0x10]` and `u8[1_6]` each hold 16 octets.
`u32[Color::*.len*Answer::*.len]` has six elements and
`u32[Color::Blue]` has two. Parentheses let an array count span
lines in an alias, field or case. In a type, `Color::*.len` denotes
the family size. Fixed counts apply to every local function parameter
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

A `static table` names literal rows for reuse in `static for`, `static expand` and `static codes`. An indented line starts one or more comma-separated rows. A row consists of space-separated cells or a parenthesized tuple. The tuple may span lines at any indentation. The first row establishes the width, and each selector binds that many fields. Use `_` for a field you want to skip. The compiler keeps repeated rows in source order and resolves symbols in the generated declarations or statements.

A literal or generated table follows the naming rules for templates.
Quote a hyphenated name wherever you declare, import or select it.
The quotes preserve its spelling. `Rows` and `` `Rows` `` name the same table.
If a template input would replace a keyword of the declaration, bind
and use an explicit hole such as `{table}`.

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

In named tables and literal lists, a cell can be a single `infix-op`. Separate it from neighboring cells. For example, `+% 1` supplies two cells and `+%1` is invalid. A loop that binds `op` can use either `10 op 2 * 3` or `10 {op} 2 * 3`. If the binder is `{op}`, the expression must use braces. After substitution the operator has its usual precedence, so either spelling with `+` gives 16. In an array or a membership test, `[(2 op 3)]` groups the expression as one entry. For a nested `static for k in [sum]`, first bind `static sum := 2 op 3`. A numeric operator also works in a local, field or indexed update. For example, `counts[i] op= n` and `point.x {op}= n` apply the selected operator to the current value and `n`. You can put a space before `=`. When `combine` is `*%`, `total combine= x + y` means `total *%= x + y`. A written comma after `total` introduces another destination and cannot precede the operator.

Write `-1` as one cell and `- 1` for the subtraction operator and
a separate integer. A primitive integer cell such as `i8(-128)`
keeps its type through generated rows and fragment arguments.
A generated tuple preserves token gaps on each physical line.
In `(i8(-128), -1)`, keep `i8(` and the bare `-1` intact.
Whitespace after either opening parenthesis, after the typed
value’s minus sign or after the comma leaves the cells unchanged.
The reader checks its bounds even in an unused table. For
`static for x in [u8(255)]`, `x +% 1` wraps to zero.

Append `=` to a static table header to generate its rows with the
selectors and fragments available to `static codes`. Each emitted line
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
  row = action(name)?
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

An indented `static codes` declaration takes the same header options and an optional column schema. It expands literal rows, statement fragments and nested `static for` loops in order. An indented block after `expand` supplies the fragment’s `..body`. On each visit, the enclosing selector binds its names in both the arguments and the supplied rows. The fragment splices those rows at the marker, including inside a bracketed literal list. Its own selectors then expand in order. A parenthesized expression supplied to a static initializer or guard keeps each catalog selector’s own supplier, including references to earlier parameters in a default. A whole primitive integer argument retains its type through declaration families, defaults, nested fragments and static expressions. An integer argument needs digits and must fit its own type before use as a code, attribute or array count. A count cannot join digits across whitespace. A code assignment or attribute uses the digits of the whole argument at the supplied site. Parentheses around an untyped numeral preserve its value, including in a supplied block. Grouped names, sorting and lookup use the resulting members. The same sequence applies to `static table Name =`. [Text rows](../../core/design/packages.md#derive-a-lookup-from-several-code-families)

A family, namespace or declaration loop can emit either projection. The
header and column schema take the enclosing bindings. Member selectors
read the collections visible at the outermost expansion site. A selector
written in a family or fragment resolves in its defining file. An
argument keeps its caller’s scope. Each selected name keeps that origin
through nested loops and integer column references. An inner row
shadows enclosing bindings only inside its block. Interpolation in a
member name takes the current row’s value. Later declarations can select
the resulting collection.

A loop can bind members or tuples from the same families as a top-level declaration loop, or from an explicit list on its header line. Without columns, each expanded row uses ordinary code numbering. For example, `member=value` inside `static for member value in Color` copies each name and its assigned integer, including gaps. Use braces to combine a binding with part of a name, as in `Hue{kind}::{member}`. Tuple bindings use the same attribute representations as procedure loops. Families used to evaluate a tuple must already be visible in the file. In both `codes` and `static codes`, the catalog name in `cost:u8<Event>` or `Event::Start` resolves where it was written. A sibling from the same instance takes precedence. To use a caller’s catalog, accept it as a template input and write `cost:u8<Book>` or `Book::Start`. A fragment contributing a row resolves a literal catalog in its own file. In a byte cell such as `(..Event.text Book::Start.text)`, each piece uses the file that supplied its catalog name. With a bare cell, the annotation supplies the catalog even when the member name came from the caller.

Use `static name := value`, `static if` and `static else` among projected rows
with the same constant expressions as a procedure. A binding is in
scope for the following rows of its block. An `else` belongs to the
preceding `if` at the same indentation. Only the selected body emits
rows or evaluates nested directives. The resulting members determine
the ordinals, lookup and C header. A changed input can cause a previously
excluded member to enter the catalog. These rules also apply when the
input comes from a compiled package. A fragment's literal selectors
read its defining file's codes and tables. A selector supplied through
an argument keeps the caller's scope.
[Derived catalog](../SYNTAX.md#derive-a-catalog)

In a projected row, `(alias_{member} member)` names two entries with the same cells. A parenthesized name list or fragment argument list may span physical lines. The current iteration binds each operand, and any supplied block begins after the closing parenthesis. Names in the list stay literal even if they spell `expand` or `fragment`. In a catalog without columns, an assignment inside the list can have whitespace around `=`, as in `(First = 2 Done)`. The compiler substitutes the loop bindings and expands each group before sorting. Place `order by name` before the first member row, after any schema, to sort the expanded rows lexically by member name before the compiler assigns values. Duplicate names are errors. Name lookup, lookup by a byte column, static iteration and the C header all use this final order. [Combining code families](../../core/design/packages.md#derive-a-lookup-from-several-code-families)

A parenthesized byte cell joins its pieces after static substitution. A quoted
piece supplies its literal bytes, and `..` supplies the exact member name. For example, the row
`(input output) ("missing " .. " field")` supplies `"missing input field"` and
`"missing output field"` in a column declared `message:bytes`. A loop may
supply a quoted piece such as `reason` in `("transfer " reason " failed")`.
Each piece has the ordinary byte-literal escaping rules, so a `\x` escape
takes both digits from its own quoted literal.

Catalog paths in column types, field groups and byte cells accept protected
components, as in `` u8<`my-data`.Flags.mask> `` and `` ..`my-data`.Keys:u8 ``.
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
optional offsets name and width can also come from bindings. A bound
word can supply the `table`, `columns` or `offsets` keyword. Each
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
has its own visibility.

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

A top-level `fragment Name(parameters)` defines a reusable sequence of source lines. An indented `expand Name(arguments)` inserts them at the call site before locals and control flow are elaborated. Parameters and arguments follow the declaration-family substitution rules. A fragment can use the caller's places, labels, arithmetic mode and refusal continuation. A file can expand its own fragments or a public fragment under a qualified or selected name. A fragment can expand another visible fragment. Recursive expansion is rejected at the recursive use. Within an assembly leaf, an ordinary `|` line retains its assembler text exactly. In a family, static expansion or fragment, start a line with `|>` to substitute a braced integer or identifier. With `width` bound to 16, `|> movq ${width}, %[result]` uses the immediate `$16`. Bare assembler words are literal. Inside an assembly leaf, an `instructions` header also accepts indented lines with literal registers and punctuation. Those lines keep their operands and comments even when a name matches a template parameter. An `expand` call inside the block uses the enclosing template bindings for the fragment name and its arguments. An optional register role in that header, such as `instructions sum:%xmm0`, substitutes the literal register for a whole operand named `@sum` in the block. A marked role can also occupy a complete component in an address such as `(%rax,@index,4)` or a brace suffix such as `@sum{@mask}`. With `instructions .. sum:%xmm0`, a bare `sum` operand also names that register. Write `sum:!%xmm0` to declare `xmm0` as a clobber of the current target at the same time. [Register roles](../../core/spec/SPEC.md#native-assembly) A bare parameter named `instructions` still substitutes as usual. [Assembly templates](../../core/tools/native.md) Execution and native-library exports use the owning procedure's existing frame.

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
keep their origin in local functions and the inputs and results of indexed edits. A name
selected from a record, code family or static table has the scope of the
selector, including a protected name such as `` `Widths` ``. For
example, `expand AcquireEmpty(Selection(..))` supplies the fields of
`Selection` as caller places. If a family parameter defaults to a private
table name, a type selected with that default resolves in the defining file.
If the client passes a table name, the selected type resolves in the client's
file. A family parameter can also supply the entire list.
In a default list, a literal name belongs to the provider and a
reference to an earlier argument keeps that argument’s origin.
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
when the type operand of a logical call contains spaces. To select a client’s named type, pass
it as an argument. Shared interface inputs, member signatures, receivers
and associated types in `impl` or `dynamic` follow the same rule.

A type parameter, including an interface’s `Self`, shadows named types
in the scope that supplied the parameter name. A literal from another
scope must resolve there. Pass a type argument to a template to use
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
To share a label across an expansion boundary, supply its name as a
`syntax` input. For example, [`ScanUtf8`](../../core/std/utf8.vive)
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

Every statement fragment invocation requires `expand`, including in another fragment, an assembly block or a generated procedure. An ordinary call never selects a fragment. Adding a procedure, local function or constructor with the same name leaves an explicit expansion unchanged.

An assembly declaration or `asm fragment` can select whole clauses at the indentation of `target`, or individual rows inside `instructions`. Each instruction block introduces a scope and inherits the enclosing bindings, including those of a declaration family. A selected `expand` call receives its enclosing bindings, and an inactive branch makes no calls. Source comments can occupy a row, precede a call or selector, or span its grouped operands. Comment markers on literal machine instructions remain part of the GNU assembly text. At each scope’s margin, `static for` visits a literal list, range or named table in order. Selectors follow the lexical rules of the surrounding family or fragment. Literal names refer to its own declarations, including earlier output of this call. A parameter may supply a literal list or a name from the caller. `static if` and `static else` use the same condition and indentation rules as in a procedure. `static name := value` binds a Boolean, a checked integer or a code member’s name for subsequent siblings in that scope. Nested selectors can use the enclosing bindings. In an `instructions` block, including rows supplied by a fragment, a bound `{name}` interpolates even after an immediate marker such as `#`. Register roles, named operands and unbound braces retain their machine syntax. Call the fragment with `expand`. See the [native assembly guide](../../core/tools/native.md) for a complete example.

Families, fragments and static loops accept both `name` and `{name}`
as parameters. A bare parameter replaces whole occurrences of `name`
and supplies interpolations such as `prefix_{name}` unless a braced
binding is in scope. In `fn name<Kind:ord>:Group:word`, the worker
name, bounded type parameter and signature can all bind. The same
rule holds for `proc`, `signature` and the signature in `fn:Group:word`.
A header keyword can itself be composed. With `tail` bound to `n`,
`f{tail} name<Kind:ord>:Group:word` binds the same names. An
anonymous initializer `f := Head:Group:word` can bind both `Head`
and `Group`. Inside that worker, the fragment that declared it and
the fragment supplying the keyword can use the worker's formals and
opened fields. Selecting the keyword in a static row MUST preserve
both scopes. A supplied `edit` likewise lets the fragment read the
place it names after `as`. Other caller places still require inputs.
Bare call labels stay literal. A braced parameter replaces only `{name}`,
including inside longer names. Parameter names in the same header
must be distinct even after removing the braces.

An `expand` or `instantiate` call can use a single complete argument
`..` in either the parenthesized or bare form. The operands before
the marker bind the leading parameters, and the operands after it
bind the trailing parameters. The reader supplies each intervening
formal spelling at the marker, in declaration order. The span can be
empty. Commas separate parenthesized operands. In a bare suffix each
attached group is one operand. Put a multi-token expression with spaces
in parentheses. A range inside an expression belongs to that operand.

Each supplied name has the same meaning as writing its spelling
at the invocation. This applies to ordinary and braced parameters,
nested expansions, generated declarations and captured inputs.
A supplied value is evaluated in order with the other captured
inputs, before the fragment’s statements and its `..body` splice.
[Template examples](../SYNTAX.md#forward-template-arguments)

In a logical procedure, `static bytes SYMBOL` or `static bytes SYMBOL as LOCAL`
introduces a read-only `bytes` view in the current lexical scope.
`LOCAL` is a place name. In `` static bytes levels as `ramp-data` ``,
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
arguments do not affect the field names. Substituted accesses use the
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
`target(static for field in Names => read(field)?)?` to supply one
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
and binary `+`, `-`, `*`, `/` or `%`. As for array dimensions, arithmetic
is exact and division truncates toward zero. A zero divisor or a final
result outside 0 through 2⁶⁴ − 1 is an error. The decimal digits form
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

In a `static for` or `static expand` row, a bare `_` occupies one
position without binding a name. It may repeat. Named columns must
be distinct. These rules apply in declarations, derived code tables
and procedure bodies. Each row still has the full declared width.

For example, `static for {field} in Limits(..)` followed by
`target.{field} = field` assigns the caller's value named `field` to
each selected member. The [field operations](../SYNTAX.md#visit-and-copy-record-fields)
use braced loop parameters to preserve names supplied by the caller.

An inner static loop reads its selector in the enclosing scope.
Its binders keep their names. Given `static n := 3`, the body of
`static for n in ..n` receives 0, 1 and 2 in turn. This also applies
in declaration families, generated tables, code families and assembly
fragments. In `static for {n} in ..{n}`,
the outer `{n}` supplies the limit. Within the body, the braced
binder shadows only the braced spelling. After `static {n} := 9`
and `static n := 3`, `{n}` is still 9 and `n` is 3. A dedented
statement restores the outer bindings. An open parenthesis keeps the
current bindings through a line break. A literal list can refer to outer parameters.
In a declaration, `in {rows}` can select a list or a qualified table
name. It uses the braced binding if present and otherwise the bare
binding. Each list cell keeps its own scope. A table name resolves
once at the selector’s site.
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

A declaration family or assembly fragment substitutes its arguments when
generating source. An ordinary statement fragment distinguishes four
operand modes.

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
A call expression such as `bump(..)?` inside a static row forwards the
selected place using the callee’s input mode.
In a fragment, `width(..bounds)?` selects the fields of the captured or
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
grouping and private names through `..`. With `syntax read`, the argument
`(next(edit counter)?)` changes the counter each time execution reaches
a use of `read`. A skipped branch leaves the counter alone.

In `expand F(dst, value + 1, get(src, i)?)`, commas separate
arguments outside nested groups and generic calls. In the bare form
`expand F dst (value + 1) get(src, i)?`, group a nonfinal operand
containing spaces. Group compound syntax even in the final position.
When the first operand is grouped syntax, use an outer argument list,
as in `expand Apply((first, second), dst)`.

After its parameters, a statement fragment may list private names
separated by spaces or commas. Each expansion gets fresh names. A
`local key` declaration replaces `key` and `{key}` in the fragment's
own lines. When `key` names a private place, the bare member in
`row.key` or `Code::key` keeps its literal spelling. In a call,
`key: key` labels the private value with its authored name. In a
declaration, `key:word` types the private place.
A comparison in a static condition MUST retain its member and field
operands when a column supplies `if` or an input supplies a separator.
The condition introduces no private column names.
[Private names and labels](../../proofs/lean/ViveProofs/Parser/Family/Fragment/Locals.lean)
To substitute a member, write `row.{key}` or `Code::{key}`. The `..` in a range or forwarded input does not
introduce a member. With `local {key}`, bare `key` retains its
ordinary meaning.
All four fragment input modes accept quoted names. A protected
declaration binds the protected spelling and leaves the bare name
literal. For example, with `` static `fn` `` and `` place `word` ``,
`fn(x:word)` keeps its keyword and type. Use `` `fn` `` and `` `word` ``
to read those inputs. A bare syntax
parameter, like a bare family parameter, leaves a quoted literal
unchanged. For `syntax Assign=Fixed`, `` expand `Assign` dst `` selects
the fragment named `Assign`. `expand Assign dst` selects `Fixed` by default.
Declaring `` syntax `Assign` `` binds the protected spelling and leaves
bare `Assign` literal. The supplied name keeps its own spelling and
scope. An iteration binding passed through a quoted syntax parameter
still selects its cell, including in a type or a later default.
A quoted reference to a bare private column carries both the literal
declaration and the selected place through nested rows. With
`syntax {key}` and `static for key in [Right]`,
`` `key`::Extra `` reads the lexical `key` catalog.
In `` `key`_Fee::Extra `` the column supplies the leading
component. The same statement can read both `key` and `Right_Fee`,
and its approval MUST include both selected members. In
`` static for U in [`T`] ``, `U::Item` names the catalog `T`
where the quote was written. `static for k in U` iterates that same
catalog. A place operand `U` reads the selected cell with the scope
of each index. If the supplying fragment bound the quoted key itself,
each operand uses the selected cell.
A public input can also name the column itself. In `static for key in [Active]`,
passing `Gate` for `syntax key` makes `Gate::On` select `Active::On`.
The review MUST include that member when the column can supply it.
A protected column name supplied as `` {`key`} `` keeps its exact
spelling when a nested helper reads a selected default.
When a bare syntax input leaves both `` `key` `` and
`` {`key`} `` private, the whole `` `key` `` catalog
uses the quoted column. A component such as `` `key`_Fee ``
uses the braced column regardless of header order.
The same rule applies to a type argument supplied by a braced column.
With a bare `T` column and `` static for {U} in [`T`] ``,
`sizeof<{U}>()` reads the type `T` where the quote was written. In
`sizeof<array<{U},{U} + 1>>()`, the second `{U}` reads the selected
value for the count.
For an inner `` static for U in [`T`] ``, `U.bit_width` reads a
field of a visible selected place, or the property of the literal
type `T` if there is no such place. A byte literal or indexed
place keeps its own properties. A code member supplies its own `.mask`,
and a code member or typed constant supplies its `.bits`. `.len`
selects the literal catalog. `U<word>.bit_width` applies the type
argument to `T`. For an unqualified call such as `U(x)?` or
`invoke U(x,out)?`, a visible local worker named by the cell takes
priority over the declaration `T` in the scope of the quote.
`U<word>(x)?` applies the argument to that declaration.
The explicit interpolation `{Assign}` selects the input in either
declaration, including in a member, argument label
or later default. A bare place of that name takes priority in `{Assign}`.
Write `` {`Assign`} `` to select the protected input in that case. Keep
a hyphenated name quoted inside the braces, as in `` {`first-name`} ``.
A required input supplied by `..` looks up the
role name, including the current selection, regardless of the formal’s
backticks or braces. With no nearer selection, a braced or quoted
syntax input can supply the same role in a procedure or template.
In a generated logical call, a selection or place of the procedure takes
precedence over a binding from the family or module loop that produced
the declaration. That binding can supply a required group or place.
A range supplied as syntax keeps its declaration scope. A range in a
template default can use earlier parameters. In projected codes and
tables, a captured static input and its braced selection MUST enter
the default scope together. Later inputs and private body names MUST
NOT supply either spelling to an earlier default. An explicit `{n}`
input keeps its value alongside a private bare `n` in the body.
In a forwarded path, each index token retains its supplier’s scope.
Forwarding a caller’s array through `..` MUST NOT grant access to
a caller local whose name the helper assembles for an index.
A default can combine earlier arguments with code members, catalog
lengths and column reads from its own definition.
Supply the argument explicitly to retain a hidden key such as `{item}`
or a protected procedure such as `` `min` ``.
A declaration through a protected syntax parameter introduces the
supplied name in its own scope. A separate bare declaration with
the same letters belongs to the fragment.
Likewise, a bare syntax parameter leaves a quoted declaration private.
The supplied name in `{T}` for `syntax T` MUST retain its lexical
scope inside a private `` static for `T` ``, even when the selected
cell spells the same name.
With a braced parameter `{out}`, a literal `out` declaration stays private.
The bare, braced and quoted spellings of a name share one parameter
position and cannot be declared together.
In `` syntax `true` ``, the quoted name refers to the supplied
syntax. Bare `true` remains a Boolean literal. Member and argument
labels keep their spelling unless explicitly interpolated.
A bare static row binder in a fragment also leaves quoted signature
and type names lexical in local declarations, function headings and
explicit type arguments.
With `static for Args in [Blue]`, `` fn(..`Args`) `` reads the
fragment's `Args` signature. `fn(..Args)` reads `Blue`. A numeric
count in `` u8[`size`] ``, a named argument value and a
forwarded record still read the selected cell.
The lender in `bytes@key`, the root of `key.field` and the source
of `..key` resolve to the same private place. A caller's input group
named `key` does not supply its members for these selections.
A fragment MUST receive a caller's input group as an argument to
select or forward its members. Pass its qualifier as a syntax input.
A literal qualifier in the fragment can still name its own type,
as in `Small.max`, or an input group of its local function.
When a fragment passes a qualifier to another fragment, explicit
selections and `..` forwarding MUST retain the supplier’s binding.
A private key at the start of a name can take a literal or interpolated
suffix. For example, `{key}_{i}` with `i = 0` and `{key}_0` designate
the same private place in that invocation. The registered key ends
before the suffix, even when the suffix begins with a digit. Passing
such a name to another fragment preserves that boundary.
Supplied or composed command words MUST give literal bindings the
same scope as the corresponding written command. This includes
`static`, the loop keyword and `in`, even when an enclosing column
supplies one or more of these words. Distinct column spellings MUST
remain in scope through the same rows as in a literal `static for`.
A static header MUST give its columns and optional index distinct
resolved names. Check the names after accounting for shadowing in
the receiving scope. Quotes, braces and private addresses do not make
two uses of the same name distinct. Repeated bare `_` discards
are allowed. A quoted identifier `` `_` `` follows the name rule.
Separate declarations can shadow the same name. When a nested header
in the same fragment invocation rebinds columns together, it MUST
compare their declared names even if they hold different values.
When a relay supplies an interpolated argument as a column name,
the receiving fragment MUST read that column when it uses the same
input in the body or passes it to another helper. If the binder
is braced, a bare use keeps the selection supplied by the caller.
If the argument is a whole hole and the helper binds the bare input,
an edit through that input MUST require access to the newly selected place.
A nested column named after the caller’s argument MUST leave a
read or edit through the relayed input attached to its own column.
When nested loops declare the same braced column, the inner selection
MUST shadow the outer one even if the outer cell supplies a place.
A worker returning a reference through that column MUST derive it
from the place selected by the inner declaration, even when the
caller’s column and the name it supplies have the same spelling.
If nested headers bind distinct braced roles `{col}` and `` {`col`} ``,
declaring a bare local `col` MUST preserve each role’s own selection,
including when a helper uses it to return a reference.
A helper default that forwards a braced column MUST preserve its
selection even when a local has the same name. Using a separate
literal input MUST preserve that input’s own selection.
The same rule applies to range
selectors, runtime `for` and declarations such as `let`. A generated name
MUST keep its private root when a row supplies its suffix.
A column in the receiving fragment MUST leave a nested braced
binder intact until its selector runs. If the caller supplied a bare,
braced or quoted column, the declaration uses the name selected
by that column before comparing it with sibling names. If the
fragment declares the supplied column again in a nested header,
the declaration MUST use the same name. When a bare input receives
its own quoted spelling as a column, passing that spelling in
braces to a helper MUST select the
new selection unless the header declares a separate quoted column.
A protected column supplied from the caller MUST leave that separate
column accessible by its quoted spelling, including inside a hole.
In a name built from several inputs, each component MUST keep its
own binding. The leading component’s selected cell MUST supply both
its spelling and the file where the completed name resolves.
A braced declaration keeps its braces, including when an exact
protected input supplies the selected name. References to
the binder by its authored or resolved braced name MUST read
the new row. If earlier selections assemble the name, the binder
MUST bind the complete name. Uses of that input inside another
name take the new value for the entire input, including any literal
prefix, even when forwarded to another helper. The same rule
applies when one protected column supplies the entire input
to a protected binder. A separate input
that captured the earlier name retains that name.
If a selected header binds a role that was still open, forwarding
that hole through a helper MUST preserve the original binding site.
When the open input is itself braced, a nested column named through
the input MUST preserve the distinction between that column and
the column that first filled the input. Repeating a column
supplied by that input still selects the inner declaration.
For `` syntax `key` ``,
only the braced spelling written in the nested header selects its
column. The other braced spelling and bare `` `key` `` MUST retain
the first binding.
An exact protected input such as ``syntax {`key`}`` leaves an
unfilled `{key}` open to the selected bare column.
A helper default that receives an unbound bare name MUST prefer
a nearer exact column to an enclosing protected fallback. If an
earlier selection supplied a name now bound as its own column,
the default MUST keep that column distinct.
When a quoted syntax input supplies the name of a braced column,
references to that column MUST retain its binding through a nested
declaration of the bare name. The column MUST preserve its braces,
leaving the literal name supplied by the input unchanged. Passing the
literal name or the braced selection MUST preserve that choice
even if the receiving helper declares its own column of that name.
A caller's selection MUST NOT rename a fragment's private column
solely because the names match. If the caller passes no input from
that column, its bare or protected name MUST NOT hide a selection
in the fragment, including one supplied through a private helper. A braced
alias of a quoted input retains the supplier of that input even if
the fragment declares a local with the same bare name. If nested
caller rows declare both `x` and `{x}`, neither can supply a private
name by matching its spelling. This also applies to an earlier selection
carried through a new binder and to each component of a name such
as `{slot}_Lane`. Passing a column through a separate input can
fill a written hole. It MUST NOT hide a bare or quoted name bound
independently by a private helper.
With `` syntax `slot` `` and `static for {slot} in [a]`,
forwarding the caller’s `{label}` through a syntax default MUST
leave `` {`slot`} `` on the caller’s selection, even if `label`
is a bare or quoted column. `{slot}` MUST select `a`.
With `` syntax `k` ``, a loop that binds one of `{k}` and
`` {`k`} `` leaves the other spelling available for the input.
This applies even if no other column binds the supplied name.
An edit to a catalog reached only by the unused spelling MUST
leave the template approval unchanged.
If the input still contains an unresolved hole, passing the other
spelling to a helper cannot authorize an edit through the bound column.
An intermediate `syntax {item}` consumes its own braces. Forwarding
`{item}` to another input MUST preserve this distinction, including
when a separate column binds the supplied hole. If the caller supplies
a bare name to the quoted input, that name also remains distinct from
the bound spelling. An expression inside a syntax default MUST
follow the same spelling as the corresponding body expression,
including for an open input.

Suppose a helper receives a literal such as `` `role` `` through
`syntax name`. Forwarding that literal through `syntax item` or
`syntax {item}` MUST preserve the column that a direct call selects,
even when the helper binds `name` and `{name}` in separate rows.
If the caller selected an earlier operand, forwarding MUST preserve
that selection.
In a statement iteration over bracketed rows or a supplied list
such as `static for k in {xs}`, a line break before or after
`in` MUST preserve the selected operands, helper calls and scope
of `..body` when the heading still needs its source. If an earlier
operand can complete the selector, review MUST also retain a
possible transfer on the following line.
Review of a helper default MUST follow the selected spelling.
A bare input can carry an open name filled by an independently
spelled protected column. When the input reaches a helper through
its name or a range, template review MUST retain the selected row
for that override as well as the default input.
Across separate rows, an explicit override can make the same operand
select a different column. Template review MUST include helper
defaults reachable through both selections. With nested `` `k` ``
and `` {`k`} `` columns in either order, passing `{k}` to the
quoted input can select the inner cell through operand `{k}`.
For example, pass `apple` to `syntax col` and bind `col` to
`First`, then to `Second` in a nested row. Forwarding `apple`
supplies `First`. Forwarding `{apple}` supplies `Second`.
An independent input supplied with the same name MUST keep its own
column when the helper selects that input explicitly, even when both
arguments spell the same unfilled hole. If the first column binds
`{col}`, the exact slot `{apple}` keeps that binding when the other
input binds a plain column.
Template review MUST follow the spelling in the call.
A public input can supply a column name through a private fragment.
If `{name}` supplies `apple` to `syntax col`, a subsequent
`static for {col} in [pear]` can make the bare operand `apple`
select `pear`. Template review MUST include a helper default reached
through that override.
A quoted component contributes its letters to a composed catalog
name. If a helper receives literal `` `apple` `` for `book` and defaults
to `word(Book_{book}::Buy)`, template review MUST include
`Book_apple::Buy`.
Under ``syntax {`col`}=pear``, let separate nested rows bind `col`
and `{col}`. Passing `` `col` `` to this helper selects the `{col}`
cell in either row order. Review MUST use that cell in `Book_{book}`.
In a closed statement call, catalog reads and indexed columns in an
omitted default MUST follow the bindings of that initializer. When
the supplied `book` is `Left`, `{book}_Book::Buy` uses the supplying
module’s `Left_Book` and `Rates::{book}[0]` uses the helper’s
`Rates::Left` column. A declaration with the same name in another
module MUST NOT displace either selection. The same rule applies
to a single-column table such as `Price_{book}[0]`.
When a helper assembles one catalog member in its body, review MUST
consider the caller columns used in that selector together.
For a fixed list of catalog and member pairs, review MUST retain
which two names each row supplied together. When one syntax cell
starts with a digit, keep its spelling when forming the name.
A static integer input contributes its decimal value on that row,
including when another helper receives it as syntax.
The same rule MUST apply to a later parameter’s type annotation.
For a static input, `01`, `0x1` and `word(1)` contribute `1`.
A signed value such as `i8(-1)` contributes `-1`.
If one row fixes the whole type name and another uses a public
input, review MUST retain the types that input can select on its row.
When a helper forwards a bare static input in quotes, its whole name
can also select a literal layout. Review MUST retain that layout and
each layout reached by using the integer in a longer name.
A catalog key used in an assembled layout name MUST keep its spelling
even when it names a helper parameter. In a written list, a reference
to that parameter contributes the supplied or default value instead.
For an arithmetic expression, use the decimal digits computed in
the expression’s scope.
When another helper iterates a syntax list supplied with a fixed
row, layout review MUST retain each cell’s binding at the read.
A quoted cell can keep its own name beside a substituted column.
Prices from distinct suppliers of the same written catalog name
MUST remain distinguishable even when their values agree.
Review MUST retain the prices reached by omitting a public syntax
input even when another input is open. If an override selects a
different catalog at the same helper selector, review MUST retain
both prices. An unbound caller input alone MUST NOT identify a
same-named private catalog in the helper. An unused syntax input
MUST NOT widen review of a fixed helper call.
When a caller supplies part of an arithmetic suffix, review MUST
keep the known labels on each row and retain the prices reachable
by varying the amount. A label supplied through a list can also
vary, even if its default aliases an earlier column. Forwarding the
label and amount through separate inputs MUST preserve both choices.
When a caller supplies the digits of a signed or typed integer
cell, review MUST retain that input and its neighbors on the same row.
Copying the input before the list, copying the selected cell to a
local static word or passing another list beside it MUST preserve
this choice.
Forwarding a list element as syntax MUST preserve the issuer
of a static name. Review MUST include an eligible layout selected
by an override even if the default cannot name that layout.
Passing a fixed column to a helper's static test MUST preserve
which rows reach the nested call. A skipped row MUST NOT select
a concrete input layout for that call.
A guard that no permitted call can enable excludes prices read only
by its helper’s defaults. Review MUST still record the helper’s
inputs. An overridden flag or a longer list can enable the call.
A replaceable column in a captured flag’s slot MUST keep the guarded
choice open, including through a hole. Independent ordinary and quoted
caller columns can also supply different values to a guarded choice.
When an input names another column, review MUST follow the binding
at the guard through earlier static words and both arms.
Review MUST keep an earlier assignment in lexical order when its
name can bind the spelling read through an enclosing column.
A renamed syntax operand forwarded to a helper MUST retain its
supplying scope when an inner column shares the parameter’s name. A literal
cell fixed across the supplied rows MUST keep its value even if
another cell in those rows comes from an argument.
Review MUST account for operators introduced by a replaceable syntax
argument in the enclosing expression group. An earlier static word
holds one result of its initializer even when syntax supplied part of it.
A code member that fixes a static test MUST resolve in its supplying
scope, including through an earlier static word. Review MUST keep a
replaceable slot open even beside a private catalog of the same name.
When a later helper branches on a row’s index, review MUST apply
the test in the order of each supplied catalog, even if two calls
supply the same members in different orders.
A default that reads a protected word from an enclosing call MUST
use its binding at that site. A name computed by a static word
selects a catalog in the default's file. A literal column retains
its supplier's catalog. A guard fixing a static ordinal restricts
which name that arm can supply. Review MUST keep other selections
possible when a caller's syntax can change how the expression groups.
An exported fragment MUST include the eligible selections of a
protected word that callers can supply without a declared parameter.
A marked cell used as a catalog qualifier MUST retain the price
under its authored name. Using that cell as an indexed place
MUST preserve its local binding.
A literal code member prefix MUST stay fixed. With `k = X`,
`Rates::k{k}` selects `Rates::kX`.
Distinct roots MUST stay distinct even when the completed names have
the same spelling. Repeated invocations MUST keep declarations
private to each copy. Selecting another header or
passing the column to a helper MUST preserve its identity.
If the helper declares the same protected key, each supplied
component MUST retain its earlier selection and the module that
supplied the cell. The helper can fill an open hole and select its
own column elsewhere in the same name. An explicit use of the formal
that declares the new column reads the new selection in its scope.
A bare suffix after a hole MUST NOT acquire the identity of a
private local. For example,
`{lead}n` spells `in` when `lead` is `i`, even under a private `n`.
Write `{lead}{n}` to read the private selection too.

A static binder in a fragment remains private even if its name is also
a statement keyword. In a fragment that declares `static read := 7`,
`static if read == 7` selects the body. After the expansion, a caller's
`read` still names its own place.
A later sibling constant declared through a syntax input remains
visible in the caller's scope, including when the supplied name is
private to the caller.
A private static binder can also supply any part of a composed spelling.
In `{op}_{part}`, nested loops may bind `op` and `part` separately.
The first part determines the scope in which the completed name resolves.
When `part` is a typed integer such as `u8(1)`, its contribution to
the name is `1`. A separate occurrence in an expression retains its type.
All parameters and locals must be distinct after removing braces.

A statement fragment makes bare names it declares private on each
invocation. These include plain or typed groups before `:=`, groups
in `let`, initialized `using` names, `place name = path` aliases,
`static name := value`, loop binders, control labels and the names
after `->` in an indexed edit. Parentheses
can continue a declaration on another physical line. Both branches of an inline
conditional contribute their declarations. The rule excludes `_`,
parameters and explicit locals in either spelling.
An inferred private static word or column MUST preserve an enclosing
input before its declaration and after its block. Given
`` syntax `pick`=Fees ``, an inner `static pick := {pick}::Low + 5`
reads the catalog in its initializer. In subsequent rows of that
block `{pick}` reads the private word. After a dedent out of the block,
`{pick}` selects the protected input again, including in a nested
expansion. This rule also applies to an inferred place that shadows
a protected or braced input and to a binder introduced by a supplied
command. A forwarding range after that block MUST still see the
enclosing input. A loop column stays bound through the body even
when its list selector closes on a separate line.
With a live private place `pick`, `{pick}::Low` uses the lexical
catalog named `pick`. The template review MUST include the selected
price. A helper operand `{pick}` keeps the same spelling for catalog
and layout queries while value reads use the place.
If a static word supplies `nameof(Names,id)` to a caller's
helper, the helper can use the resulting member name as a type
or catalog. Review MUST follow that selection at the call site.
For a known catalog, a fixed ordinal narrows the choices. An open
ordinal also exposes the member values that determine the selection.
Copying that name into a column MUST preserve the catalog's set
of spellings, including when the column supplies a helper argument.
With `codes Names = Paid=1 Spare=7`, a copy `tag`
in `sizeof<Item_{tag}>()` selects `Item_Paid` or `Item_Spare`.
When a row shadows that binding, review MUST follow the lexical
selection at the use. Labels from the same static ordinal MUST
stay paired within a layout or catalog selector. When `==` or `!=`
against a fixed ordinal excludes a spelling in the statement, review
MUST preserve that exclusion for layouts, scalar prices and masks.
For a template default or supplied static argument that uses
`nameof`, review MUST retain the member and its number in the
catalog’s supplying scope. A protected catalog name keeps its
binding when an earlier input has the same spelling.
An interpolated static operand MUST retain the receiving fragment’s
layout, including in a value annotation or a default. With
`static key`, `v:{key}` and `` v:Item_`key` `` use the emitted word.
A plain `v:key` keeps its lexical type. An open word offers catalog
labels, boolean spellings and canonical decimal integers.
When an operand selects the `nameof` operator or completes the catalog
name, review MUST include each reachable member and its number.
A leading static name passed on as syntax MUST keep the scope
where the name became static. A literal catalog prefix keeps
the scope of its written occurrence.
Selections by `nameof` from separate files MUST retain which input
supplied each label, even when an edit exchanges two labels at
the same ordinal and preserves the set of names and numbers.
For a guarded fixed tuple, review MUST use only issued rows when
resolving the ordinal supplied to another fragment. A caller choice
in another column MUST NOT enable a row excluded by a fixed guard.
For a supplied list, a local ordinal read and the same read passed
to a nested helper MUST retain the supplier of that row’s cell. Forwarding
the cell beside the ordinal MUST preserve its supplier in the helper’s
defaults and body.
When several rows issue, review MUST retain the association of each
ordinal with its catalog even if exchanging labels preserves the set.
A leading label from a replacement catalog MUST retain the scope
where it became a static word, including in a scalar catalog read.
If the caller can supply the catalog itself, the template MUST
report the complete lexical types and catalogs its members can name.
Passing such an input through a tuple or using the selected type in a
nested default MUST preserve those offers.
This rule also applies inside a generated worker. For a declarative
`nameof` binding before the heading, review MUST retain the member
values behind the emitted name. A complete name emitted there binds
in the file that instantiates the family.
If that binding leads a longer name, the review MUST keep
the same scope. A literal prefix keeps the provider's scope.
[Package template scopes](../../core/design/packages.md#publish-source-templates)

A family argument, fragment syntax input or static binder can supply a
declaration name before its type. With `key` bound to `score`,
`let other key:u8` declares `other` and `score`. In
`key:word := read(key:n)?`, the destination is `score` and the input
label is `key`. The same rule applies to typed `using` bindings and
indexed edit results such as `-> key:word?`. It also applies when
a family, fragment or static loop supplies the statement keyword. With
`start` bound to `l`, `{start}et other key:u8` has the same two
destinations as `let other key:u8`. To declare the literal
name `key`, give the template input a different name or discard an
unused static column with `_`.
In a fragment's static loop, a literal prefix joins the selected value.
A private prefix keeps the generated name private even if it spells a
keyword. An inner binding such as `static size_{i} := 3` substitutes
the complete name in later uses within its scope. A nested loop that
binds the complete name gives its uses the selected cell's source site.

A composed declaration such as `cell_{i}:word := i` makes
its literal prefix `cell_` private. With `i = 0`, `{cell_}0` refers
to that place. To expose names under a caller-chosen prefix, declare
`syntax cell_` and supply the prefix at each expansion.
The invocation can use the place it declares, including when it supplies
the composed name to a helper that declares the place. Each static copy
of an invocation has its own bindings. To access a place created by an
earlier invocation, pass the whole name.
If a selector supplies the beginning of a declaration name, it must
select a private binding or receive the name through an input.
For example, `static expand k in names` can declare `{k}:word := 0`
when the caller supplies `syntax names`. A fragment that uses its own
literal list `[a b]` can declare `local a b`.

A `place` declaration can name several private aliases. For example,
`place row.x, part = row.y` introduces `x` and `part`.
A field range in `place row(..)`, `let .. row`, a match arm or
`with edit row as ..` names only the fragment's inputs and locals.
Inside a local function, its formals take precedence in that range.
Static copies of a fragment invocation get fresh private bindings even
when field projections or ranges supply every occurrence of a name.
An opening keeps the other fields accessible through the record.
An explicit opening label must also have a binding before it can
reuse a caller place.

Assignments, jumps, member selections, indexed stores, call
destinations and a caller's `..body` introduce no private names.
A `set` traversal item updates its existing place. List other private
names in `local`. If a primitive operation or physical call
introduces a destination, list it in `local` or pass its name as a
`syntax` input. This also applies to the places produced by `unpack`
and `edit.call`.
In a worker's own rows, its formals shadow identically named family
and fragment inputs, private places and static columns. This includes
module-level declaration loops. A literal worker role in a statement
fragment MUST NOT capture the caller's operands or names in `..body`.
The same rule covers expression workers, inherited inputs and results,
group qualifiers, opened fields and indexed edits. In `using f:Read := head`,
a static column supplying `fn` selects the method's roles for an indented
body just as it does for an expression. Call labels keep
their declared spelling.

Declare a literal signature before the family or fragment using it.
In an in-memory module the signature can use earlier nominal types.

Given `signature Args(i:word)`, `fn(..Args):word` in `static for i in [40]`
reads its argument with `i` and the column with `{i}`. This applies to
declaration and procedure rows, family inputs and fragment arguments.
Inside the worker, `static for i in [4]` makes both `i` and `{i}` read 4.
An explicitly braced outer column keeps its value until another braced
column shadows it.
A whole hole and the same hole in a joined name MUST agree.
When a closed fragment supplies a column name, a literal operand
to a helper can read the selected cell. The helper’s reviewed
defaults MUST use the same name and issuing file as the expanded
call in each row. If a helper reads a quoted name through an
explicit hole, review MUST follow the hole’s selected cell, including
for a method or layout assembled in the helper body. A whole catalog
and a name assembled through the same input MUST each keep their
selection and supplying declaration. This also applies when the
helper copies the input or its explicit hole into a syntax default.
If another receiver rebinds the copied name, review MUST include
the selections made at each receiver, including inputs supplied by
`..`. Review MUST distinguish an explicit use of an input from a
separate default that copies it. If `key::N` and `{key}::N` select
different declarations in the same expression, review MUST include
both. If two calls forward the same syntax input in different
forms, review MUST include the selections made through each call.
A syntax default with no direct or indirect use MUST NOT make its
source operand select another declaration. A use in a disabled branch
MUST NOT change the name forwarded by `..` on the active path.
When the receiver uses only an explicit hole, review MUST follow
its selected name and supplier. A slice does not forward inputs.
Review MUST recognize an argument that resolves to `..` through a
supplied name or an earlier default, including two joined dots.
For an assembled type name, review MUST include each layout selected
by a public argument at that receiver. A local column that shadows
the argument determines the selection within that row. If a
column supplies one component and a caller supplies another, review
MUST preserve the layouts selected by those components together.
For a qualified type, review MUST bind the module and the completed
member from the same row in the scope that supplies the module name.
A computed qualifier MUST use the same decimal spelling as a
computed member, including outside iteration. Repeating an amount
expression in both positions MUST select the same digits.
A group or call in another operand MUST preserve that pairing.
A quoted component in a forwarded layout expression MUST bind in
the lexical scope of the expression.
When local columns assemble a type name, review MUST include the
layout selected by each row even without a guard.
Passing one column in a list and another as a syntax argument
MUST preserve that row when a later operand combines both columns.
When a fixed guard selects rows from a tuple, the surviving rows
MUST retain the original binding of each quoted and unquoted cell.
A fixed test MUST preserve these pairs in either selected arm.
An unrelated iteration MUST preserve the selected row of the original tuple.
If the same row survives several iterations, a static word passed
beside it MUST keep the value it supplies in each iteration.
For a type or domain with a computed suffix, review MUST evaluate
the fixed parts of that suffix in each offered scope, including
the value of a code member supplied by a fixed helper argument.
A public default MUST NOT exclude names selected by overriding it.
When a supplied or defaulted member determines the suffix, review
MUST include the member and the layout selected by its value.
For a mask or unsigned column, the projected value determines the layout.
Varying a member label alone MUST preserve an explicit scalar field.
If a whole syntax input can add another selector before that field,
review MUST include the earlier selectable private fields. A column
name restricts only the input role bound at that site. Helpers MUST
retain that restriction even when they receive the same column under
another input’s name.
A protected caller column can supply the catalog, label or field
for a member read, including one in the fragment body itself.
This includes a differently named caller column forwarded through
a whole hole to a private helper.
Review MUST retain the values and layouts reached by these assignments
in the catalog supplier’s scope. Repeating the same selector
preserves its choice.
If a guard selects the catalog from a tuple, review MUST include
each protected label in the catalog of the enabled row. A label
read from two fixed catalogs in the same assignment MUST occur in
both, even if one catalog contains only one member.
Forwarding a syntax amount through calls and defaults MUST preserve the
issuing scope of each selected member and the argument’s grouping at
substitution. Independent input roles remain independent when their
defaults have the same spelling. When a renamed column can bind a
bare input, review MUST retain both the original member and the
member this column can supply. Other public inputs can keep their
protected assignments in the same call.
Review of a computed name MUST include a field or mask supplied
as part of a whole member operand, including in a caller column.
Repeated uses of that operand share its complete selection.
Quoting the input name MUST preserve its role at the issuing call.
A free syntax input can supply `*.len` where a column cell accepts
a label or a dotted name. Only valid masks supply amounts.
A public argument can select a private cell directly, by supplying
a column from the caller, or through a later syntax default. Review
MUST include those selections with the supplying file of each call.
If a protected caller column determines a component of a private
name, review MUST retain the possible declarations with that
component. A column that replaces the supplied name keeps its own
selection.
This includes a cell in a supplied list or an omitted list default
when an earlier call renames the column. If the cell also supplies a
catalog member, review MUST include the value selected with both uses
of the column bound together.
A list row can select several column names together while a caller
supplies another component. Review MUST include each resulting private
catalog value. Splitting a binder across lines or writing the same
row with spaces instead of a parenthesized tuple preserves those selections.
If a closed condition prevents a statement from using a supplied
row, its inactive selections and indexed value types MUST NOT change
the public contract. A helper called in that arm MUST still bind its
arguments. Its omitted defaults also remain inactive. When a default
uses the same column in a catalog name and a member, review MUST
preserve that common choice. The condition
and each initializer it reads MUST use the columns in scope at their
respective sites, including columns shadowing a fixed input. If a caller can
override the condition, review MUST include the selections reachable
under the override.
When one syntax input supplies the name of another input as a
column, that column MUST preserve the other input’s independent
argument, including an explicit hole forwarded to a helper.
A supplied column spelling a private declaration’s name does
not replace that declaration’s address. An explicitly braced
column still takes precedence over a bare private declaration.
An expression forwarded to another fragment keeps these bindings.
Braces around a whole syntax input MUST preserve the bare and
braced operands inside it. For example, substituting `{head}`
for `syntax head` supplied as `fn(..key):word` selects bare `key`.
The same rule applies to the first operand of a supplied expression
such as `key::Fee`, `key.field`, `key[0]` or `key(1)?`.
For `` syntax `col` ``, if one of `{col}` or `` {`col`} `` is a
column and the other names a supplied worker signature, using
that other spelling or the bare `` `col` `` directly or through
another fragment MUST retain the signature's fields and modes.
Quoting the actual argument or selecting it from a caller's static
row MUST NOT change which spelling refers to the column. This also
applies to operands inside selectors and to each component
of an assembled name. If the selected column supplies the first
component, its source determines where the completed name resolves.
A required role at `expand Read(..)` also uses the nearest worker that
binds it. If a selected contract omits the role, the fragment MUST
retain any binding supplied by an enclosing worker. A selection inside
that worker can shadow its input. `expand Read({i})` explicitly passes
the surrounding template input. A block supplied by a caller in the
loop keeps the caller's column.
If the worker hides a static column named through a default such as
`syntax column={left}`, the whole value hole `{left}` MUST select that
column when `left` names the worker role. The default may pass through
earlier aliases of the same input. Forwarding a name selected in an
outer row through a helper MUST preserve these readings for written
and inherited worker roles. An independently supplied column,
even with the same spelling, MUST leave the earlier input separate.
A caller's selected quote MUST keep its name when it supplies more
than one column. A worker's result loan MUST follow the record
selected by the input used for the returned field. Forwarding that
input MUST preserve the choice even if the caller's column selects
the input's own name.
Type operands and member names, including byte layout selectors, keep
their supplier.
If a cell selects the contract, each copy inherits the roles of that
contract in its lexical module. The worker's input slots keep their
identity when a copy creates fresh private locals. An inherited label uses
its public spelling, with backticks if the name requires them.
A protected column named `` `i` `` remains distinct from bare `i`.
Typed places use their public label. When an inner static column
shadows such a place, `read(..)` forwards the selected place, including
when its column name is protected.

A syntax argument can supply a binder such as `fn({key}:word)`.
The supplied name then binds in the caller's rows too. If it spells
`i`, `{key}` reads the worker input and a captured `place i` retains
its identity. This also holds when `syntax key=i` supplies the default
name. In that worker, `{i}` still reads the captured place.
The same rule MUST hold for a protected `syntax {key}=i` input.
If the caller supplies the binder, bare `i` in the fragment can
still name its own place. With the fragment's default, bare `i`
names the worker input. A call forwarding `i` with `..` uses the
same binding as the bare operand for `place i`. If the caller
supplies `i` and the fragment declares `` place `i` ``, forwarding
uses that place by its public label.

When a fragment passes its `place i` to a helper’s `syntax {key}`,
`row.{key}` selects member `i`. This holds in expressions, in
`place cell = row.{key}` and in grouped lenders such as `@row.{key}`.
If the caller passed `out` for `i`, a write to `i` updates `out`
and the selector still reads `row.i`. The same rule holds for static
properties. Pass `bit_width` from `place bit_width` and both
`static n := u8.{key}` and `static for n in [u8.{key}]` select
`u8.bit_width`.

Each written lender in a worker signature uses the operand’s binding.
For `fn({key}:&Row)`, `@{key}` names the worker input, `@{i}`
names the capture and `@i` follows bare `i`. A result borrowing
from either can declare both as `&word@{key}|{i}`. A contextual
keyword such as `read` follows the same rule in both positions.
For a paired position, `@{key}&{i}` keeps the input first and the
capture second on either exit, even when their written labels coincide.
A captured lender denotes the place visible at the worker definition.
Shadowing its name at a call site cannot change that place.
An unbound lender MUST be rejected even if the caller used that name
for a captured place or one of its aliases.
Nested inputs with the same spelling from the same supplier shadow
each other. Both syntax names then select the nearer worker input.
A fragment’s default and a name supplied by its caller remain distinct
in either order. A forwarded default keeps its original supplier.
Supplying the `fn` keyword separately MUST preserve each role’s supplier.
A heading supplied as one syntax argument binds its inputs and any
inherited open fields in the receiving worker. A role forwarded from a
static column keeps the column selection inside the heading.
An unqualified `..Sig` binds the inherited inputs at the worker even
when the caller supplies the signature name.
An explicit group qualifier in `fn(..{key}:Args)` follows the same
binding rule. Selecting `.field` from `{key}`, `{i}` or bare `i`
preserves the selected root, even if the capture and group both
have that field. A lender selecting a missing field MUST NOT resolve
against another group with the same spelling.
A static column supplying a worker label retains its
cell identity in literal lists and syntax defaults. Inside that worker,
`{column}` names the input even when the cell spells a captured place.
When a helper taking `syntax {key}` receives bare `column`, the
worker input in `fn({key}:word)`, the label in `f({key}: 7)?`
and the member in `Book::{key}` MUST use the selected cell.
A separate protected column `{column}` MUST leave those names
unchanged when the caller supplies bare `column`.
A component of a joined name such as `Tag_{key}` or `{key}{suffix}`
MUST keep that selection. The leading component supplies the module.
The spellings `i`, `{i}`, `` `i` `` and `` {`i`} `` can each
declare an independent column, even for a contextual keyword.
Their bindings MUST survive nesting and forwarding in either order.
Declaring only `{i}` and `` `i` `` leaves bare `i` in its lexical scope.
A fragment taking `syntax key` MUST preserve that distinction when
its defaults or body read `{key}`. Passing `i` keeps the bare binding.
Passing `{i}` selects the wrapped column. The fragment can still
declare a separate `{key}` column inside its own scope.
When the caller supplies a column name, an independent operand
passed by the fragment MUST keep its own scope. A literal `` `Cell` `` keeps its
lexical layout inside `` static for {`Cell`} in [Wide] `` even when
the caller has its own `` `Cell` `` column. A parameter or default
in the receiving fragment MUST make that same choice. If the fragment binds
`` `Cell` `` itself, that column supplies the layout.
If the issuer binds private `i` and `{i}` and supplies `` `i` ``
without a quoted column, `{key}` MUST use the `{i}` fallback in
both a member and a joined name. An explicitly bound quoted column
keeps its own selection. If a column supplies a quoted name and a
helper rebinds that input, a protected column with the same spelling
MUST NOT redirect the helper's selection.
A private column selected explicitly in a name MUST agree with
the same selection in a member, even if a nested declaration
takes the private column's spelling from a syntax input.
When a syntax input supplies a nested column name, a helper that
explicitly forwards the column MUST select that declaration. Later
helpers MUST retain the selection until another explicit use selects
a column declared through its own input. A literal binder with the
same spelling as the supplied type MUST NOT redirect the input.
For a fixed syntax input with its bare and braced columns declared
in separate rows, review of the explicit hole MUST select its own row.
If two inputs independently supply the same layout or field name, a
bare or protected declaration through one input MUST preserve the
other input’s binding and defining module even when a later helper
shadows that name. Each field of a supplied tuple declares its own
column and MUST preserve the other inputs’ bindings. This also applies
to quoted column names. When a known tuple supplies the column names,
template review MUST use those names to report the cells selected by
typed helper arguments. If the caller can supply part of a column
name, a matching choice MUST keep the other arguments’ independent
values in the same row. When the caller can supply the whole tuple,
review MUST consider each position a matching name can occupy,
including positions other than the one in the default.
If a public syntax input supplies a whole row of a literal list,
review MUST include code values reachable with its default and
with a replacement, even when other rows are fixed. This includes
a quoted column that supplies part of a name in the body or
in a helper argument.
A fixed empty list or interval MUST NOT add code values from
its body. A fixed singleton interval supplies its single numeric
value, including when passed to a helper. A replaceable default
MUST preserve the caller’s choices.
A caller can vary either endpoint of an interval passed to a helper.
An empty or singleton default MUST preserve this choice.
A later static assignment to a column MUST be read at its own site.
When a catalog and member use the value and index of one interval,
review MUST keep them together. The index starts at zero. Each
static arm includes the values selected there, including in an
explicit typed argument. A column in another heading has its own
binding even when it shares the same spelling.
If the same list admits a single column and a tuple, a requirement
that reads the supplying binder as one name MUST retain the scalar
rows and the bindings in scope at each subsequent selector.
This includes lists passed as inputs whose defaults name pairs.
When a later selection names a field of another tuple, review MUST
follow that field back to its cell and its earlier bindings.
An unused syntax input MUST NOT select columns for an
independent requirement.
For a tuple passed to another fragment, review MUST resolve the
field names in the invocation that supplied it. A catalog and member read
together by a typed argument or its default MUST use one assignment
of the names to the row’s columns. If an input supplies the
heading, review MUST include the bindings of a one-name tuple
such as `(rows)` when they select a different member.
This applies to direct reads in the statement as well. Review MUST
keep each selected column’s original supplier when binding the
catalog name, even when two modules declare the same name.
For a bare catalog name in a statement or explicit typed argument,
review MUST include prices selected by columns that can bind its exact
spelling. A protected input supplying `{Book}` does not claim the
bare `Book` position. Each required name still unbound in the statement scope
needs a distinct slot. An omitted argument follows the helper’s default
in its own scope. A composed catalog name can read separate
supplied columns, including through an intervening list.
A whole syntax operand can retain its lexical name or select the
field with that exact spelling. Review MUST keep each joint
selection consistent within its header. Separate headers may
supply distinct spellings of the same name.
For `{Book}::{Kind}[i]`, review MUST retain the selected field’s
result type from each supplying module, including identically named
fields in a list of mixed origins. Passing the name and field through
separate inner lists MUST retain their original rows and suppliers.
A scalar read in the index expression
MUST retain its own selected value.
When a known invocation selects a member through a supplied catalog
or list, review MUST use the statement’s bound name and original
catalog supplier. A receiver input with the same spelling as the
selected member MUST NOT replace it. Template review MUST also retain
the catalog entries selected by the fragment’s own fixed rows, even
when no caller input supplies the name. Unrelated literal reads on
that statement stay private.
A syntax input that supplies all or part of `static`, `for`,
`expand` or `in` MUST preserve the selections of the resulting
statement iteration, including the filters on its rows. A keyword
assignment MUST still hold when projecting caller-controlled columns
for a guarded layout.
Review of a forwarded operand MUST use the same iteration assignment
as the other operands in the guarded statement.
An iteration index is nonnegative even for an open collection.
A guard on a later binding of the same name MUST use that binding.
In a composed layout name, an open input MUST preserve the label
choices of a different component supplied by a known catalog.
When a keyword defaults to an earlier input, overriding the keyword
MUST preserve the earlier input’s choices within the selected rows.
Review MUST include the member selected in a reached row condition,
even if the condition excludes its body. When a public syntax input
supplies `::`, it can finish a member read and introduce another
operand. Review MUST retain the selectable members and fields of
the preceding catalog in its supplying scope. A fixed separator
keeps the member selection of each reached row.
When a helper receives a fixed list and a replaceable catalog,
review MUST retain each supplying file’s selected members even
if their names and values coincide. For a replaceable list, review
MUST include the member choices of its overrides.

If an omitted list uses a forwarded static name, review MUST retain
the members the helper can select through that name.

For a typed value in a selected row, review MUST distinguish a
quoted cell used as a whole member from the same cell used inside
a longer name. A caller may supply an unclaimed hole in an
enclosing row. Other cells MUST keep their selected values.
An omitted tuple MUST preserve the protection of a field selected
by an earlier input. Calls that render the same letters with
different field selections MUST remain distinct during review.
When a default supplies the name of a new column, a later operand
that selects that column MUST retain its value and site through
helper calls. This applies to complete names and to individual
components of layout and worker member names.
If a helper binds a bare input `key` to a column, an operand using
`{key}` MUST select that column before an earlier invocation's
binding. An exact `{key}` input takes precedence. Independent inputs
with identical arguments or defaults MUST retain their own columns
in either order, even when both receive the same quote or hole. Declaring
`{outer}` and then `inner` in nested scopes leaves `{inner}` selecting
the inner column even when both inputs default to the same name.
The same rules apply to quoted names and contextual keywords.
Review MUST keep a quoted column and its adjacent suffix together
through substitution, including in a byte offset.
A column named through a syntax default that captures a `static`
input MUST use the input's private name. Its constant remains
available through a bare alias of the protected column.
If `i` is a fragment input, forwarding bare `i` MUST preserve the
value or place supplied by the caller, even if the caller also has a
local named `i`.
An unqualified signature selected with `fn(..{args})`
or `fn:{contract}` supplies its roles, including fields it opens
individually or with `(..)`. For an inherited `i`, bare `i` reads
the nearest worker with that role. With a fragment parameter `place i`,
`{i}` reads the supplied operand.
A literal prefix in `fn(v{K}:word)` binds the completed name in
the worker. For `K=3`, bare `v3` reads that input and `{v3}`
reads the surrounding template input.
In `fn(..row:{args})`, `row` is still literal. A written field
in `fn({row}(i):Pair)` has its own binding, while implicit fields
in `fn({row}(..):Pair)` follow the root. A default retains its
defining scope.
Arguments to `expand` MUST retain the enclosing bindings, even when the
command is supplied by an input and the arguments spell a worker header.
A template can supply `:=`, `move`, `fn` and `=>` independently, including
inside nested declaration loops. The arrow can start an expression
body, a match arm or the value of a static element. In a procedure,
`static for select choose in [static for]` makes `select choose n in [7]`
a nested loop. In an annotation such as `value:Ty`,
`Ty` can name a template input even when an enclosing worker binds
`Ty`. Adjacent typed groups follow the same binding rule whether
separated by a space or a comma. The selected arrow ends this header.
A statement row, module row or template can supply the worker keyword
and optional `move` before `()`, `(item:Ty)`, `(..Args)` or `:Whole`.
A template can also supply the initializer marker `:=`. A compact
`item(field):Record` binds `item` and opens `field`. In a fragment’s
local worker `fn(edit rows[i].value:Cell[2],i:word):word`, assigning
`value = 9` MUST write the selected field at its captured index.
The same rule applies to a protected field and a catalog count.
In `` rows[i].`cell-value`:Cell[Bounds::N] ``, `i` is the runtime
index and `Bounds::N` fixes the length of the array. A caller’s
place named `value` remains separate. A worker can bind
roles with the same names as the columns that supplied its two keywords.
Inside
`static for n in [7]` and then `static for mk in [fn]`,
`next := mk(n:word):word => n +% {n}` adds 7 to its argument.
In an indented body, `static for n in [4]` makes both `n` and `{n}`
read 4 in that row. A further `static for {n} in [6]` changes only
`{n}`. With a separate `{n}` column, a new bare `n` leaves that column
unchanged. The rule also applies when a fragment takes `n` as a place
or a syntax input. When `{n}` is supplied for `syntax key`, both `key`
and `{key}` select `{n}`. A separate binder for `{key}` MUST resolve
its value in the selected cell’s scope and leave `key` unchanged. Each
occurrence of a hole in an interpolated name MUST retain its own
binding, including after a literal prefix, a quoted component or
another hole. A bare name, a quoted name or a hole can supply an
earlier component. Forwarding a list MUST keep each selection.
A segment supplied by a default retains the helper's scope. The
first segment determines where the complete name resolves.

A syntax input supplies the name bound by the directive. Suppose a
fragment takes `syntax T=First, syntax U=First`. In `static for T in
[Second]` followed by `static for {T} in [Third]`, `U` selects
`Second` and `{U}` selects `Third`. Their names agree after
substitution. If `Read` takes `syntax book, n:word=book::Fee`,
`expand Read({U})` reads `Third::Fee` through that default.
If `Read` takes `syntax {book}`, passing bare `U` still supplies
`Second` wherever its body uses `{book}`. A role range forwarding
a supplied place retains the selection in its name and indices.

If a fragment takes `syntax key, n:word=key`, passing `Kind::{T}`
selects the same member as writing `Kind::{T}` in that row. This
holds when `instantiate` supplies `T` or when a module-level
`static for` reads it from a table. A helper taking
`syntax key, n:word=Kind::{key}` uses a braced member in its default.
A formal `syntax {key}` consumes those braces, so a bare argument
then selects the bare column.

A statement fragment keeps its own literal names and omitted defaults
when a caller’s loop binds the same spelling. For `syntax book=Left,
n:u8={book}::Width`, `expand Read(dst)` keeps `Left` from the helper.
In `static for Left in [Right]`, `expand Read(dst, Left)` uses
`Right::Width`. A default that uses an earlier input follows that
input’s scope, including in an index supplied through `..`.
An unbound `{T}` in the body stays in its fragment, even in
`{prefix}_{T}` or an operand forwarded to a second fragment. The
caller can supply the column through an input. A parameter default
such as `syntax key={T}` explicitly requests the surrounding column
for `key`. Writing `syntax key=T` leaves `T` lexical. A caller’s ``{`T`}`` cannot
hide the fragment’s private `` `T` `` when that column was omitted.
If nested loops bind both `name` and `` `name` ``, forwarding the
role `name` selects the exact bare key. Write the quoted name to
select the other column.
The [scope proof](../../proofs/lean/ViveProofs/Parser/Layout/Template/Scopes.lean)
shows which bindings reach a nested static directive.

In `static for select choose in [static for]`, a nested
`select choose choose in [4]` first reads the keywords `static for`.
The second `choose` binds the new column. Its body reads 4.
The same order applies to operand lists.

An indented `using`
initializer with no written result can also open a cleanup scope.
Its keyword must resolve to `fn` during fragment expansion for these
roles to bind then. Write `fn` directly if the keyword would otherwise
come from a later statement-level static selection.
For a `syntax` or `static` input, `{name}` still selects the surrounding
binding. Header type annotations and defaults can use that binding
directly. An implicit field or role from `row(..)` or `..Signature`
does not change how bare syntax parameters expand. Lender names
in its result types refer to the same formals or captured places as
in its body. A generated role `fn({name}:word)` binds `{name}`
without capturing unrelated private names. If a static row supplies a
private place, its own name labels the input. Its enclosing place
resumes after the function body. A call through a shared
function name forwards roles using the scope of the call.
Type annotations in a local declaration, function or indexed edit
have the same lexical scope as those on fragment inputs. In `x:Id<{T}>`,
the fragment supplies `Id` and a `syntax {T}` input supplies its argument.
A private place can share the name of a procedure or constructor.
A local function takes precedence for a call written with its name.
A qualified interface call, a method or a namespace abbreviation
keeps its declaration even if the selected worker has that local name.
If a dotted name resolves to a method, its receiver keeps the private
place binding, including any selected fields.
Local functions, including those with private names, resolve in their
lexical scope. This applies to expression calls, `try` conditions,
and calls restricted by `isolated` or `permit`. Captured places
follow the explicit operands. A restriction applies to the selected
function even if an outer function has the same name.
A nested expansion can receive a private name, including in an indexed
place. The caller's arguments and block keep their own bindings.
Private locals require an `fn` or embedded `surface frame` body, with
its ordinary scope, loan and cleanup rules.

A statement fragment can declare one `..body` line. When it does,
`expand` MUST supply a nonempty indented block. Without the splice,
`expand` MUST have no block. In assembly this decision uses the
selected rows, which may contain the splice at most once. There is
no default block. Forward a block through another fragment by
indenting `..body` under that invocation. Recursion from the fragment
definition remains an error.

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
against the declared types. No value is read. An explicit callable or
record constructor named `nameof` takes precedence. A static loop can
supply the field name in an authored order.

```text
record Limits<T> low:T high:T derive copy forget
codes Label lookup label_id
  low high

fn labels<T>(limits:&Limits<T>) -> result:word
  n := 0
  static for field in [high, low]
    n = n * 10 + label_id(nameof(limits.{field}))?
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

Family parameters, fragment inputs and static column binders use the
same spelling rules. A protected key such as `` `else` `` leaves bare
`else` literal. The explicit hole `{else}` can select that key. In
`` static for `slot-index`, `else` in [3,4] ``, `` {`slot-index`} ``
selects the ordinal. With `` static for `Args` in [Blue] ``,
`` fn(..`Args`) `` selects `Blue`. The bare `Args` remains lexical.
An omitted role in `..` uses the public label of a selected column.
In nested rows over `{item}` and `` `item` `` without a bare `item`
input, a fragment's `..` supplies `{item}` to an `item` role.
If the only matching input is `` syntax {`item`} ``, `..` supplies
its argument to the `item` role.
A written operand keeps the distinction between quoted and bare names.
A braced binder selects only a hole. Names must
be distinct after removing their braces and backticks. Quote Boolean
and hyphenated names.

A parameterless declaration family `family Probe()` is instantiated with `instantiate Probe()`. In a template, `expand Write_{op}({group}::{member})` substitutes the fragment name and qualified argument before expansion. In a procedure’s static loop, a fragment argument can carry an interpolated name or a qualified code with interpolation on either side of `::`. Its adjacent pieces retain their spelling until the loop substitutes its bindings. [Header and application derivations](../../proofs/lean/ViveProofs/Parser/Family/Grammar/Declared.lean)

An unmarked text argument of `instantiate` or `expand` can contain
comma-separated groups within parentheses. Each group has at least one
token, with balanced brackets and the original token order. In
`instantiate Named offset (base:word, delta:u8)`, the final argument
supplies a complete mixed input list. A comma after the closing parenthesis
separates template arguments. If the family's last line opens a declaration
header, indented statements at the instantiation site supply its body and
keep their local source positions. The declaration's place types and
arithmetic apply through that body. Dedenting restores the instantiating
scope. [Example](../SYNTAX.md#pass-a-mixed-input-list-through-a-template) ·
[Order and source maps](../../proofs/lean/ViveProofs/Parser/Family/Expansion/Stages.lean)

A family argument, a fragment’s `syntax` input or a declaration-level
loop binder can select the keyword and target of a fragment call. For
example, with `issue` set to `expand`, `issue Add(n)` invokes `Add`.

The compiler expands statement fragments before it reads procedure-local
`static for` and `static expand` rows. A local row can supply a statement
keyword or operator during lowering. It cannot select `expand` or choose
its target. Given `fragment Add(place dst, syntax step)` with body
`dst += step`, the call `expand Add(x, Add)` inside
`static for Add in [2 3]` adds 2 then 3 to `x`. The first `Add`
selects the fragment. The second becomes the operand in each copy.
[Fragment selection examples](../../core/tests/integration/source_forms/logical_calls/families.py)

Inside `static for {tail} in [n]`,
`f := f{tail}(x:word):word => x` binds a local function. A braced
binder requires braces at each use. Keep joined pieces adjacent.
A loop binder is visible only in its indented body. The [paired grammar reader](../../proofs/lean/ViveProofs/Grammar/Layout/Template.lean)
tracks each selection in the authored source and rechecks the source after
declaration expansion.

A family can also supply `type`, `proc` or `method`. For example,
`pr{tail} read(x:word out?:word) ok = out err =` introduces a physical
procedure when `tail` is `oc`. Keep its Core instructions and closing
`end` in the family. Parameters can supply visibility, procedure
modifiers and the `in`, `ok` and `err` markers. In the body,
`a{op} out x 1` with `op` set to `dd` emits `add out x 1`.
The same substitution works in directives (`stage {what}`), edges
(`e{branch} target`), returns (`return {result}`) and the closing word.
A method ends at its signature.
The [physical template reader](../../proofs/lean/ViveProofs/CoreSyntax/Composition/Template/Frame.lean)
derives each supplied keyword and checks a Core spelling that fits its
operands. The prepared grammar checks the actual instantiated words.
An assembly declaration can use parameters for either keyword in
`asm fn` or `asm proc`, for contract markers and for assembly
clauses. For example, `{clause} {mode} x` can emit `operand scratch x`.
A target can also select a field such as the CPUID bit in
`target x86_64 __SSE2__.1.edx.{Bit}`. The expanded probe must
meet the [target rules](../../core/spec/SPEC.md#native-assembly).
In an assembly fragment or beneath a static selector, put braces
around a parameter used as the first word of a clause. A bare word
there can be read as an assembly mnemonic. Write `asm` literally
when the body uses instruction selectors. Use the
full literal prefix when native instructions contain unmatched
parentheses, so the template reader recognizes their scope before
substitution.

When a family parameter holds a complete call, write `match try {read}`
to select its exit. The [word-span reader](../tests/libraries/word-spans/borrowed.vive)
passes `raw.read_at(part, word(i))` or `raw.count_words(part)` for `read`.

A family argument can also be an indexed path such as `rows[i].counts[0]`.
Each index must be a name or an integer literal. The compiler substitutes
the path at each use. If the fragment changes `i`, later uses see the new
index. Copy `i` to a separate local before expansion to keep the selection
fixed. Ordinary field permissions and bounds checks apply at each use.

A declaration family or statement fragment can give trailing parameters
defaults with `=`.
For example, `family Pool Entry Fresh=(Entry(..0))` lets the caller
write `instantiate Pool Row` or `instantiate Pool Row (new_row()?)`.
Defaults use the same text arguments as an instantiation. The reader
binds explicit operands first and expands the omitted suffix from left
to right. A default can refer to an earlier parameter, including one
that used its own default. Required parameters precede defaulted ones.
A single `..` covers the inputs between the explicit prefix and suffix.
It forwards required names and uses the declared defaults of optional
inputs. A same-named caller place cannot override a default. To supply
the last input explicitly, write `instantiate Pool(.., (new_row()?))`.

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

Each instance, selected declaration-level `static if` branch and loop iteration has its own [lexical group](../../proofs/lean/ViveProofs/Parser/Family/Pass/Groups.lean). Its settings can shadow the enclosing defaults until dedent, even when a column supplies a directive keyword. An indented `namespace` introduces a group around ordinary declarations. A statement fragment uses the mode of the procedure that expands it. [Importer and family cases](../../core/tests/integration/source_forms/logical_calls/native_templates.py)

Write `static name := expression` to bind a Boolean, an integer, a code member’s name or a byte literal. The binding works in logical procedures, declaration families, generated tables, projected codes and assembly directives. Writing `{name}` restricts substitution to explicit interpolation. The initializer can refer to enclosing template parameters and earlier static bindings. The binding is visible to the following statements at the same or deeper indentation, up to the end of the enclosing block. An inner binding can shadow a name and use its outer value in the initializer. This substitution adds no runtime scope or storage.

A whole quoted initializer such as `static marker := "A\0é"` supplies the
same byte literal at each use. The binding checks its spelling and opens
no loan. A byte literal’s `.len` and `.stride` are constant in static
expressions. For this marker, `static n := marker.len` binds 4 and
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
application such as `Alias<T>`. A visible constructor or procedure
takes precedence over a built-in of the same name. Declaration and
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

As a whole initializer, `static name := nameof(Family, expression)`
binds the spelling of the member with that value. The expression must
be a static word. A tag absent from the family is an expansion error.
The binding has the same scope as a numeric binding. This form also
applies in assembly fragments and projected code rows.
When a caller supplies the catalog and the fragment passes the member
name to a helper, the review MUST include the types and catalogs that
name can select in the fragment's file. This includes a quoted or
protected catalog parameter. Inside a generated function, a hole
for a quoted catalog input keeps that input across a bare column of
the same name. A column declared with the quoted name can bind it.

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

The [package template contract](../../core/design/packages.md#pin-a-public-promise)
keeps the layout selected by a default such as `syntax e=src.Samples[0]`
or `syntax {T}=Samples` used in `src.{T}[0]`. A cut of a named packet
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

In `data[start()?,count][i] += delta`, Vive opens the window once,
then reads and updates cell `i` inside it. Evaluate a separate read
of the parent before opening an exclusive window, or give the window
a name and read from it. Without an explicit window,
`data[0] = data[1]` can read the parent before the write.

In `copy(data[..cut], edit data[cut,1])?`, the windows meet at
the same field boundary. If the second count edits `cut`, both
windows still use the earlier boundary. Later arguments see the
edit. [Worked call](../../core/tests/integration/object_views/access.vive)

Indent the schema, if any, and each data row under the table header. A dedent or end of file closes the table. A literal table can derive row boundaries for a logical caller. For example, `table octets u8 offsets ends u16` defines ordinary private lookup procedures for the payload and its endpoints. Consecutive endpoint lookups delimit one encoded fragment. [Core literal tables](../../core/spec/SPEC.md#vc-016)

A [numeric table](../../core/design/packages.md#attach-attributes-to-named-codes)
uses the zero-based row index as its key. With `table Price` and
`columns unit:f32 group:u16`, each row supplies both values.
`Price::unit[i]` returns an `f32` and `Price::group[i]` returns a word.
When `Price` names neither a place nor a code family, these expressions
select the visible numeric tables `Price_unit` and `Price_group`.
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
If `codec` exports `u24`, `codec.u24(edit x)?` calls that procedure.
If a method on a record returns an array, `row.u24(n)[i]` indexes
the returned array.

A packed access can select byte order at runtime with `src.u32(order)[i]`
for a cell or `src.u32(order)[@i]` for a byte offset. Zero selects little
endian and any other value selects big endian. In
`add(row, data.u16(flip(edit row.n)?)[@0])?`, a `val` first input
receives the earlier value of `row`. The read uses the order returned
by `flip`. A compound assignment such
as `data[start..].u16(order)[i] += delta` opens the window, saves the
order and index, reads the field, evaluates the right side and writes in
the saved order. If the field does not fit, the right side does not run.
[Native caller and correspondence checks](../../core/tests/integration/source_forms/logical_calls/packed.py)

Indexing an owner addresses words. A call can borrow a projected field
with `&record.field`. A borrowed return follows the caller’s declared
origin through the projected argument.

If `dst` is an import qualifier, `dst.write(at, src)?` selects the module
in both a binding and a nested expression. A local function does not
capture a local place called `dst` through that qualifier.
[Module and view names](../../core/tests/integration/source_forms/logical_calls/windows.py)

For a mutable byte view, `dst.write(at, src)?` copies bytes in ascending source order and returns the first unwritten offset. An offset past the end refuses before writing. A short destination retains the prefix that fit and takes the ordinary refusal edge. An empty source succeeds at any offset through the end of the view. Byte literals use their exact decoded bytes, including embedded zeroes.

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

Physical and logical procedures use `CORE-NAME` for places. A mode and its operand form one argument even in a call without parentheses. A comma after a mode word makes it a separate name. In the parameter `edit edit` of [`resize_clone_seed`](../../core/std/sequence_resize.vive), the first `edit` sets the access mode and the second names the place read by `edit.remaining`. The [Lean specification](../../proofs/lean/README.md) describes the lexical rules.

Logical field selectors and fresh frame destinations use place names.
For example, `page.view` reads a field and `if try invoke page_read(&page, value: view)`
can introduce `view` in the caller. Bare `true` and `false` always denote
Boolean literals in expressions. Declaring either as a place requires
backticks. The quotes preserve the name in the public interface. For
example, `` fn read(`true`:word):word => `true` `` accepts `read(true: 9)?`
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
`` `Value`(n)? `` calls a declaration. `clz<T>(n)?` keeps its type argument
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
catalog-header = name-part, [ ( "c" | template-keyword ), [ name-part ] ],
                 [ ( "lookup" | template-keyword ), name-part, [ ( "by" | template-keyword ), name-part ] ] ;
pub-keyword = "pub" | template-keyword ;
columns-keyword = "columns" | template-keyword ;
codes-keyword = "codes" | template-keyword ;
static-keyword = "static" | template-keyword ;
code-declaration = [ pub-keyword ], codes-keyword, catalog-header,
                   ( code-layout | "=", code-member, { code-member }, NEWLINE ) ;
static-code-declaration = [ pub-keyword ], static-keyword, codes-keyword, catalog-header, projected-layout ;
code-layout = NEWLINE, INDENT, ( code-rows | code-attributes ), DEDENT
            | columns-keyword, column-line, INDENT, code-entries, DEDENT ;
projected-layout = ( NEWLINE, INDENT, [ columns-keyword, projected-columns ] | columns-keyword, column-line, INDENT ),
                   [ "order", "by", "name", NEWLINE ], projected-rows, DEDENT ;
projected-columns = column-line | NEWLINE, INDENT, column-line, { column-line }, DEDENT ;
column-line = code-column, { code-column }, NEWLINE ;
projected-rows = projected-row, { projected-row } ;
projected-name = ( code-name | family-name ), [ "=", ( INT | code-name | family-name ) ] ;
projected-row = ( projected-name | "(", projected-name, { projected-name }, ")" ), { [ member-name, ":" ], ( code-attribute | family-symbol | projected-bytes ) }, NEWLINE
              | catalog-call
              | static-binding, NEWLINE
              | "static", "if", logical-value, NEWLINE, INDENT, projected-rows, DEDENT,
                [ "static", "else", NEWLINE, INDENT, projected-rows, DEDENT ]
              | "static", "for", family-parameters, "in", family-rows,
                NEWLINE, INDENT, projected-rows, DEDENT ;
code-rows = code-row, { code-row } ;
code-row = code-member, { code-member }, NEWLINE | INDENT, code-rows, DEDENT ;
member-name = code-name | template-keyword ;
code-member = member-name, [ "=", ( INT | scalar-member | template-keyword ) ] ;
code-name = IDENT | reserved-word ;
catalog-name = place-path | [ place-path, "." ], family-name, { ".", name-part } ;
code-value = catalog-name, code-selector ;
code-selector = "::", ( CORE-NAME | family-name | "*" ), { ".", ( CORE-NAME | family-name ) } ;
code-number = INT | code-value ;
(* In logical bodies, nameof(Family, expression) uses ordinary call syntax. *)
code-set = catalog-name, "::", ( "*" | "[", [ CORE-NAME, { ",", CORE-NAME } ], "]" ) ;
code-attributes = columns-keyword, column-line, code-entries ;
column-width = "u8" | "u16" | "u32" | "u64" | "word" ;
column-family = ( column-width | template-keyword ), "<", catalog-name, [ ".", "mask" ] ;
(* A template supplies a supported width or complete column type. *)
column-type = column-width | column-family, ">" | "f32" | "f64" | "bytes" | family-parameter | template-keyword ;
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
(* A template can supply keywords, names, widths and cells. Expansion
   must produce a numeric-table with literal rows. *)
template-table = [ pub-keyword ], ( "table" | template-keyword ), name-part,
                 ( name-part, [ ( "offsets" | template-keyword ), name-part, name-part ], NEWLINE, INDENT
                 | NEWLINE, INDENT, columns-keyword, template-column, { template-column }, NEWLINE ),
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
projected-piece = byte-part | family-parameter | "..", name-part, ".", name-part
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
              | ( "places" | composed-keyword ), ":", place-type, NEWLINE
              | ( "places" | template-keyword ), typed-groups, NEWLINE
              | signature-declaration, NEWLINE ;
signature-declaration = ( "signature" | composed-keyword ), [ "edit" ], ":", typed-role, { [ "," ], typed-role }
                      | [ "pub" ], "signature", place-name, [ "cold" ], ( logical-signature | frame-signature ), [ authority ] ;
typed-role = typed-names | place-selection, ":", role-type ;
typed-groups = typed-names, { [ "," ], typed-names } ;
typed-names = name-part, { name-part }, ":", role-type ;
family-header = [ "pub" ], "family", template-head ;
literal-table = [ pub-keyword ], static-keyword, ( "table" | template-keyword ), name-part,
                ( NEWLINE, INDENT, literal-table-line, { literal-table-line }, DEDENT
                | "=", NEWLINE, INDENT, generated-rows, DEDENT ) ;
literal-table-line = family-lines, [ "," ], NEWLINE ;
generated-rows = generated-row, { generated-row } ;
generated-row = literal-table-line | catalog-call
              | static-binding, NEWLINE
              | "static", "if", logical-value, NEWLINE, INDENT, generated-rows, DEDENT,
                [ "static", "else", NEWLINE, INDENT, generated-rows, DEDENT ]
              | "static", "for", family-parameters, "in", family-rows,
                NEWLINE, INDENT, generated-rows, DEDENT ;
(* A caller block supplies rows at the fragment's splice. *)
catalog-call = fragment-call, NEWLINE, [ INDENT, (projected-rows | generated-rows), DEDENT ] ;
static-binding = "static", family-parameter, ":=", logical-value ;
static-header = "static", "for", family-parameters, "in", family-rows ;
fragment-header = [ "pub" ], [ "asm" ], "fragment", template-head, [ "local", family-parameter, { [ "," ], family-parameter } ] ;
template-head = CORE-NAME, "(", [ template-names ], ")" | CORE-NAME, { template-parameter } ;
template-names = template-parameter, { ",", template-parameter } ;
(* Substitution turns the attached annotation into a place-type. *)
template-parameter = ( [ "syntax" | "place" | "static" ], family-parameter
                     | family-parameter, ":", fragment-input ), [ "=", template-argument ] ;
(* Fragment inputs, family inputs and static binders share a name reader. *)
family-parameter = CORE-NAME | "{", CORE-NAME, "}" ;
family-names = family-parameter, { ",", family-parameter } ;
family-parameters = family-parameter, { family-parameter } | "(", family-names, ")"
                  | family-parameter, ",", family-parameter, { family-parameter } ;
family-instance = "instantiate", template-use ;
(* The argument reader binds a name after the statement has been selected. *)
template-use = ( CORE-NAME | family-name ), { ".", CORE-NAME }, template-arguments ;
fragment-call = "expand", template-use ;
(* A syntax input can supply a keyword or an operator.
   A bare name or a single word with bound {name} pieces qualifies.
   KEYWORD-END matches its last token, KEYWORD-PART each earlier token.
   Local loop binders are visible only inside their indented body. *)
template-keyword = { KEYWORD-PART }, KEYWORD-END ;
composed-keyword = KEYWORD-PART, template-keyword ;
template-statement = template-keyword, [ template-use | logical-values ] ;
(* A bare fragment parameter captures one value. A place parameter
   names storage, a static parameter supplies compile-time data and
   a syntax parameter substitutes text. FRAGMENT-TOKEN excludes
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
static-family-cell = family-constant | BE-QUOTED-BYTES | infix-op | static-family-number | "(", static-family-number, ")" ;
static-family-number = "-", INT | ( "word" | integer-type ), "(", signed-integer, ")" ;
(* In template bodies the pieces of an interpolated name are adjacent.
   Each braced parameter supplies its spelling before name resolution. *)
family-name = [ code-name ], "{", CORE-NAME, "}", { code-name | INT | "{", CORE-NAME, "}" } ;
family-symbol = ( CORE-NAME | family-name ), { ".", ( CORE-NAME | family-name ) },
                ( "(", "..", ")" | [ code-selector ],
                { "[", [ "@" ], ( CORE-NAME | code-number ), "]", { ".", ( CORE-NAME | family-name ) } } ) ;
family-constant = family-symbol | INT | FLOAT | BYTE-STRING ;
signed-integer = [ "-" ], INT ;
(* A selected integer must expand to a literal or an integer limit. *)
declaration-integer = template-keyword | signed-integer | ( "word" | integer-type ), ".", ( "min" | "max" ) ;
domain-decl = "domain", ( IDENT | template-keyword ), "=", ( declaration-integer, [ ( ".." | "..=" ), declaration-integer ] | "word" | integer-type ) ;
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
procedure-visibility = [ pub-keyword, [ "policy" ] ] ;
(* The mixed reader pairs this header with a Core instruction block through its end row. *)
core-binding = ( function-header | frame-header ), "=", "core", [ "(", CORE-NAME, ")" ] ;
frame-header = procedure-visibility, ( "proc" | template-keyword ), place-name, [ "cold" ], [ progress ], frame-contract ;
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
named-frame = "frame", name-part, frame-field, { frame-field }, NEWLINE,
              [ INDENT, frame-clause, { frame-clause }, DEDENT ] ;
frame-field = name-part, ":", place-type ;
frame-clause = ( "expose" | "state", name-part ), { name-part }, NEWLINE ;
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
(* Lookahead retains groups in a trailing count. The dimension rule
   specifies its arithmetic and the names available for evaluation. *)
frame-count-part = frame-word | "(", { frame-count-part }, ")" ;
frame-type-arguments = "<", frame-word, { ",", frame-word }, ">" ;
authority = "!", "{", [ "spawn" ], "}" ;
procedure-signature = ( logical-signature | ":", role-path, [ logical-exits | anonymous-exits ] ), [ authority ] ;
function-keyword = "fn" | template-keyword ;
function-header = procedure-visibility, function-keyword, place-name, [ "cold" ], [ "open", "in", frame-word ],
                  [ progress ], [ "[", arithmetic-mode, "]" ], [ procedure-signature | authority ] ;
body-arrow = "=>" | template-keyword ;
(* A function with no statements still has to satisfy its return contract. *)
logical-procedure = function-header, ( logical-body | NEWLINE ) ;
(* In the token stream of a logical body, a physical line break inside
   open parentheses is whitespace. The next NEWLINE occurs at depth zero. *)
logical-body = body-arrow, logical-body-results, [ logical-fallback ], NEWLINE | NEWLINE, INDENT, logical-statements, DEDENT ;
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
default-group = [ "val" ], name-part, { name-part }, [ ":", role-type ], "=", ( declaration-integer | IDENT ) ;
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
                    "[", frame-index, "]", [ "?" ], "=", logical-value ;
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
logical-update = frame-place, ( numeric-op | template-keyword ), "=", logical-value ;
logical-unit-update = frame-place, unit-op ;
logical-call-update = frame-place, ".", "=", CORE-NAME, [ frame-type-arguments ], frame-arguments, [ "?" ] ;
member-writes = "set", frame-place, "(", member-write, { [ "," ], member-write }, ")", [ "?" ] ;
member-write = CORE-NAME, [ ":", logical-value ] ;
frame-window = [ logical-value ], "..", [ logical-value ] | logical-value, ",", logical-value
             | [ logical-value ], "..=", logical-value ;
(* A leading "@" requires a scalar byte layout. The expression counts bytes. *)
frame-index = [ "@" ], logical-value ;
(* In logical bodies, the braces start with an adjacent opening parenthesis.
   Use integer arithmetic and the lengths of selected code families. *)
computed-word = [ IDENT | family-name ], "{", "(", logical-value, ")", { ( infix-op | template-keyword ), frame-prefix }, "}" ;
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
(* A flat list uses whitespace between successive cells. *)
plain-set-member = INT | IDENT | "-", INT ;
plain-set = "[", plain-set-member, plain-set-member, { plain-set-member }, "]"
          | catalog-name, "::", "[", CORE-NAME, CORE-NAME, { CORE-NAME }, "]" ;
logical-membership-set = code-set | plain-set | BYTE-STRING | "[", [ logical-set-member, { ",", logical-set-member } ], "]" ;
(* A selected operator must expand to an infix-op. Bounds and updates require a numeric-op. *)
logical-value = frame-prefix, { ( infix-op | template-keyword ), frame-prefix | "in", ( logical-membership-set | logical-bound, ( ".." | "..=" ), logical-bound ) } ;
logical-bound = frame-prefix, { ( numeric-op | template-keyword ), frame-prefix } ;
(* Type arguments touch the preceding name and end before "(" or ".". *)
frame-prefix = { prefix-op }, frame-primary,
               { ( "(", [ frame-value-arguments ], ")" | ".", CORE-NAME, [ frame-type-arguments ] | "[", ( frame-window | frame-index ), "]" | "?" ) | ".", family-name, [ frame-type-arguments ] } ;
frame-value-arguments = static-elements | frame-value-argument, { ",", frame-value-argument } ;
(* In a logical body, gaps delimit simple operands between commas.
   A range keeps its source: ".. value" reads the same way as "..value".
   A bare range may end a group or precede a labelled atom. A mode
   change or compound operand still uses a comma. *)
(* A column has at least two cells. Whitespace separates explicit cells. *)
finite-name = CORE-NAME, { ".", CORE-NAME } ;
finite-cell = INT | finite-name ;
finite-column = "[", ( static-elements | finite-cell, finite-cell, { finite-cell } ), "]" ;
column-test = ( "all" | "any" ), finite-column, [ ".", finite-name, [ "(", ")", [ "?" ] ] ],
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
static-for = ( "static" | template-keyword ), ( "for" | template-keyword ) ;
static-elements = static-for, family-parameters, "in", family-rows, body-arrow, logical-value ;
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
                 | fragment-call | template-statement | lexical-expression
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
static-iteration = ( static-for | ( "static" | template-keyword ), "expand" ), family-parameters, "in", family-body-rows ;
logical-control = fragment-call, NEWLINE, INDENT, ( projected-rows | generated-rows ), DEDENT
                | scope | logical-inline | logical-alternate | ( fragment-call | template-statement | lexical-head | scoped-function, lexical-value-body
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
launch = CORE-NAME, ":=", "spawn", logical-call, "?", NEWLINE ;
foreground = [ destination-names, ":=" ], "foreground", logical-call, "?", NEWLINE ;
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
            | arm-pattern, body-arrow, ( logical-line | logical-inline | NEWLINE, INDENT, logical-statements, DEDENT ) ;
value-match-head = binding-names, ":=" | destination-names, ":", role-type, ":="
                  | ( tuple-places | frame-place ), "=" | "return" | "fail" | "yield" ;
value-arm = static-iteration, NEWLINE, INDENT, value-arm, { value-arm }, DEDENT
          | arm-pattern, body-arrow, ( logical-body-results, [ logical-fallback ], NEWLINE | logical-line | NEWLINE, INDENT, logical-statements, DEDENT ) ;
frame-successors = "?" | "else", name-part | "->", name-part, { ",", name-part } ;

(* S-FRAME-002. A declaration can name a Core operation directly. *)
integer-type = "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" ;
range-type = "range", "<", signed-integer, ",", signed-integer, [ ",", integer-type ], ">" ;
dimension = dimension-term, { ( "+" | "-" ), dimension-term }
          | ( "word" | integer-type ), "(", INT, ")" ;
dimension-term = dimension-atom, { ( "*" | "/" | "%" ), dimension-atom } ;
(* A name in a fixed dimension must resolve to a static value. *)
dimension-atom = INT | name-part | code-value, [ ".", name-part ]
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
record-layout = [ "open", "in", frame-word ], [ "repr", "C" ], [ "align", INT ], [ "allocator", "c", CORE-NAME, CORE-NAME ],
                [ "dispose", [ "clobbers_fp" ], ( "c" | "via" ), CORE-NAME ] ;
anchor = "anchored", place-type, [ "via", CORE-NAME ] ;
permissions = "derive", permission, { permission } ;
permission = CORE-NAME | "zero", "(", empty-field, { ",", empty-field }, ")" ;
empty-field = CORE-NAME, ":", ( signed-integer | CORE-NAME, ".", CORE-NAME ) ;
place-field = name-part, ":", place-type ;
record-header = [ "opaque" ], [ "mobile" ], ( "record" | template-keyword ), place-name, record-layout, [ anchor | "paired", CORE-NAME, CORE-NAME ]
              | [ "mobile" ], "resource", place-name, record-layout, [ anchor ]
              | "host", CORE-NAME ;
(* GROUP-NAME and GROUP-TAIL accept identifiers and backtick-quoted names.
   Neither accepts bare derive. GROUP-NAME also excludes bare read, order, repr, align, allocator, anchored, paired and vtable. *)
selected-field = CORE-NAME, "(", ( "*" | GROUP-TAIL, { GROUP-TAIL } ), ")", ":", place-type ;
field-prefix = ( [ "read" ], [ "order" ] | "order", "read" ), [ GROUP-NAME, { GROUP-TAIL } ] ;
field-initializer = "=", ( signed-integer | scalar-member ) ;
record-field = field-prefix, ( place-field | selected-field ), [ field-initializer ] ;
(* The trailing unannotated group requires a places: default in the declaring file. *)
default-fields = ( [ "read" ], [ "order" ] | "order", "read" ), GROUP-NAME, { GROUP-TAIL } ;
packed-field = CORE-NAME, ":", CORE-NAME, [ "[", INT, "]" ] ;
(* The named static table or code family supplies field names in declaration order. *)
product-field = record-field | field-prefix, "..", catalog-name, ":", place-type, [ field-initializer ]
             | default-fields, field-initializer ;
product-fields = product-field, { product-field }, [ default-fields ] | default-fields ;
logical-type-decl = indented-impl | [ pub-keyword ], ( named-frame | indented-interface | indented-dynamic | indented-variant
                  | record-header, ( [ product-fields ], [ permissions ], NEWLINE
                    | NEWLINE, INDENT, { product-fields, NEWLINE }, [ permissions, NEWLINE ], DEDENT
                    | permissions, NEWLINE, INDENT, { product-fields, NEWLINE }, DEDENT )
                  | "packed", CORE-NAME, ( packed-field, { packed-field }, NEWLINE
                    | NEWLINE, INDENT, packed-field, { packed-field | NEWLINE }, DEDENT )
                  | "opaque", CORE-NAME, NEWLINE | domain-decl, NEWLINE | ( "type" | template-keyword ), place-name, "=", place-type, NEWLINE ) ;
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
function-binder = ( ":=" | template-keyword ), [ "move" | template-keyword ], function-keyword ;
scoped-function = "using", [ "on", "fail" ], name-part, ":", place-type, function-binder ;
lexical-binding = name-part, [ ":", place-type ], function-binder
                | scoped-function ;
lexical-head = lexical-binding, [ procedure-signature ] ;
lexical-value-body = [ procedure-signature ], body-arrow, logical-body-results ;
lexical-expression = lexical-binding, lexical-value-body ;
indented-interface = "interface", place-name, interface-body ;
interface-body = [ procedure-inputs ], NEWLINE, INDENT, interface-method, { interface-method }, DEDENT ;
interface-method = "fn", CORE-NAME, [ progress ], [ procedure-signature ], NEWLINE ;
indented-impl = "impl", [ place-parameters ], place-type, "for", place-type, NEWLINE,
                [ INDENT, { CORE-NAME, "=", frame-word, NEWLINE }, DEDENT ] ;
dynamic-header = "dynamic", CORE-NAME, "=", place-type ;
indented-dynamic = dynamic-header, NEWLINE | "dynamic", CORE-NAME, interface-body ;
indented-variant = [ "opaque" | "sealed" ], [ "mobile" ], ( "variant" | template-keyword ), place-name, [ anchor ],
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
| Postfix | Call, member, index, `?` |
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

With `type Mark<P> = u16`, the endpoint `Mark<u8>.max` carries
`P = u8` through an inferred call or a static binding. Given
`b:Mark<u32>`, `Mark<u8>.max +% b` keeps `P = u8` because the first
application has the result's storage. Reversing the operands keeps
`P = u32`. Reading `.bits` yields a word.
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
integer type containing both inclusive decimal endpoints, signed when
`low` is negative. Specify a third argument to select the representation.
The checker rejects empty intervals and intervals that exceed the chosen
type. Type identity includes both the interval and its representation.
The full interval of a fixed integer denotes that integer type.

[Nominal integer domains](#nominal-integer-domains) preserve a distinct type name.

When no typed input fixes a generic integer result, Vive takes its type
from the other integer operand, then the destination. Given
`fn id<T>(n:T):T => n` and `x:u8`,
`x +% id(1)?` wraps at eight bits. `x + id(u16(1))?` uses sixteen
bits. Use `id<word>(1)?` to request word arithmetic. The same rule
applies to comparisons, complements, selections and nested arithmetic.
A shift count has its own type.

A transparent parameter alias leaves this inference open. For
`type Same<T> = T` and
`fn add<T:integer>(a b:Same<T>):Same<T> => a +% b`,
`add(x,add(1,255)?)?` returns `x` because the inner sum wraps
at eight bits. An explicit `add<word>(1,255)?` instead gives the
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
original type. For a conversion that can refuse, use an explicit cast
or a checked record constructor.

In `x = T(f()?)`, the conversion supplies a missing result type to a
generic call. The assignment writes `x` only after the call and conversion
succeed. This rule also covers `word` and identity conversions. Edits
performed by `f` remain visible. To bind a fresh result promised on both
exits of `f`, use the direct assignment `x = f()?`.
[Integer example](../../core/tests/integration/integers/README.md)

A storage subscript accepts a signed integer. A negative completed
coordinate takes the existing refusal path before accessing storage.
For `i:i8`, `row[i + 1]` evaluates the addition at eight bits, including
its checked or wrapping policy. If `i` is −1, the resulting coordinate
is zero. Reads, writes and loans evaluate each coordinate once and
preserve effects completed before refusal.

When a logical call returns one fresh integer on success, its consumer
can widen the result. A fresh boolean result can also supply a word,
including through aliases. False yields zero and true yields one.
The call resolves its type arguments and finishes before the conversion.
If it refuses, the consumer makes no assignment.
This rule does not apply to a returned input or a result shared by both exits.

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
admits both 0 and 1. For `x:u8` equal to 255 and `on:bool` true,
`x +% on` yields 0 and `x +% word(on)` yields 256. A literal, a
comparison, a call result and a shared Boolean supply the same value.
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

In a logical procedure, `f32.from_bits(raw)?` and `f64.from_bits(raw)`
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
In `word(read_id(..)?)`, a fixed-width result is evaluated in its own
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
To complement a restricted value, convert it to a full integer type first.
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
  `words.total(input[first..last])?` requires `first <= last <= input.len`.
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
`x = add(x,y)?` after declaring the operation. The caller must satisfy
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
| Refusal | The caller receives the refusal results and any visible edits. A call with `?` propagates refusal through the active handler or the caller's refusal exit. |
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
**S-RESULT-001 through S-RESULT-005 - Invocation and stored results.** Postfix `?` responds to the callee's refusal. It leaves a successful result intact, including its tag and payload. To inspect an ordinary exit, write `match try`. To inspect an alternative of a stored value, match the value.

<!-- vive:check -->
```vive
variant Reply = Ok value:word | Err code:word derive copy forget

fn decide(n:word) -> result:Reply
  guard n != 0
  if n < 4
    return Reply.Err(4 - n)
  return Reply.Ok(n)

pub fn answer(n:word):word
  reply := decide(n)?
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

If the inferred type is a borrowed reference, slice or window, the expression can identify its lenders. For example, `fn tail(a b:bytes) => b[1..]` returns `bytes@b`. A conditional lists distinct lenders in arm order. A call maps the producer’s result origins to the corresponding arguments, so `fn relay(x y:bytes) => tail(y, x)?` returns `bytes@x`. An explicit result type without an origin uses the usual [header rule](#vc-005).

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
pub fn run(a b:i16):bool => earlier(a, b)?
```

For inputs of the same integer domain, `min` and `max` keep that type.
Equality, ordering and interval membership produce `bool`. The inclusive
test `value in low..=high` is false if the bounds are reversed.

#### Shipping an integer procedure in a package

<a id="s-infer-005"></a>
**S-INFER-005 - Required generic bodies.** An exported generic procedure uses the [checked package mechanism](../../core/design/packages.md). Its required body and inferred requirements MUST survive packing without optional summaries. The caller can specialize the archived procedure at a local nominal type without the original source file. Rebuilding the archive with a changed body MUST invalidate dependent instances even if the header is unchanged.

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

**S-OWNER-001 - Finalization.** The defining module determines which operation can dispose of a nominal resource. An implicit drop requires a disposer for every live field of a product and every possible alternative of a variant. An operation that can return an owned retry value or pending duty requires explicit handling of that exit. It cannot serve as an unconditional drop. See [native disposers](#keeping-a-host-allocation-alive) and [Core fault cleanup](../../core/spec/SPEC.md#disposal-and-fault-cleanup).

<a id="candidate-scope-cleanup"></a>
<a id="s-owner-012"></a>
<a id="s-owner-013"></a>
<a id="s-owner-014"></a>
<a id="s-owner-015"></a>
<a id="s-owner-016"></a>
**S-OWNER-012 through S-OWNER-016 - Lexical cleanup.** `using` registers disposal when initialization succeeds. `using on fail` registers disposal only on the refusal path. A scope exit closes the affected registrations in reverse order. An escaping fault closes plain registrations in each suspended caller before releasing its other retained owners. A loop transfer leaves only the scopes between the current statement and its target. End conflicting loans before releasing their backing. [Scoped disposal](#scoped-disposal) · [Refusal handlers](#release-owners-on-refusal)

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
such as `first(src[i..])?`.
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
read inputs, as in [`pick(flag, xs, xs, i)?`](../../core/tests/integration/source_forms/logical_calls/windows.py).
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

Given a result `pos:Pair@a&b` with fields `left right:Side`, `return Pair(Side(0), Side(1))` constructs the fresh positions at `a` and `b`. A record or sealed variant anchored directly to one view supplies its view to fresh nested positions of the same scope. For `sealed variant Step anchored bytes = Ready pos:Side | End`, a destination `step:Step@a` lets `return Ready(Side(0))` construct a `Side@a`. A moved position MUST retain its own view and match the destination field. A wrapper declared `via field` needs an explicit view of that field. The enclosed position can come directly from a call. Given `Outer anchored Root via data` and `fn at_data(part:&Data) -> p:Inner@part`, `return Outer(at_data(&root.data)?)` constructs an `Outer@root`. If `inner` is its nested field, `advance(&root.data, edit out.inner)?` passes it to `fn advance(part:&Data, edit p:Inner@part)`. The call opens `out` after the view becomes live and repacks it with the current child on success and refusal. A different field or parent MUST be rejected even if the types agree.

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

An indented logical call can use `scan(data[at,count])?` for a shared
byte input or `shade(edit packet.tags[0,n])?` for an edit. The second
coordinate is a byte count. The caller evaluates both coordinates in
argument order before lending storage.
For example, in `mark(rows[i].cells[..a], edit rows[i].cells[a,count(edit a)?])?`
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
For example, `count(data[a..b], edit data[b..], data[a,n])?` requires
`n ≤ b - a`. Leading readers at different offsets can share an
endpoint. For example, `count(edit data[b..], data[a..b], data[..b])?`
requires `a ≤ b ≤ data.len`. A cut of the form `data[b..b]` leaves
both adjacent ranges available. All leading readers must fit
within the prefix ending at the first writer. The tuple
`head mid tail := data[..=a], data[a..b], edit data[b..]`
requires `a < b ≤ data.len`. The readers both include element `a`.
Each range must fit its prefix before the callee or any worker starts.
In `write(edit data[a..b], data[b..], rows[i].cells[..])?`, the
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
`byte_split_mut(data, offset)?` returns the prefix and suffix
as two mutable byte loans. An offset beyond the end refuses the call.
Either loan may serve as the parent of another split or typed view.
[Borrow two writable regions](../../core/tests/integration/object_views/README.md#borrow-two-writable-regions)

When a function retains `edit owner:T` and borrows an allocation
inside it, `rows:mutview<E>@owner` ties the result to that owner.
The [Core origin rule](../../core/spec/SPEC.md#vc-005) follows
windows back to the original owner or a nested owning field.
Holding the result prevents the caller from moving or releasing
the owner. [Example and native interface](../../core/design/packages.md#return-views-of-an-owned-region)

With `T[]` inputs, `scan(data[0,2], data[2,n])?` lends two
read-only ranges of elements. The parent can be an array, buffer,
compaction cursor, reference to one of these, or another slice.
The caller evaluates the bounds in argument order, opens each range
with `slice.open` and propagates refusal before entry if any range
is invalid. The slices share the parent's storage. A result borrowed
from one of these slices keeps its backing live through the result's
last use. For example, `return select(rows[i..])?` can forward a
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
`scan(rows[i].samples, rows[i].samples[first,count])?` borrows the inline
array field directly. Each index is evaluated once per argument. Shared
byte and typed view inputs can also borrow the entire field. A slice
input such as `T[]` borrows `row.samples` even when the call infers
`T` from that field. If `row` is a local record value,
`tail(row.samples, change(edit row)?)?` sees the new contents when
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
length. For a computed place such as `rows[next()?].items[..]`, the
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
`row := selected([left right], i)?` builds the table in the caller's frame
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
`if first then tail(tail(src)?)? else data` can borrow from `src`
or `data`. Returning this choice requires both possible lenders.
A shared slice can also stay in the caller. For local word arrays and
`stay(s:word[]) -> part:word[]@s`, the choice
`if first then stay(a[i..])? else stay(b[..])?` checks `i` only on the
first arm. Both arrays stay borrowed until the slice's last use.
If one arm cuts a slice of octets and the other returns a shared
byte view, the choice uses the byte view’s layout in either order.
A literal can back a local shared window, including one selected
through nested cuts or calls. A result declared to borrow only
from a procedure input cannot return the literal-backed window.
For `type Data<F> = bytes`, `a:u8[4]` and `b:Data<f32>`,
`if first then a[..] else b` has type `bytes`. Reversing the
arms keeps `Data<f32>`. Binding the choice before a generic
call gives the same type as passing it directly. This also holds
for an editable window or layout. For example, `edit packet.bytes`
and `edit packet.bytes[..]` both supply a raw `mutbytes` arm.
For `type Raw<F> = view<u8>`, a choice between the places
`left:Raw<u32>` and `right:bytes` also has type `bytes`.
A nested `if first then left else left` still supplies a typed
octet view. The inner choice can also pair a typed view with
an octet sequence, or read a shared cut of an editable view.
Combining this view with `right` reads a byte as a `word`.
A fresh cut or layout selector can also open in the first arm’s
typed octet view. For example, `if first then left[..] else right.u16le`
yields a typed octet view. If an enclosing choice pairs this
view with `right`, its result is raw `bytes`. A first arm
that takes one or more cuts of an octet slice keeps the shared byte layout.
Two whole writable inputs of kinds `mutview<u8>` and
`mutbytes` give a fresh `mutbytes` descriptor. The typed arm
can itself choose between writable views.
For `row := if first then typed else raw`, `x := row[0]`
reads a `word`. If the byte is 255, `row[0] = x +% x` refuses
to store 510 and leaves 255 in place. Bind the same choice
with `row:mutview<u8> :=` to add as `u8` and store 254.
A writable first arm can give a fresh cut of a computed
view its destination. For editable `dst:mutbytes` and
`b c:mutview<u8>`, the choice
`if first then dst else (if next then b else c)[..]`
keeps the type of `dst`, including its alias arguments.
A write through the result updates only the selected input.
Putting that cut first opens it shared. A shared cut
cannot supply write permission.
If the first arm returns `Raw<u32>` from a procedure, that
result requires its exact view type. The choice keeps `Raw<u32>`.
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
`rows[first..stop][i].update(x)?`, the first input of the selected
method determines access to the row. For `Row_update(edit r:Row, x:word)`,
the caller opens an exclusive window and saves the index in the same
order as `Row_update(edit rows[first..stop][i], x)?`. An indexed layout
such as `.u16(order)[j]` selects a byte order only on byte storage.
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
window. In `mark(edit packet.data, edit packet.tags, i)?` the two edits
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

For `edit.call`, `split.call` and `ranges.call`, write the handler, store and coordinates explicitly. In `edit.call wire.extent box 0 wire.extent ?`, the first `wire.extent` names an imported handler. The last can read a grouped input with the same name. The store supplies the handler’s first resident or first two children. In the remaining places, `..` fills one contiguous sequence. It forwards required places by name and uses each optional scalar’s declared default, even if a local has the same name. Supply a position explicitly to override its default. A named frame occupies one position. A logical caller can infer a fresh output’s type from the store and the other inputs. An explicit destination can rename that output. In a fragment, forwarded names refer to the fragment’s inputs and locals. Pass a named frame to the fragment as a `syntax` argument.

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
Both take spaced operands and retain the seed. An invalid range leaves
the buffer untouched. In a logical statement or test, a visible
procedure with either name takes precedence even without parentheses.
A local named `buffer` selects method lookup. Use the SDK when that
receiver has no such method. Writing `buffer.fill(...)` or
`buffer.extend_to(...)` requires a procedure.
[Seed from a covered resident](examples/reserved-fill.vive).

Inside a `split.call` or `ranges.call` callback, `child[..]` lends the initialized range of a `mutslice<T>` as a shared `T[]`. A shorter window such as `child[lo..hi]` uses ordinary slice bounds relative to that child. Bind the window locally or pass it to a synchronous helper. A synchronous helper with one leading `edit part:mutslice<T>` parameter can edit the residents of `child[lo..hi]` through `visit(edit child[lo..hi])?`. The parent can also be a live `buffer<T>`. For two leading children, `visit(edit child[a..b], edit child[c..d])?` lends both windows in argument order. They MUST select the same parent and meet the bounds and separation rules of [Core range grants](../../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child). Invalid windows refuse during argument preparation, before an explicit handler branch or transfer of a taken input. In a full frame each window inherits its parameter's mode. A local window binding still lends a shared slice. For a helper that edits the shared slice descriptor, bind the window first and grant an edit of the local descriptor. The view borrows the backing buffer. End the view and its derived references before a conflicting write. A provider can swap two residents at indices relative to the same child. If either index is invalid, the swap refuses before moving either resident. Completed exchanges and swaps survive a later refusal. A callback may split one child again with a cut relative to that child's start. Both descendant loans stay inside the callback. [Nested split](../../core/spec/examples/storage-nested-split.vive)

A generic worker receiving `edit child[lo..hi]` matches the element type of the exclusive child. An element of type `u16` can widen a `u8` input that shares its type parameter.

Saving a call such as `visit(edit child[lo..hi])?` writes `window.call` with the computed offset and count. Reading the saved Core lends the same child and keeps the same refusal edge.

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

The checker can preserve a fact across a helper call when the checked body establishes it on the relevant exit. For example, `insert_or_default` starts with an empty sparse table. Its helper inspects the table through a joined worker and attempts an insertion. Every refusal path preserves the original table, so the caller can still insert the default into the known vacant slot. A write before refusal invalidates that inference, including with a warm package cache. Package admission uses bodies in the same unit. Optional optimization summaries from other units carry no additional typing authority. [Insertion with a fallback](../../core/tests/integration/typed_modules/frame.vive) · [Core validity models](../../core/spec/SPEC.md#vc-006)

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

Core spells the same bound `call.permit[write@0.file,sync@0.file]` before the callee and its arguments. Resolve the path after filling the frame and before capturing values. For `permit[sync@ctx.fd] invoke sync(ctx.fd, replace(edit ctx)?)?`, `ctx.fd` is the whole first input. The bound applies to the handle read before `replace` runs. The checker follows selected methods, callbacks and both exits. It rejects an unknown effect or resource and requires a worker-safe callee. For lock ordering, use the separate [deadlock check](#check-locks-joins-and-channels-for-deadlock).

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

A logical procedure can reserve its own result slot in a fixed `destinations<T>` arena. Given `out:&destinations<T>`, `slots.claim(ticket,out,i)?` returns `ticket:destination<T>@out` for one vacant index. A fresh ticket inherits the element type and the exact view in lexical scope. Pass that view with the ticket. Settle it with `slots.fill(out,ticket,item)` to move in the result, or `slots.cancel(out,ticket)` to return the slot to vacancy. Both consume the ticket. If an expression in `slots.fill(out, ticket, make()?)` fails before the fill, the handler still owns the ticket. It can fill the slot or cancel the reservation. After every loan has ended, the owner uses `slots.finish(results,pool)` to recover readable sparse storage. A fresh `results` has type `slots<T>`. [Core loan rule](../../core/spec/SPEC.md#vc-005) · [Reserve a result slot](../../core/std/sync.md#reserve-a-result-slot)

<a id="s-task-001"></a>
#### S-TASK-001 - Scoped calls and observation

A `scope` can start with one or more launches. Each `name := spawn f(inputs)?` binds an observation. An optional `foreground` call ends the launch list and runs on the calling thread. Ordinary statements following the list run after the join. Public callers need [spawn authority](#s-effect-001) for these launches. Without a launch, `scope` opens a lexical block with no `foreground` call or denial handler.

[Complete example](examples/tasks.vive)

```vive
fn square(x:word):word => x * x

pub fn norm3(a b c:word):word !{spawn}
  scope
    first := spawn square(a)?
    second := spawn square(b)?
    z := foreground square(c)?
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

**Results.** Use `await name` as an expression for one result. Bind several with `x,y := await name`, or write `return await name` when the whole tuple matches the return. To read a child’s result twice, bind it to a local once and use that local. Keep backticks around a quoted keyword or hyphenated child name. A standalone `await name` consumes the observation and drops its results. The foreground binds its results directly. For a worker with no results write `foreground f(inputs)?`. The [record example](../tests/concurrency/scopes/records.vive) matches ordinary worker errors separately from launch refusal.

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
installed file.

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

Set `contract = "api.json"` under `[package]` to pin selected public promises. A pinned `signature` MUST preserve the reviewed input group and its defaults. A pinned `template` MUST preserve the reviewed public fragment or declaration family, including its parameters, defaults, reported selections, block control, caller exits and referenced layouts. A pinned `type` MUST preserve the exported type, including resolved aliases, visible field names and order, constructor defaults, case payloads, reachable layouts and the `permissions` of types the caller cannot construct. Pinned `referencedTypes` MUST preserve the unnamed types of procedure slots even if those types gain public names. A replacement MUST preserve public labels and defaults, the declared frame, exact loan origins and exit duties. It may weaken its requirements or strengthen its guarantees. These promises cover generic requirements, permitted effects and provider authority. A stored owner’s inferred read permission survives an object-only import. A pinned permission must cover every type substitution it previously allowed. The editor and compiler enforce the same package contract. In a value-compatible frame with input `x` and fresh word output `y`, the exits `ok(x,y) err(x)` and `ok(=,y) err(=)` both retain `x`. A call can omit its ordinary refusal path only when every possible implementation permits it, including replacements for a default. [Package contracts](../../core/design/packages.md#pin-a-public-promise)

A reviewed type includes parameterized alias applications in readable
fields and reachable aliases. Inference can depend on the application
even when it expands to the same storage type.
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

A pinned `codes` MUST preserve the ordered member names and integer
values of a code family and the names and types of its attribute columns.
Attribute values can change. For `bytefields`, `type` MUST preserve the
extent, field names, offsets and byte formats. For a `packed` declaration
reachable through the pin, `packet` records each field’s format and
any fixed offset.

A pinned `table` MUST preserve the selected numeric table’s element type
and any offsets table and offset type. Scalar names and `Table::column`
labels select separate promises. A code family’s attributes belong to its
`codes` promise even when a numeric table shares the family name.
For a static table this pin MUST preserve
its column and row counts. Cell values are outside this promise.

Within a pinned template and its selection, expansion and input rows,
`constants`, `columnTypes`, `rowTypes`, `referencedTypes` and `referencedFrames`
may gain names. Every saved name MUST retain its complete value in
the same row. Removing new names from `references` MUST recover
the saved list in order, including repetitions. The rest of the
template MUST match the saved declaration.

For an integer parameter, the package contract records requirements on its type, carrier and bounds. The promise covers each distinct goal and the set of default selections it depends on. A replacement may relax a type requirement or limit it to fewer callers. A pinned integer or floating type already permits copying and forgetting. Integers are also keys, and every key supports ordering. The archive carries the generic body so a client can check each concrete instance, including instances at domains private to the client. [Inspect and pack an integer procedure](../design/private-domain-generics.md#import-an-integer-procedure)

An optional optimizer summary can say that an index fits a particular view and width on a named exit. A caller can reuse the fact only on that edge while the index and extent remain valid. The optimizer validates each proposed removal against the transformed access. Without a valid proof, the access keeps its ordinary check. Type admission is independent of these summaries. [Bounds checks in the optimizer](../../core/design/loop-optimizer.md#when-a-check-can-disappear)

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

An interface declares methods and associated types. The first input is `Self` or `&Self`. The receiver's module owns the implementation, or the interface's module does for a primitive receiver. Each implementation supplies every member exactly once. The receiver fixes the associated types in declaration order, including output types absent from the inputs. A transparent receiver alias fixes the same types. For example, if `Decode.get(x)?` yields a `u8`, `word(Decode.get(x)?)` widens that result after the call. After substitution, target and method must agree on types, by-value copying, both exit masks and loan origins. A method promising read access cannot select a target that needs edit access. Specialization checks the selected static requirements.

A concrete receiver supplies the associated types declared by its
implementation. For a `u16` result, `word(Read.get(&p)? +% 1)`
adds at that width before widening. With `methods Read.get`,
`word(p.get()? +% 1)` does the same.
[Executable cases](../../core/tests/integration/callable/check.py)

A receiver whose type is a procedure parameter stays
generic even if a nominal with the same name implements the interface.
If the operands and result leave an associated type open, supply the
type arguments in declaration order, beginning with `Self`.
For example, `Read.get<P,u16>(item)?` supplies `u16` for receiver `P`.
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

The caller writes `Accumulate.push(edit total,n)?`. Each receiver fixes
one associated-type tuple. With `import accumulate as lib`, write
`impl lib.Accumulate<word> for Total`. The binding refers to the defining
interface under every visible alias. Selecting `Accumulate as Writer` grants
`Writer.push`. If `bridge` re-exports `Accumulate as Writer`, then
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
under that Reader, `Reader.read(&r)?` supplies 5 and
`Reader.read(&r, 3)?` supplies 3.

A generic implementation such as `impl<T> Read<T> for Cell<T>` applies the receiver constructor to all implementation parameters in order. Associated types can depend on those parameters. Targets correspond by parameter position. Generic and concrete implementations must be disjoint. After alias resolution, sibling methods must agree on the receiver and associated-type domain. The interface query reports the ordered members and method families.

A receiver call `pair.advance(n)?` supplies `pair` as the first input. The file can select a declaration with `methods steps.increment as advance` or `methods Counter.advance` when `Counter` is an interface. A comma separates selections. Without `as`, the last component of the selected name becomes the method name. An unknown, inaccessible or repeated selection is an error at the directive, even if unused. The file that supplied the method name controls the selection. In a template, a literal `row.advance()` uses the template's selection even when the caller supplies `row`. Supplying `advance` through a syntax parameter uses the caller's selection. Forwarding or indexing the receiver preserves that choice. It takes precedence over any inherent method and fixes the declaration before type checking. An incompatible receiver is an error. [Selection proof](../../proofs/lean/ViveProofs/CoreSyntax/Import/Methods.lean) · [Imported receiver tests](../../core/tests/integration/packages/import_methods.py)

The file that supplied `row` also determines whether it is a module
qualifier. If the template imports `steps as row`, a literal
`row.advance()` requires an export from `steps`. If the template uses
a local receiver named `row`, an import with that qualifier in the
client leaves the receiver call unchanged.

Without a selection, a [dynamic receiver](#choosing-a-dynamic-implementation) or an interface-typed closure supplies the methods of its declared contract. A nominal type `Pair` can have an inherent procedure `Pair_advance` declared by its owner. A shared reference or transparent alias uses the same nominal identity. Re-exporting the type with `pub import layout (Pair as Row)` preserves its public inherent methods. A caller can use `row.advance(n)?` without a separate import of `Pair_advance`. If an inherent procedure is private, a literal method name supplied by its defining file can still call it from an exported template. A helper in the caller, a procedure named after an alias and an additional interface implementation cannot change this lookup. A module qualifier or a reserved instruction such as `owner.grow` keeps its meaning.

With `methods Accumulate.push`, a generic helper can write `state.push(n)?`. The qualified call is `Accumulate.push(edit state, n)?`. Explicit type arguments in `state.push<Total, word>(n)?` specialize the selected procedure. Otherwise Vive infers them from the receiver, its associated types and the arguments.

The receiver can be a named place or a path through fields and indexed elements. Parentheses distinguish a method from a field read. In `rows[next()?].advance(n)?`, the caller evaluates `next()?` once before `n`. An `edit` first input requests exclusive access. A shared reference input borrows the place or passes an existing shared reference through. Both obey the ordinary loan rules. To transfer the receiver, name the function and pass `move` explicitly. [Imported methods and returned loans](../../core/tests/integration/callable/client.vive)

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

A local `f := fn(x:word):word => x +% count` captures `count` at the function's declaration. The body can also be indented. Without a body, `x := fn`, `x:word := fn` and `x := fn(arg)?` read a place or call a procedure named `fn`. Read and edit captures refer to their original places even under shadowing. Passing `edit counts.hits` in a local function requires edit access to the captured record `counts`. A consuming use transfers the capture at declaration and consumes it on invocation. These uses include matching an owned variant and unpacking an owned record. `move fn` transfers every capture at declaration. The compiler lifts the body to a private worker with ordinary call and loan checks.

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

Given `read := fn => &n`, `read()?` lends the original place `n`. With
`read := move fn => &n`, the loan comes from the transferred value.
For `relay := fn => read()?`, inference follows the places bound by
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
`using on fail task:Read := fn` registers cleanup only on refusal.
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
  return checked_amount(row.detail)?
```

`row := group.rows[index]` lends a row to the caller. An index outside `group.rows.len` refuses. `checked_amount` reads a nested field. Both exits publish `amount` because the assignment precedes the guard and the signature includes `amount` on both sides of `!`. The `ready` field selects the exit. The caller returns the amount on success and propagates refusal without publishing it. A comparison such as `row.label == needle` uses the complete byte strings, including embedded zeros. [Declarations](../../core/tests/integration/checked_optimizer/member_fields.vive) · [Caller](../../core/tests/integration/checked_optimizer/members.vive)

In a logical procedure, `view row := group.rows[index]` and
`view rows:Row[] := group.rows` each bind one host descriptor. The
optional `view` marker requires a host record or a host slice. A field
or element supplies its written type arguments to a call, even when
the host layout omits them. An unannotated binding keeps those arguments.
A declaration reads its initializer at that point in the procedure.
If `view` names the first of two destinations, write a comma as in
`view, size := pair()?`. To initialize both names from one typed value,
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
    left := spawn zero_window(edit values[..cut])?
    foreground zero_window(edit values[cut..])?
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
the entry can test `mode` and call `queue_length(edit state)?`.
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

Diagnostics identify an originating source span, rule/contract ID, relevant prior declaration/transition and a stable error category. Surface token errors use the lexical source site, including its column before static blocks are dedented. Generated Core errors are mapped back to the Surface operation and preserved as diagnostic detail. A suggestion is not an automatic semantic change. Structured edits must preserve comments, names, visibility and the canonical source meaning.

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
``expand layout.`count-rows`(row)``. A visible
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
storage lives for the call. A fresh reference or slice cannot be published
as a JSON result.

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
