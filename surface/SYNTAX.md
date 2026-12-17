# Reading Surface source

Declare a function with `fn` and indent its body. Its signature says what the caller supplies, what the function can change and what it returns on each exit. Use `pub fn` for a function callers can import. Start imports and declarations in column 1. Separate statements with a line break. Start an indented block farther right than its header. You can run a file directly and use the same declarations in a package.

Start with the [quick start](README.md#start-here) to build the tools, then run the examples below from the repository root. For the full grammar and rules, use the [Surface specification](spec/SPEC.md) or its [browser edition](spec/SPEC.html).

## Choose how much syntax to read

Start with the smallest set that covers the change. These are reading
paths through one language, not compiler modes.

1. **Everyday functions.** Start with the [packet reader](spec/SPEC.md#a-complete-source-example).
   Put `module` first if present. Prefer `fn name(x y:word, limit:u8):word`
   for grouped inputs. Keep a type argument attached to its name, as in
   `first<u8>(rows)?`. Use `:=` to introduce and `=` to update. Choose
   arithmetic at the operation, before widening its result. A successful
   `?` can still deliver an [error variant](spec/SPEC.md#vc-003).
2. **Shared contracts and owners.** Read the [call rules](spec/SPEC.md#resolved-frame-calls)
   and [loan origins](spec/SPEC.md#vc-005). Use `edit` for changes and
   `move` for transfers. Separate mode groups with commas. On refusal,
   separate returned places from fresh outputs: `! job, reason:word`.
   Prefer `match try` when a refused operation returns an owner.
3. **Physical frames and host boundaries.** Use [physical procedures](spec/SPEC.md#physical-frame-procedures)
   when the caller must name vacant destinations or share slots between
   exits. Prefer `invoke bump(n => saved, step)?` to the space-separated
   form, which requires `n=>saved` to stay together. Check [host admission](spec/SPEC.md#vc-013)
   separately from source admission.

For a forwarding edit, write out the selected places first. In
`request(..packet, limit: limit)?` the override reads the local `limit`.
Other matching fields come from `packet`. If `packet` selects an
unreadable child field, an optional input keeps its default. An
override that edits `packet` can change a later field read. For
packed data distinguish `src.u32be[i]` (cell) from `src.u32be[@i]`
(byte). Test a nonzero unaligned offset and a short view.

## Reuse a declaration

| If you keep writing… | Try |
| --- | --- |
| The same argument list at each call | [Forward by name](#forward-arguments-by-name) with `..` or `..row`. Use `..0` for fresh zeros of the declared input types. |
| The same integer at the end of most calls | [Give the input a default](#pass-positional-values) |
| The same field value in most constructors | [Give the field a default](#give-record-fields-a-default) |
| The same trailing values in every return | [Give the result group a default](#give-success-results-a-default) |
| Several early returns for one value | [Write the conditions in order](#return-one-value) and end with the fallback |
| The same calculation for several destinations | [Supply one column of operands](#bind-and-return-several-results) with `each [x y z]` |
| The same index in several collections | [Visit them together](#visit-a-collection) with `for x y place z in left right dst`. The body decides when to read or write `z`. |
| A separate loop for the last few elements | [Visit chunks](../core/std/borrowed-iteration.md#compare-aligned-chunks) and use the count of active elements in each one. |
| The same fields in different orders | [Read a named tuple](#bind-and-return-several-results) or [construct a record](#construct-records-from-named-inputs) |
| An argument list copied from a nested record | [Select its fields](#declare-a-record-layout) with `bounds(*):Span`, then forward them from `..page`. |
| The same parameter modes on several procedures | [Declare a shared signature](#share-a-signature-across-procedures) |
| Casts at each field, argument or result | [Let the destination widen the value](#widen-a-value-and-keep-the-original-arithmetic) |
| A separate mask or shift for each integer or float format | [Use the type’s bit layout](#compute-with-a-types-bit-layout) |
| One operation for each field or case | [Visit the fields](#visit-and-copy-record-fields) or [generate match arms](#generate-match-arms) |
| A list of variants at several declarations | [Name the rows](#share-rows-in-static-loops) and [generate declarations and calls from them](../core/design/packages.md#generate-declarations-and-calls-from-the-same-rows) |
| The same test for several inputs | [Combine the tests](#test-several-inputs) with `all [a b c]` or `any [a b c]` |
| A lookup for each named code | [Read a column on the member](#read-code-columns) with `IOAction::Scan.cost` |
| A hand-built table of numbers or records | [Compute its entries during the build](../core/design/packages.md#tabulate-an-indexed-value) with `tabulate Family::*.len`. |
| Offsets, lengths and shifts for every field in a binary format | [Name the packed layout](#read-or-edit-packed-fields-in-place) and traverse a window of its fields |
| The same layout in two languages | [Read a shared table](#read-a-table-shared-with-native-code) or [compute a native row size](#find-the-size-of-a-native-row) |
| A callback that takes or returns a struct | [Pass a public C product by value](../core/design/packages.md#call-a-c-function-supplied-at-runtime) |
| A wrapper to pass several views through one C context pointer | [Name the borrowed inputs](../core/tests/integration/foreign_callback/loans.vive) in `via add_weight(weights, dst)`. |
| A C wrapper just to collect results through pointers | [Bind the header directly](../core/design/packages.md#call-a-function-or-macro-from-an-existing-c-header) with `out:` and `inout:` |

Choose `..` when names describe the relationship. Keep an explicit list when
order or membership is part of an external format.

To reuse a whole algorithm, start with a [generic procedure](../core/std/swap.vive)
when only the input types vary. A family can also vary the operation.
For example, [`ViewFold`](../core/std/README.md#reduce-a-view-to-one-value)
walks a typed view and combines each item with the running result.
Use a [fragment](../core/std/record_fields.vive) for statements that must
work on the caller's own places. [Ordinary inputs](#capture-a-value-in-a-fragment)
evaluate once. Use `place` to update a caller's place and `syntax`
when the body decides whether to evaluate an expression.
For example, [`expand EnsureState state (new_queue()?)`](../core/design/packages.md#keep-private-state-between-c-or-c-calls)
creates a queue only when the handle is empty.

## Read a value function

In the [signed difference example](spec/examples/value-widths.vive),
`a b:u8` gives both parameters the same type. The result type is
`i16`. A single expression after `=>` supplies the result.

<!-- vive:check -->
```vive
pub fn difference(a b:u8):i16 => i16(a) - i16(b)
```

A private expression can [supply its result type](spec/SPEC.md#s-infer-004).
Without a place default, `fn next(n:u8) => n +% 1` returns a byte.
`fn tail(a b:bytes) => b[1..]` returns `bytes@b`.
A public header names the type, here `i16`, or uses an enclosing default.

`true` and `false` are Boolean literals, including in call arguments.
If an interface requires a place with either name, quote it with backticks
when declaring or reading it. In `` fn read(`true`:word):word => `true` ``,
the input label is `true`, so `read(true: 9)?` returns 9.
Inside a fragment, `` `true` := 9 `` binds a private place.
`guard true` tests the literal and `` dst = `true` `` stores 9.
Keep the quotes in statements too. For example,
`` read `out-bytes`[0] u8(start) `` reads one byte into `start`.

For a longer body, put the statements on indented lines.
This definition produces the same result.

<!-- vive:check -->
```vive
pub fn difference(a b:u8):i16
  left := i16(a)
  right := i16(b)
  return left - right
```

The conversions happen before subtraction. Two bytes can differ by
as much as 255 in either direction, so the signed result fits.
For inputs 4 and 254, the following command returns −250.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/value-widths.vive difference 4 254
```

```json
{"status":"ok","result":-250}
```

To use the result in another function, write `delta := difference(x, y)?`.
The question mark propagates a refusal to the enclosing handler.
To name the output in the signature, replace `):i16` with
`) -> delta:i16`.

### Infer private parameter and result types

`left := i16(a)` introduces an `i16` local. A call can supply a
local's type in the same way. Write an explicit type in a helper's
signature when the choice of type or output label matters to its callers.
A [shared signature](#share-a-signature-across-procedures) can supply
the same roles and types to several functions.

Use a qualified constructor such as `Choice.Item(n)` when the new
local has no declared variant type. The type and tag travel together.
Adding a private tag named `Item` to an imported file cannot change
which variant this constructs.

## Read both exits of a procedure

You can wrap the inputs of a `proc` or `method` inside parentheses.
In a Core procedure, you can also wrap a group such as
`(write 0 1 store 0 7)` across lines. A line break inside the
parentheses separates words. Keep the following clause on the same
line as the closing `)`.

A *place* is a typed location that can hold a value or be vacant. The signature describes its state at entry and on each exit. Consider `pair` in the [logical call examples](../core/tests/integration/source_forms/logical_calls.vive). The file sets the default place type to `word`.

<!-- vive:check -->
```vive
places: word

pub proc pair(low?, val x, high?) -> low high ! low high
  low = x
  high = x +% 1
  guard x < 8
```

| Where | What the caller knows |
| --- | --- |
| Entry | `low` and `high` are vacant. `val x` supplies a word by value. |
| Success (`->`) | Both outputs are live. At `x = 7`, they hold 7 and 8. |
| Refusal (`!`) | Both outputs are also live because the assignments precede the guard. At `x = 8`, they hold 8 and 9. |

A [public caller that can launch workers](../core/std/sync.md#join-two-calls)
also needs `!{spawn}`. Write it after both exits. In `! left, right !{spawn}`,
the names describe custody on refusal and the braces grant launch authority.

`+%` wraps on overflow. `guard` takes the refusal path when its condition is false. In the same file, `observe` uses `first, second = pair(..)?` to bind the outputs under local names and propagate refusal. Here `..` supplies the input by name. After a call, `?` propagates refusal. After a slot name, as in `low?`, it marks that slot vacant at entry. The [native caller test](../core/tests/integration/source_forms/logical_calls/native_calls.py) reads both outputs on each exit.

In a logical signature, `view x:word` and `x:word` both give read access
to one word. Use `view x` to read a place whose role would normally
allow edits. For a borrowed host schema, `view row:Row` keeps the host
type of `row`. To name the input itself `view`, write `view:Row`.

You can keep `?` when a helper has no refusal path. In
[`adjacent`](../core/tests/integration/source_forms/propagate.vive),
`left` is already initialized when `next_entry(n)?` calls `advance(n)?`.
The checker follows both calls to a wrapping addition. This also works
if `advance` comes from a package whose checked interface says it
cannot refuse. If you add a guard to `advance`, the outer caller
must handle refusal or delay initializing `left`. The
[package edit test](../core/tests/integration/packages/plan_values.py)
shows how changing the dependency affects a cached caller.

Write `-> low high:u8 count:word ! count tag code:u8` for two bytes
and a word on success. Refusal returns the same word `count` and two new
bytes, `tag` and `code`. Earlier declared names keep their types on
refusal. Under `places: word`, write `! tag, code:u8` if a fresh `tag`
should take the default word type.

Inside parentheses you can write `fn mix(x:u8 y z:word=1)`. The byte
is required. Both `mix(b)?` and `invoke mix(b)?` pass one for each word.
If a result place follows the optional inputs, name it to skip them.
A type, default, field selection
or signature splice ends an input group. Keep a comma to end an untyped
group or before `&role`. See the [integer decoder](../core/std/leb128_read.vive).

A mode applies to the whole group. Without a type annotation, each name
keeps its own default type. In the [bit writer](../core/std/bit_writer.vive),
`fn bits_write dst edit pos, width value` retains the `dst:mutbytes`
descriptor and updates the word cursor `pos`. The comma ends the edited
group, so `width` and `value` are read-only.

Without parentheses, write `fn add x:word step:word=1 -> sum:word => x +% step`.
`add(5)?` returns 6. The [bitmap operations](../core/std/bitmap.vive)
declare an optional input before `=>`.

The same defaults work in C bindings. With
`extern c fn add(x:word step:word=1):word = add_step`, `add(x)?`
passes both `x` and one to `add_step`. See the
[typed provider and C client](../core/tests/integration/object_providers/README.md).

### Give success results a default

Put related results in the final group of the signature. For example,
the usual shape in this decoder has zero width and flags.

<!-- vive:check -->
```vive
places: word
fn decode tag -> kind, width flags=0
  if tag == 1 return 5
  if tag == 2 return 7 32
  return 7 32 1
```

A caller always receives three words. The first branch returns `5 0 0`,
the second `7 32 0` and the last `7 32 1`. You can omit any trailing
values covered by the default.
Each group after the first may have its own default. With
`-> kind, width=8, flags=0`, returning `5` gives `5 8 0`. After the first
defaulted group, every remaining result needs a default. Each default
must fit the types of all names in its group. Vive
checks the resolved types even if you supply every result explicitly.
A bare `return` publishes the slots already assigned. A refusal
uses only the `!` outputs. An explicit `..0` keeps its usual meaning,
including when it constructs one aggregate.

### Pass positional values

Inside a logical procedure, spaces can separate names, literals and
simple indexed paths in a call or constructor. Here the two constructor
fields become the two inputs of the tested call.

<!-- vive:check -->
```vive
places: word
record Point repr C x y:word derive copy forget
fn ordered x y
  guard x < y
pub fn width low high -> size
  p := Point(low high)
  if try ordered(p.x p.y)
    return p.y - p.x
  return 0
```

`width(2 7)` returns 5. With `width(7 2)`, the test refuses and
the caller returns 0. A leading `edit` or `move` applies to every
place in its group. For example, `` bump(edit row.x `if`)? `` edits
both places. You can quote an index or the field it selects, as in
`` digits(cells[`if`].`view` other)? ``. A group inside a fragment can
also use its private places.
Use a comma when changing modes or including an expression,
as in `update(edit buffer, start stop, x + 1)?`. In `max(x -y, 0)`
the subtraction forms one argument. Within parentheses you can continue
a call or a constructor on the next line. A nested group can wrap too.

```vive
  update(edit buffer, start stop,
    min(limit, x + 1))?
```

In an indented call statement, `advance edit dst count ?` means
`advance(edit dst, count)?`. Each mode applies to one visible place.
Repeat it for another owner, as in `if try choose move left move right key`.
Keep a borrow together as `&src`. [Examples with both exits](../core/tests/integration/source_forms/frame_places.py)

A newline ends each statement. The header `pub fn width` exports
the procedure. `fn ordered` declares a helper local to this file.
If a qualified call such as `math.ordered(x, y)?` names a private
helper, the diagnostic points to its declaration. Call a public
wrapper from the importing file.

Quote a procedure whose name matches an instruction in a statement
or test, as in `` `set`(dst, n)? ``. In expressions, `lane.avg(n, 3, 8)`
computes a packed average without capturing a place named `lane`.
To call `avg` through a module or receiver
named `lane`, write `` lane.`avg`(n, 3, 8)? ``. The same rule keeps
`T.from_bits(n)` available for scalar types. It reserves `owner.new(n)?`,
`owner.from(x, y)?`, `buffer.init<T>(n)?` and `slots.init<T>(n)?`
for allocations. Omit `<T>` when the destination or parameter supplies it.
Use word expressions in parenthesized storage instructions. For example,
`slots.move(rows, i, rows, i + 1)?` moves the item at `i` to `i + 1`
if that slot is vacant. The caller evaluates each word once from left
to right before the instruction. For a byte layout named `Header`,
`Header.extent` gives its size in bytes. If that path names a slot or
a visible record field, the slot or field wins, including in a family.
In an instruction body, pass each caller place to the fragment.
For `call first {src}[{start},1] {dst} ?`, declare `syntax src`,
`syntax start` and `syntax dst`. Supply all three to `expand`.
For `return {dst} Hit {src}`, supply the destination and payload.
The case name `Hit` stays literal. Pass quoted `match call` operands
as inputs too.
Pass a caller’s record to access its fields. A literal
`Header.extent` in that fragment still selects its own layout. Use a
different import alias to read the layout in the caller. Name the destinations, stores
and layout selectors. In a fragment, `read.place(out, row, tag)`
selects the field named `tag`, even if a place input is also named
`tag`. If a fragment passes `tag` to a helper’s `syntax {key}`,
`row.{key}` selects `row.tag` even when the caller named the place
`out`. This also works for type properties in a static binding or
loop. Put backticks around a hyphenated place name in a value input.

Write `array.fill(cells, 11)` or `buffer.repeat(rows, n, Pair(7, 9))?`
to fill storage with copies. Its element type determines how to read
the seed. The caller evaluates the seed once, after any count.

Use `view.write(rows, i, Pair(7, 9))?` to write a value of the
view's element type. The caller reads `i` before preparing the value.
In `if try slice.find_byte(at, part, u8(n)?)`, an absent byte takes
the false branch. An out-of-range `n` propagates failure before the
search. Use `slice.rfind_byte` for the last occurrence.

Pass a range directly to a query or copy. For example,
`slice.find_byte(at, keys[start..], 42)?` gives the index within
the range. The query can introduce `at` as a word. Use
`buffer.extend_from_slice(dst, rows[..n])?` to append the first
`n` elements of a separate sequence.

Use `buffer.put(dst, owner.from(x)?)?` to append a computed offer, or
`slots.put(dst, i, item)?` to fill a vacant slot. Refusal keeps a named
offer and disposes of a temporary. `buffer.put(dst, dst.len)?` appends
the previous length. A product field named `len` remains a named offer.
`prefix.put(cur, item)?` appends to an array prefix.
`slots.fill(out, ticket, item)` settles a reservation.
Both accept computed offers.
The reserved expressions `buffer.take(dst)?` and `slots.take(dst, i)?`
return the removed item. Use `using job := buffer.take(jobs)?` to keep
a popped owner until scope exit.

On a compaction cursor, `compact.next(cur)?` takes the unread front
and `compact.next_back(cur)?` takes the unread back. Only the front
opens a hole. `compact.keep(cur, item)?` fills the first hole and
accepts a computed offer. `compact.last(cur)?` lends the last kept
item even when `cur` is a shared reference. End this loan
before changing the cursor.
[Examples](../core/tests/integration/source_forms/logical_calls/places.py)

If an import and a mutable byte view share a name, `buf.write(at, src)?`
uses the module. Rename the import with `as` to write through the view.
[Examples](../core/tests/integration/source_forms/logical_calls/members.py)

A signature can give read or `val` integer inputs a default.
In `fn fault(kind:word, detail:word=0)`, a call to
`fault(kind)?` supplies zero for the detail. Use `fault(kind, pc)?`
to include a location. A group such as `low high:u8=u8.max` supplies
255 for each omitted value. `fault(..)?` takes `kind` from the caller and
uses zero for `detail`. If the record or input group `p` contains
only `kind`, `fault(..p)?` uses that same default.
`fault(..p, detail: pc)?` overrides it. For a single named result, a binding
such as `sold = quote(..)?` selects the logical inputs and their defaults.
A physical invocation supplies its full frame. In an indented `proc` with explicit exit masks,
`(val x y:word, low? high?:word)` passes two words by value and
reserves two vacant words. Keep the comma between groups and put
`?` on each vacant typed slot. A bare name on its own reserves an
untyped slot. In `(out, view n:word) ok(=, out:word) err(=)`, success
fills `out` with a word. `view x y:word` requires the procedure and
its callees to leave both input words unwritten. Use `edit state:State`
to update a retained object in the caller’s storage.
With `ok(=, low, high) err(=, low)`, assign `low, high = x, y` and
`return`. To refuse, write `low = 7` then `fail`.
Both exits keep live inputs. Refusal leaves `high` vacant. Use `ok()` or
`err()` when the corresponding exit keeps no slots live.
Given `signature Inputs(x:word, edit pos:word)`, write
`proc step(..Inputs, %Stage)` to keep `x` read-only and edit `pos`.
With masks or states, use flat input names without `take` and pass every slot.
Declare `frame Quote item:word shipping:word` to pass both places as
`%Quote`. Indent any `state` or `expose` clauses under the header.
A grant or frame state can share the list, as in
[`(edit n:word, @tx, %Message.empty)`](../core/spec/examples/typed-grants.vive).
[Physical frame example](spec/SPEC.md#physical-frame-procedures)

In a logical call, you can name inputs after any positional inputs.
Write each name once, in declaration order. With
`fn price(seed:word, fee:word=7, scale:word=2)`,
`price(seed, scale: 5)?` uses a fee of 7 even if the caller has a local
`fee`. Write `price(.., fee: fee, scale: 5)?` to use that local.
A required input can follow a default, including one from a signature
splice. For `fn charge(fee:word=7, edit total:word)`, write
`charge(total: edit sum)?` or supply both positions with
`charge(7, edit sum)?`. Positional inputs never skip a slot.

For `fn quote(..price:Rate)` with required `base` and optional `fee`,
`quote(..)?` reads `price.base` and uses the default for `fee`.
The caller can declare `price` as an input group or a local record.
`quote(..order)?` instead selects `order.price.base` and, when
present, `order.price.fee`.

### Give record fields a default

A `record` or `resource` can declare the usual value of an
integer field. Here `stride` defaults to one for a contiguous span.
The caller supplies `first` and names `count` after the omitted field.

<!-- vive:check -->
```vive
places: word
record Span<T> repr C first:T stride:word=1 count:word derive copy forget

pub fn end_at(first n):word
  span := Span<word>(first, count: n)
  return span.first +% span.count *% span.stride
```

`end_at(10 3)` returns 13. To choose stride two, construct
`Span<word>(first, 2, n)`. After a positional prefix, supply named
fields in declaration order. This also works when every field is
required, as in `Bounds(start, stop: limit)`. Every omitted field needs a declared
default. A field default such as `initial:word=u16.max` supplies
65535. Its value must fit the field's integer domain at the
declaration. In `Span<T>`, `stride` has the known `word` domain, and
`first` stays required because `T` is unconstrained.

Quote a name that would otherwise start a marker or a permissions clause.
In ``record Flags read `read` `derive` end:word``, all three fields are readable words.

A group shares its default. Given `record Cursor repr C index offset:word=0 derive copy forget`,
write `Cursor()` or `cursor:Cursor := .()` to start with both fields
zero. `Cursor(..row)` takes each field from `row` if present.
Missing fields use their defaults. `Cursor(..0)` explicitly supplies
zeros even when the declaration gives other defaults.

### Forward arguments by name

A standalone logical call such as `add_to(.., word(n), field.x)?`
forwards required names, including edits and borrows, then
evaluates the supplied arguments. Write `item: move item` to transfer
an existing place. For a procedure with only inputs,
the short call can widen a value or read a field before its owner is
edited. For example, these two calls have the same meaning.

```vive
advance(edit clock, clock.tick)?
advance(.., clock.tick)?
```

Here the declaration is `fn advance(edit clock:Clock, previous:word)`.
The gap supplies `edit clock`. Write `invoke` when you want to pass
physical places, including destinations. `invoke step()?` supplies no
places. The same rule applies to each arm of `invoke parallel`.
If `step` declares a storage group `%State`, pass it with
`invoke step(%State)?` or forward it with `invoke step(..)?`.
You can also supply its individual places on either side of a gap.
Count every member, including any vacant destination.
To pass the group through a fragment, declare `syntax members`, pass
`%State` to `expand` and write `invoke step(members)?` in the fragment.
[Forwarding rules](spec/SPEC.md#physical-frame-procedures)
and [examples](../core/tests/integration/source_forms/frame_places.py)

For a call you have already written,
[`vive inspect FILE PROCEDURE line:N --shorten`](../core/design/checked-declarations.md#inspect-a-call)
tries a shorter argument list in memory. Look for `shorter` in the
report. The suggestion appears only if the checked procedure stays
the same. Review the proposed line before applying it.

For `fn count(data:&buffer<u8>, limit:word) -> n:word`,
`count(..packet, limit)?` borrows `&packet.data` before evaluating
`limit`. The same rule applies to `count(..)` when `data` is a local
owner or an opened field. An existing reference passes through unchanged.

`count(..packet)?` uses `packet.data` and `packet.limit`, including
[selected nested fields](#declare-a-record-layout). Write
`count(..packet, limit: limit)?` to use the local `limit`. A missing
required field needs an explicit argument.
To bind the physical output of the same call, write
`invoke count(..packet, result)?`. A record or literal range supplies
live inputs. Pass a destination after the range or name it as an override.
For an editable scalar slot in a physical `proc`, `out := f(x)?` passes
the value. Use `out := f(edit x)?` or `invoke f(x, out)?` to let the
worker change `x`. For an `edit` word input, `invoke f(word.max, out)?`
passes the largest word if Core verifies read-only use of that slot.
Use `invoke f(x => saved, out)?` to preserve `x` and publish the
worker’s final word into `saved` on success. Refusal leaves `saved`
unchanged. Both `saved` and `out` can be fresh names.
For a read or `val` scalar, `invoke read(pair.x, pair.y, out)?`
can read both fields while a shared reference to `pair.y` is live.
For a record, variant or fixed array, an ordinary read of a field sees
its contents when the callee starts. Use `val` on the parameter to
retain its value before later arguments edit that field. This also
applies to a field supplied by `..packet`.
In an expression call with a parameter of type `&Row`, `packet.row`
lends a copy of the field value. Write `&packet.row` to lend the
original field.

Ranges and overrides with simple values can share a group. For example,
`count(.. limit: n)?` forwards the local `data` and supplies `n` for
`limit`. In `count(.. packet limit: n)?`, the space after `..` still
belongs to the projection from `packet.data`. To follow the bare range
with a positional value, write `count(.., n)?`. Use commas around
compound operands, as in `count(..packet, limit: n + 1)?`.

For two signature groups, write `score(..a ..b)?` or
`score(..a, ..b)?`. The space before `..b` starts a new operand.
If a function declares `..price:Rate`, a record range `..order`
supplies `price.base` from `order.price.base`. Use
`charge(..order, price.fee: 4)?` to override one member.

To pass the same literal to several inputs, write `..3` or `..0`.
For a method with four scalar inputs, `pair.score(..3 5)?` means
`pair.score(3, 3, 3, 5)?`. Vive checks each `3` against its own
input type. Use a named argument to override a position.

For a `val` or `take` input, `..0` can construct a fresh value of
the inferred type. Given `rows:slots<buffer<u8>>`, for example,
`state_install(edit rows, ..0)?` installs an empty buffer in slot zero.
If a later input refuses, the caller drops any fresh owners it staged.
Spell out edits and moves of existing places. Even if a local is named
`edit`, `f(edit x)?` edits `x`. Write `f(edit, x)?` to pass two places.
The same rule applies to `move`. Primitives such as `set` take bare
operands. Write `set(out, moveq)` to read the place `moveq`.
See the [worked calls](../core/tests/integration/source_forms/logical_calls/arguments.py).

### Read part of a call result

When a call returns a record or a view, you can select the part you
need immediately. For example, `advance(edit clock)?.value` reads one
field on success. `lend(samples)?[i]` reads a cell with the element
type of the returned view. The call runs once. On refusal, `?`
transfers control before the selected read.

Arguments evaluate from left to right. In
`digits(clock, advance(edit clock)?.value, clock)?`, the first and
last inputs see the clock before and after the edit. This also applies
if you name its type with `type Tick = word`, pass it through a generic
procedure, or change a slice boundary in a later argument. A record
passed by `val` also keeps its earlier field values. For example, in
`combine(p, row.u16be[offset +% reset(edit p, edit row)?])?`, a `val value:Item`
parameter gets the original `p`. The packed read uses the original fixed
array. The caller keeps the changes from
`reset`, even when the [index has many terms](../core/tests/integration/source_forms/logical_calls/declarations.py).
In `tick(clock, edit clock)?` the first input keeps the scalar value
while the worker edits its place. A lexical worker that captures and
edits `clock` can receive its current value with `tick(clock)?`.
When an edit requires saving a generic value, Vive infers that its type
must support copying. If it owns storage and you want to pass its
updated contents, finish the edit first. Other inputs can still borrow
their owners.
A borrowed result still
borrows its original storage. If you need to move or dispose of an
owner after the read, give the result a name.
[Worked examples](../core/tests/integration/source_forms/logical_calls/arguments.py)

`sourceFramed` traces the producer at the position of its operand,
including nested expressions, an indexed read and a loan such as
`&borrow(&packet)?.field`. When a call consumes a window on a
returned view, the proof follows the successful producer and the
value it supplied to that window. Check the first unsupported site
with `vive coverage`.

### Name a place and choose its lifetime

Use `place lane = lane0` to give a whole place a local name. Reads,
edits and moves through `lane` use the original `lane0`, even if a
nested declaration shadows that name. The same syntax can bind
fields. For example, suppose `meter.counter`
has fields `total` and `step`, and `advance` takes `edit total, step`.

```vive
place meter.counter(..), values = meter.samples, meter.count
step = input
if try invoke advance(..)
  values[count] = total
  count += 1
```

`place meter.counter(..)` gives each direct field its own name.
`meter.count` introduces `count`. `values = meter.samples` chooses
a different name. Each access uses the original record, so a call can
see and update the live fields even if it refuses. The declaration
itself makes no copy and takes no loan. [Run both outcomes](../core/tests/integration/source_forms/live_fields.vive).

Use `count += step` to add to a writable place. For example,
[`bump`](../core/tests/integration/typed_modules/store.vive)
uses `revision +%= 1` to wrap an unsigned increment.

Use `count++` to add one or `count--` to subtract one. Both are statements.
For example, `slots[next(edit cursor)?].count++` calls `next` once and
increments the selected field under the current arithmetic mode.

Use `peak .= max(ready)` to write `peak = max(peak ready)`. The current
value is the first input of the direct call, followed by the written inputs.
For example, `meter.peak .= offer(sample(edit meter)?, limit)?` reads
`meter.peak` before sampling. If `offer` refuses, the assignment propagates
that refusal and keeps edits performed by `sample`. Each index in the
destination is evaluated once before the
call. The read and write use that same index.

Use `place meter.counter(total step)` to name just those two fields. The same
selection works on a row of a collection. With records containing `low`,
`high` and `extra`, you can write

```vive
place cells[i](low high)
i += 1
low = 7
high = low + 2
```

If `i` started at zero, the writes set `cells[0].low` to 7 and `cells[0].high`
to 9. Use `place pending = cells[i]` to name the row itself, or
`place cells[i].low` to name one field. A local declaration evaluates each
index expression once, from left to right. Each use checks the current
collection at that position, so the name follows a replacement moved
into `cells`. In a scope with its own `i` or `cells`, `low += 1`
still reads and updates the selected outer cell. A procedure header accepts
a literal or a named word.

The row name also exposes the fields its type selects. For example, if
`Window` selects `first` from `span`, a `place row = windows[i]`
lets you call `row.first.bump()?` on `windows[i].span.first` at the
captured position.

With [byte layouts](../core/std/byte_layouts.vive) imported, use
`place next = data.LE16[i + 1]` to name the next 16-bit cell.
`data.u16le[i + 1]` selects the same cell. Use
`place next = data.u16le[@i + 1]` to start one **byte** past offset `i`.
See [worked examples](../core/tests/integration/source_forms/logical_calls/places.py).

To pass a different step without writing `meter.counter.step`, use
`if try invoke advance(.., step: 1)`. In a frame call to a visible
procedure, put the overrides immediately after `..` in declaration
order. You can rename an output on either exit the same way.
You can also name trailing operands without `..`. Supply every destination.
For `fn read(x:word, scale:word=2) -> value:word ! code:word`,
`if try invoke read(x, value: n, code: reason)` uses scale 2. On
success it binds `n`. On refusal it binds `reason`. Use `code: _`
to ignore only the refusal code. Each unbound `_` in `invoke` can
ignore a vacant scalar on [either exit](../core/spec/examples/discarded-on-both-exits.vive). To test the
outcome and ignore both scalars, write `if try read(x)`. The same rule
applies to a receiver test such as `if try meter.read(x)`.
A bare range uses scale 2. Write `scale: scale` to pass a visible place.

For `fn process(take msg:Packet) -> msg ! msg`, both exits give the
owner back. Test the call with `if try process(move msg)`. In the
callee, `return msg` and `return move msg` both keep the original
slot live. Use `fail msg` or `fail move msg` on refusal.

To bind both exits without listing vacant slots, use [`match try`](spec/SPEC.md#bind-the-two-exits-of-a-call). For a call that returns a count or refuses with the original message, write

```vive
  match try send(move msg)
    ok(n) => return n
    err(msg) => fail move msg
```

Each name belongs to its arm. For [two workers](spec/SPEC.md#join-two-procedures), use `match parallel left(inputs) | right(inputs)` with a pair of tags per arm and a separate `unstarted` arm.

For several workers with retained inputs and disposable results, start a
[`scope`](spec/SPEC.md#s-task-001) with `h := spawn f(inputs)?` for each
child. A final `x := foreground g(inputs)?` runs in the calling thread.
The next statement runs after every join. Use `await h` exactly once
on each ordinary path. An `else` block handles denial of a launch.
Workers that started may already have edited their inputs. A worker
refusal takes precedence over a later denial. [Runnable example](spec/examples/tasks.vive)

Pass scalar literals directly to typed inputs. For a procedure that
takes `tag:u8`, `scale:f32` and `ready:bool` and returns a single
value, write `if try invoke decode(0xff, 2.5, true, result)`.

Use `if !try` when you want to handle refusal next to the call.
For example, `if !try invoke advance(..) return 0` takes the early
return on refusal. On success, execution continues on the next line.
For simple operands you can write `if !try invoke advance .. return 0`.
Use `then` to separate a test from another operation on the same line,
as in `if try invoke adjust count item value then invoke add total value ?`.
On the next line, write `else` followed by one statement, such as
`else data[pos] = value`. Each arm can also have its own indented block.
Use parentheses and commas when an operand needs its own spaces.
For example, `if try invoke quote(&prices[i], edit i, cents)` borrows the
selected price before the call can change `i`. With matching names
you can write `if try invoke quote &prices[i] ..`. A missing price takes the
enclosing failure path before the call. A refusal by `quote` takes
the `else` branch.

The same distinction applies to a view. In
`if try invoke attempt(move job, src[..width], i + 1, item, error)`,
overflow or a short source leaves `job` with the caller and takes its
enclosing failure path. Once `attempt` starts, it owns the offer.
Its refusal branch receives `error`. Its success branch receives
`item`. Check the extent first to skip a call on a short source.
[All three outcomes](../core/tests/integration/source_forms/logical_calls/windows.py)
[Example with an owner and a diagnostic](../core/tests/integration/source_forms/logical_calls/results.py)

For a generic constructor, give the result type once. With the
[owned map](../core/std/owned_hash_map.vive), for example, write
`table:HashMap<word,word> := map_init(0)?`. If the arguments
determine the result type, you can write `table := make_table(n)?`.
A helper can write several results directly into fresh locals or the
caller’s vacant outputs. In [`observe`](../core/tests/integration/source_forms/logical_calls.vive),
`first second = pair(..)?` writes both places on either exit. Splitting a
declaration from its initializer or using a type alias preserves this
choice. Return, move or drop each owner on every exit that holds it.

In `mask := if enabled then u32.max else 0`, the typed arm `u32.max`
gives both `0` and `mask` the type `u32`. A generic call can take a
literal's type from another argument or the result.

With `fn first<T>(a b:T):T => a`, write
`item := first(9, u16(n))?`. The second argument supplies the type
of the first. Likewise, `first(1.5, f32(2))?` uses `f32` for both.
This works through a nested call. With `fn pick<U,T>(key:U value:T):T => value`,
`first(pick(n, 1)?, f32(2))?` gives `1` the type `f32` even if `n` is a word.
If input groups `keys` and `items` supply `key` and `value`,
`first(pick(..keys, ..items, value: 1)?, f32(2))?` also returns an `f32`.
The override replaces `items.value` before type inference.
With `high:u16`, `[first(u8(255), high)?, 0]` has type `u16[2]`.
If neither the destination nor a declared input sets the width, use
a type argument for mixed widths, as in `[first<u16>(u16(255), u8(7))?, 0]`.
Given `record Cell repr C value:word derive copy forget`, `first(.(9), Cell(n))?` returns a
`Cell` whose value is 9. This also works in arrays and generic
constructors, as in `cells := [Cell(n), .(7)]`. A row of literals
can use the type of another row. With `b:u16`, `[[1 2], [b 4]]` has
type `u16[2][2]`. The compiler reads the types first and evaluates
arguments in order.

When only integer literals determine the type, a negative literal
selects `i64`. Both `first(1, -2)?` and `[-2, 1]` use `i64` for
their two values. With no negative literal, the default is `word`.
A positive literal above `i64.max` cannot share that signed type.
The literal `-1` is always outside `word`. In a `[wrapping]` function,
`-word(1)` negates a typed word and yields `word.max`.

Use `T:integer` for arithmetic on an integer type parameter.
For example, `fn advance<T:integer>(x:T):T => x + 2` uses the
caller’s range and signedness. If `x` is an `i8` equal to 126,
`advance(x)?` propagates refusal. `T.min` and `T.max` are the least
and greatest values in the caller's domain. A predicate like
`fn earlier<T:integer>(x y:T):bool => x < y` returns a fixed
`bool` for every integer type. For a type with a width, read `x.bits`
as a word. An unrestricted type also supports `~x` and
`T.from_bits(255)`. The latter gives −1 at `i8` and 255 at `u16`.
See the [integer examples](../core/tests/integration/integers/generic.vive).

An inferred arithmetic local keeps the chosen width. With `item:u16`
and `fn second<T>(a b:T):T => b`, `v := second(9, item)? +% 1`
binds a `u16`. Write `v:word := second(9, item)? +% 1` to widen the
sum before later arithmetic. The first addition still uses `u16`.

If `sample` is an `i16`, `pick := if enabled then sample else -1`
infers `i16`. With two integer literals, `step := if enabled then -7 else 2`
infers `i64` because one literal is negative. Two nonnegative integer
literals default to `word`. A destination can set the width when both
arms are literal expressions. A decimal literal takes the precision of a
floating arm. Only the selected arm runs.

A call inside a loop can introduce a scalar local in its result position.
Here each visit to `read_small` starts with a vacant `part`. On refusal
the branch supplies the value used by the sum.

<!-- vive:check -->
```vive
places: word
fn read_small(i):word
  guard i < 3
  return i + 1

pub fn subtotal(n):word
  sum := 0
  for i in ..n
    if !try invoke read_small(i, part)
      part = 0
    sum += part
  return sum
```

The loop `while try buffer.take(rows, part)` follows the same rule for
fresh scalar residents. Each visit can receive a new `part`.

If you declare `part` separately, the operation needs that existing place
vacant on every visit. Use `drop part` after its last use in the loop.

A loop can also pass a freshly returned value directly to a reader, as in
`sum += weight(make_piece(i)?)?`. Each visit gives `make_piece` a vacant
result place when the value is unanchored and permits forgetting.
For a reader with an `&owner` input, `weight(owner.from(i)?)?` lends
the new owner. A successful result that can borrow it keeps the owner
live until scope exit. Otherwise the caller releases it after the call.
You can lend a value or list to get a scoped position. To pass that
position on with its view, bind `view := &item` or `view:word[] := [n]`
and use `view` in both calls. If you choose between calls returning
an opaque paired position, both results must name the same two views
in the same order, even if you import only the functions.
An `&u16` input gives `7` the type `u16`.
With `&f32`, a decimal such as `0.1` rounds to binary32. Pass `true`
or a predicate such as `!flag` to an `&bool` input.
A list for `bytes<u16be>` supplies octets,
so `[1 7]` stores one big-endian value, 263.

Use `using` for an owner that should be dropped when you leave the
block. To transfer a fresh owner straight to another procedure, put
its constructor in the call. With `owned_hash_map` and `slot_state`
in your [package](../core/design/packages.md), both of these procedures
infer the arguments to `map_init`.

<!-- vive:check -->
```vive
import std.owned_hash_map (HashMap, map_init, map_capacity)
import std.slot_state (state_install)

type Counts = HashMap<word,word>

fn room(n:word) -> count:word
  using counts:Counts := map_init(n)?
  return map_capacity(&counts)?

fn install(edit state:slots<Counts>)
  state_install(edit state, map_init(0)?)?
```

In `install`, the slot type supplies `Counts`. A place later in the
argument list or a typed result can supply the type too. Calls still
evaluate their inputs from left to right. If a later expression refuses,
the caller disposes of a fresh owner that has yet to transfer.

Write type arguments from the first parameter onward. The inputs and
typed results can determine the rest. For example, in the
[k-nucleotide histogram](../examples/benchmarks-game/k-nucleotide.vive),
`map_merge<Sum>(edit counts, move key, 1)?` selects the policy. The
map supplies both `K` and `V`. With no typed destination for a new
map, `map_init<word,word>(n)?` supplies both types.

Given `type Held<T> = &T` and `type Mark<I> = u8`, passing
`item:Held<Mark<u8>>` to `hold<T>(x:&T)` infers `T = Mark<u8>`.
If `hold` returns `&T@x`, passing its result to a parameter of type
`&Mark<I>` infers `I = u8`. [Loan example](../core/tests/integration/source_forms/logical_calls/windows.py)

A `Mark<u8>` input also supplies `I` in `step<I:integer>(x:Mark<I>):word`.
The result type need not mention `I`. For a plain byte `n:u8`, write
`step<u8>(n)?` to select the width. If `next<I>(x:Mark<I>,y:I):Mark<I>`
receives `x:Mark<u8>` and `y:u16`, the worker uses `u16` and the
result is `Mark<u16>`. [Generic workers](../core/tests/integration/source_forms/logical_calls/scalars.py)

A consuming parameter can take a literal, an arithmetic result or
an indexed read directly. Passing `rows[i]` reads a copy and transfers
it. Use `move row` to transfer an existing local.

### Place an output between inputs

A `fn` allocates fresh results after the inputs. Use `proc` to choose
a slot explicitly or to name a Core frame state such as `%Deque.empty`.

<!-- vive:check -->
```vive
signature Exchange(take old:word, out? add:word) -> out old ! old
proc exchange:Exchange
  if add == 0 fail old
  return old +% add, old
```

`invoke exchange(value, dst, step) else refused` supplies all three
physical slots. Both `out` and `add` are words. The caller supplies a
vacant `dst` for `out`. With `value = 9` and `step = 5`, the call
writes 14 to `dst` and returns 9 in `value`.
For a zero step the refusal leaves `dst` vacant and returns `value`.
The logical arguments are `move value, step` in that order.
[Runnable caller](../core/tests/integration/source_forms/logical_calls/declarations.py)

### Return one value

For one unnamed result, put its type after the closing parenthesis.

<!-- vive:check -->
```vive
record Point repr C x y:word derive copy forget
fn point(x y:word):Point => .(..)
pub fn origin():Point => point(0, 0)?
```

`origin()` returns a point with both coordinates zero. A physical
invocation supplies the unnamed destination by position.

Use `-> count:word` to name a result. Under `places: word`, `-> count`
is enough. Even `-> Point` names a word result in that scope. To
return a borrowed point, write `(src:&Point):&Point@src`.

`vive signature` leaves the result unnamed. In its call examples
it chooses a fresh destination, even when an input is named `result`.

Use `=>` for an expression body. For example,
`fn next(n:word):word => n +% 1` wraps at the largest word.
To share its contract, write `signature Step(n:word):word` and
`fn next:Step => n +% 1`. The signature supplies the result type
and the implementation supplies the expression.

In an indented body, write `return` to supply a result, including on
the last line. A result call such as `return lookup(key)?` propagates
refusal. Bind a partial result to a named place to use it on refusal.

<!-- vive:check -->
```vive
pub fn cell_bytes(x:word):word
  if x <= u8.max return 1
  if x <= u16.max return 2
  if x <= u32.max return 4
  return 8
```

Each condition runs only if execution reaches it. A return can supply
several values and omit defaulted outputs. [Example with effects](../core/tests/integration/source_forms/ordered_value.vive)

### Continue after a call in a match

An inline statement and an indented statement have the same effect.
Use `return` to leave the function.

<!-- vive:check -->
```vive
fn tick(edit count:word)
  count++

fn visit(edit count:word, op:word)
  match op
    0 => return tick(edit count)?
    1 => tick(edit count)?
    2 => guard count != 0
  count += 10
```

Starting at 1, arm 0 leaves the count at 2. Arm 1 also runs the
addition and leaves it at 12. The guard in arm 2 refuses a zero count.
An unmatched integer falls through to the addition.
[Complete example](../core/tests/integration/source_forms/match_calls.vive)

A computed integer label such as `base +% 1` runs only if earlier arms
missed. In a label, `1 | 4` matches 1 or 4 and `(1 | 4)` matches 5.

Match a signed integer or a named domain directly. For example,
an `i8` match can have an arm labeled `-2 | -1`. Each label must
fit the selector's type. You can also match an integer type parameter
or a shared reference to an integer or Boolean. Use `true` and `false`
as Boolean literals. You can also compute a Boolean key. A statement
with just `true => return 7` continues on false. Add `false => return 9`
to return on either value.
[Examples with edits and domains](../core/tests/integration/source_forms/logical_calls/scalars.py)

For a variant, give each tag one arm. The compiler points to `match`
when a tag is missing and to the label when a tag is unknown or repeated.

### Get a value from a match

<!-- vive:check -->
```vive
pub fn price(kind:bytes, units:word):word
  rate := match kind
    "local" => 2
    "bulk" =>
      if units < 10 yield fail
      yield 1
    _ => return 0
  return rate * units
```

Only the selected arm runs. The bulk arm supplies 1 to `rate` or
refuses the block. Unknown kinds return 0 without multiplying.
Use `item.rate = match kind` or `rates[i] = match kind` to update
an existing place. The index is evaluated before `kind`. An arm that
leaves the function skips the store. Write
`return match kind` to return the selected value directly.

For `item count := match kind`, supply both results together with
`yield move job, n` or forward a call that returns both. Use
`item count = match kind` to update two existing places.
For a Boolean choice, write `true => left, n` and `false => right, m`.
If only the first value changes, write `item count = if ready then left else right, n`.
With a shared type, `a b:word := match kind` selects one word for
both locals. A call can use the selected values and replace them on
success, as in `job rank = step(move job, rank)?`.
[Examples with owners and shadowed names](../core/tests/integration/source_forms/logical_calls/results.py)

[Coverage and transfer rules](spec/SPEC.md#match-values)

### Assign the first matching value

<!-- vive:check -->
```vive
pub fn schedule(high ready:bool) -> priority:word
  priority = 1
  if high then priority = 3
  else if ready then priority = 2
```

If both inputs are true, `high` wins. If both are false, `priority`
keeps its initial value. In `if active then flags[i] |= mask`, the
index is checked only if `active` is true.
[Effects and refusals](../core/tests/integration/source_forms/ordered_assignment.vive)

### Bind and return several results

For a single local, use `x := expression` to infer its type or
`x:T := expression` to supply it. For example, `weight:f64 := 16`
initializes a floating-point local. Put a jump label on its own line
before a fresh binding.

To start several locals with the same value, group their names before
the type. `left right:u8 := sample(edit pos)?` calls `sample` once and
copies its result.
To update both later, write `left = right = sample(edit pos)?`. If the
call refuses, both places keep their old values. Edits to `pos` still
take effect. A value shared this way must permit copying.

An integer can widen to the declared type. To narrow a `word` named
`n`, write `x:u32 := u32(n)`. For a call, write
`x y:u32 := u32(read(n)?)`. The call runs once. The conversion
refuses if the value exceeds `u32.max`.
[Typed call example](../core/tests/integration/source_forms/logical_calls/declarations.py)

Built-in numeric type names are reserved for conversions in calls. For
example, a function, closure or physical procedure cannot take the
bare name `u32`, even in a file containing only physical rows. A place
named `u32` is legal, and `u32(u32)` converts that place’s value.

An explicit `word(n)` keeps its unsigned domain. For `n:i16`, write
`x:i32 := n` to preserve the sign. Write `x := i32(word(n))` if
negative inputs must refuse.
[Signed conversion example](../core/tests/integration/source_forms/logical_calls/scalars.py)

Use `:=` to introduce several locals with different types in one scope.
A single call can supply all the results. Initializers can still use the
surrounding names. For example, `x := step(x)?` inside a nested block
passes the outer `x` and binds the result to the inner `x`.

Return several results in declaration order. In `dimensions`,
`return h, w` supplies `h` for `rows` and `w` for `pixels`.

<!-- vive:check -->
```vive
fn dimensions(x y:word) -> rows:u16, pixels:u32
  h w := u16(y), u32(x)
  return h, w

fn area(x y:word) -> size:word
  h w := dimensions(x y)?
  return word(h) * word(w)
```

With `x` and `y` in scope, `invoke dimensions(..)?` uses the input
and result names from the declaration. The caller receives `rows`
and `pixels`. Use `invoke dimensions(x + 1, y, ..)?` to supply
different inputs, or `h w := dimensions(..)?` to choose new names
for the results.

Use `=` for a place already in scope, including a vacant output.
To share a local across branches, declare it before the branch.

<!-- vive:check -->
```vive
pub fn choose(n:word):word
  let answer:word
  if n == 0
    answer = 7
  else
    answer = n
  return answer
```

Both paths initialize `answer`. Writing `answer := 7` in the first
branch would bind an inner local and leave the outer place vacant.
A misspelling such as `anser = n` is an error.

Use `a b := pair(x 3)?` to bind two fresh results in the current block.
On the right, and after `return` or `fail`,
use the same positional groups as in calls. For example, `a b = b a`
reads both values before swapping them. This works for [records with
`copy` and `forget`](../core/tests/integration/objects/storage.vive) too.
A comma separates a group
from an expression, as in `return found index, count + 1`. Use commas
between destinations that include field paths. For example,
`row.low, row.high = row.high, row.low` swaps the fields. With an
input declared `edit row(..):Pair` you can write `low high = high low`.
To swap fields in a collection, [open an indexed edit](#update-a-stored-record)
and assign to the resident's fields. A `set row(…)` update writes
each field immediately, so the next expression sees the new value.

When only a few inputs vary, write the calculation once with
`each [a b c]`. For example, read three binary32 samples at
independent positions.

<!-- vive:check -->
```vive
fn read_rgb(src:bytes, r g b:word) -> red green blue:f32
  red green blue = f32.from_bits(src.u32le[each [r g b]])?
```

This reads positions `r`, `g` and `b` in order. In the
[dot product](../core/std/dot_product.vive), `each [a b].u16(big)[@at]`
reads two buffers at one position in the selected byte order. With two columns,
`each [x y] + each [dx dy]` means `x + dx, y + dy`. Give each
destination one cell in every column. A cell can be a name, a field
like `point.x`, or an unsigned integer literal.

Use one `static for` selection to supply the whole column. Here
`all` checks both fields of `Point` in declaration order. The
`each` column uses the names and weights from `Axis`, including
the default weight of 2 for `x`.

<!-- vive:check -->
```vive
codes Axis
  columns weight:u8=2
  x
  y weight: 3
record Point x y:word derive copy forget
fn scale(p:Point) -> a b:word
  guard all [static for name in Point(..) => p.{name}] > 0
  a b = each [static for name weight in Axis => p.{name} *% weight]
```

For `Point(7, 11)`, the results are 14 and 33. Select at least two
rows. A nested `each` also takes one cell per destination, choosing
the same position as the outer column.

The **whole expression runs once per destination**. If one evaluation
fails, earlier effects such as edits in a call remain visible. Vive
publishes the tuple only after all the expressions succeed. When
rewriting separate assignments, keep `=` for existing destinations.
For instance, `:=` would shadow names opened from a record with
`..result`. Also check whether the second assignment needs a value
written by the first.

A result tuple can repeat a scalar literal with `..literal`. The
destination list determines the width. In this example the first
assignment creates `0, 0, last`, and the return supplies `0, 1, 1`.

<!-- vive:check -->
```vive
fn reset(last:word) -> a b c:word
  left middle right := ..0, last
  return left, ..1
```

The same fill works in a `fail` tuple and in a match arm that returns
values. Each destination checks the literal against its own type.

A tuple can also read named fields. With `low high := ..sample`,
Vive copies `sample.low` and `sample.high` into locals. In
`low high old = ..sample, low`, the last operand reads the old
`low`. All three reads finish before the assignments.
`return ..sample` selects fields by the declared result names.
Use `place` when you need to keep referring to the original fields.

One name works the same way. If `row.count` is a `u8`,
`count := ..row` binds a local `u8`. With `count = ..row`,
the destination keeps its type. To add one to 255 and get 256,
bind `count := word(row.count)`. [Worked example](../core/tests/integration/tooling/forward.vive)

### Construct records from named inputs

When building a record, use `..` for fields with matching local
names. Append a scalar literal to supply the same literal to those
fields. Positional operands follow declaration order. A field count
error shows the constructor as written, including any import qualifier.
If you supply too few fields, it names the first missing field.

<!-- vive:check -->
```vive
record Sample<T> tag:word low high:T scale:u8 derive copy forget

fn sample(low high:word) -> row:Sample<word>
  return Sample(17, .., 2)

fn empty_sample(tag:word) -> row:Sample<word>
  return Sample(tag, ..0, 2)

fn capped(src:&Sample<word>, limit:word) -> row:Sample<word>
  return Sample(17, ..src, high: limit, 2)
```

In the first call, `..` supplies `low, high`. In the second, `..0`
supplies `0, 0`. The last call uses `src.low` and `limit`. A named
operand immediately after the range replaces that field's read. Put
multiple overrides in declaration order.

When a result, field or argument already declares the record type,
write `.(…)` to use that type. To bind a fresh local, keep the name.
With `low` and `high` both declared `u16`, `row := Sample(17, .., 2)`
creates a `Sample<u16>`. If no place determines a type argument, a
computed field can supply it. For example, `Sample(17, 0, u16(n), 2)`
uses `u16` for both `low` and `high`. Give the type arguments when
the inferred types conflict or a parameter has no field.

An inferred field or array element keeps the selected type arguments.
The same rule applies when an alias names the record or array.

```vive
pub type Mark<I> = u8
record Box<T> value:T derive copy forget
fn pick<I>(tag:Mark<I>, value:I):I => value

pub fn wrap(tag:Mark<u8>):word
  items := [Box(tag)?]
  return pick(items[0].value, 255)? +% 1
```

`items[0].value` supplies `I = u8`. The addition wraps to zero
before the result widens to `word`. Use `pick<word>` for 256.
You can also select directly from a result. With the same tag,
`pick(Box(tag)?.value, 255)? +% 1` wraps to zero. Indexing a
returned array also keeps the element's type arguments. A
successful selection runs the producer and the index once each.

After `methods pick`, `tag.pick(255)?` uses the same inputs as
`pick(tag, 255)?`. A type argument on the receiver fixes the
width only if it matches the parameter of the selected method.
`pick(Mark<u8>(0), 255)?` also supplies `I = u8`.
Forwarding `pick(.., 255)?` selects the same `tag`. A named
override replaces the forwarded value and its type arguments.

For `fn id<T>(x:T):T => x`, both `Box<u8>(id(255)? +% 1)?`
and `u8(id(255)? +% 1)?` wrap the sum to zero. With `n:u16`,
`Box<u8>(id(n)? +% 1)?` adds in `u16` and then checks that
the result fits `u8`. It refuses at 255 and succeeds at 65535.

With `type Row<I> = Box<Mark<I>>`, passing a `Row<u8>` to a
`Box<Mark<I>>` input also supplies `I = u8`. With
`type Items<I> = Mark<I>[2]` and `items:Items<u8>`, pass
`items[..]` to a `Mark<I>[]` input. An editable window keeps the
same element argument. A function that lends a shared reference
onward keeps the arguments in its referent.

These matches follow explicit aliases inside nested fields and
elements. For example, `type Byte = Mark<u8>` supplies `u8` even
in a `Box<Byte>`. A separate `type Other<I> = u8` supplies no
argument for `Mark<I>`.

With `type Label<P> = word` and `count:Label<f32>`, the expression
`count -% 1 -% 1` subtracts twice at word width. Passing this result
to a `Label<P>` input still supplies `f32` for `P`.

A record constructor can infer a parameter from a matching field.
Given `record Tagged<I> tag:Mark<I> value:I derive copy forget`,
`Tagged(tag, 255)?` with `tag:Mark<u8>` constructs a `Tagged<u8>`.
With `n:u16`, `Tagged(tag, n)?` constructs a `Tagged<u16>` because
the typed value fixes the field's storage. Use `Tagged<word>` to
select a wider type explicitly.

With `wide:Mark<word>`, `pick(wide, 255)? +% u8(1)` returns 256.
The type argument fixes `word` even though 255 on its own defaults
to the same type. A computed input can likewise fix a signed
width or floating-point precision.

Add `?` to check integer fields against their declared ranges.

```vive
fn reading(tag low high scale:word) -> row:Sample<u16>
  return .(..)?
```

This refuses if `low` or `high` exceeds 65,535 or `scale` exceeds 255.
An expression with typed operands finishes in its own arithmetic domain
before the result is converted. A refusal skips the remaining fields.

For a fixed array, put one value per element in brackets. A fresh
`ids := [1 2 3]` creates a `word[3]`. With `n:u16`, `row := [7 n]`
creates a `u16[2]`. In `[f32(2), 1.5]` the second element takes the
first element's precision. Specify the array type if typed elements disagree.
A local, field, parameter or result can also supply it. With
`record Sample repr C values:u16[2] derive copy forget`, write `sample:Sample := .([7 9])`.
To replace the pair together, write `sample.values = [left right]?`.
If either conversion refuses, the previous pair stays in the field.
Use commas between expressions, as in `[x + 1, y - 1]`.
For example, `make := fn(x:word=1):array<word,1+2> => [x 2 3]`
returns a three-element array. `make()?` uses 1 for the first element.
The contextual constructor `.(left right)?` works for the same array.
See [arrays of records](../core/examples/compare_windows.vive).

When the elements follow a pattern, write the pattern once.

```vive
offsets:word[4] := [static for i in ..4 => base + i]
chunks:bytes[] := [static for n in [2 0 1] => data[4*n,4]]
```

The selection expands at compile time. The expressions run in the
order shown, stopping on refusal. The second line borrows four bytes
at offsets 8, 0 and 4. Use one selection for the entire initializer.
Inside parentheses, its selector and expression can span lines.

You can also supply a call's positional arguments this way.
`plot(static for name in Axes => read(name)?)?` reads one value for
each name in `Axes`. Each parameter of `plot` supplies the expected
type for its own `read`. See the [Python binding](../core/packages/cpython/README.md).

An operand can itself select a list. For example,
`pair(static for n in [1 3] => pair(static for n in [n 2] => n)?)?`
supplies `pair(1, 2)?` and `pair(3, 2)?` to the outer call. The
inner `[n 2]` sees the current outer row. Its expression uses the
inner binding of `n`.

For `next(item:word)`, the inner call in
`next(static for item in [source] => next(..)?)?` reads `source`.
A fragment needs no separate input called `item` here. A protected
place such as `` `true` `` also works in the list.

For a live `row:Sample<u16>`, use `set row(low, high)?` to update just
these two fields. If only `high` is too large, `row.low` already holds
the new value. When callers need both changes to succeed together,
construct a complete replacement before assigning it to `row`.

Logical input calls can use the same place forms. For example,
`sample(..point, high: limit)?` supplies `point.low` and `limit`. An
argument that needs a mode keeps it, as in `clock: edit timer`.
A projected range can use a nested path such as `..point.bounds`.
Inside a fragment, `width(..bounds)?` can take its inputs from a record
created there or passed to the fragment as a place.
`lo hi := ..bounds` copies its fields to private locals with those names.
Keep any constructor `move` explicit. The compiler checks each
field just as it would if you wrote the operands out. `..0` also fills
nested numeric records and fixed arrays. For example, if
`record Batch<T> start:word rows:T[4] count:word derive copy forget`,
then `batch:Batch<Sample<word>> := Batch(2, ..0, 4)` initializes
all four rows. When the destination already has a type, write
`rows:Sample<word>[4] := ..0` or assign `rows = ..0`.
For a buffer or slot store, the same fill creates a fresh empty store.
This works through visible record fields. Each nested buffer or slot
store starts empty. A custom allocator needs an explicit constructor. A private
record with a disposer can publish its empty value as shown below. If a later field refuses, earlier fresh
owners are released in reverse order.

<!-- vive:check -->
```vive
record Stream cursor:word pending:buffer<u8> rows:slots<word>
fn new_stream(start:word):Stream => Stream(start, ..0)
```

This constructs two independent stores. It allocates no payload and
does not construct any of their elements. If a later expression refuses,
the constructor drops fresh owned fields in reverse order. A named
`move` still transfers its input only when the whole record is ready.
An opaque record can define what empty means for callers.

<!-- vive:check -->
```vive
pub opaque mobile record Index<T> rows:slots<T> mask:word derive zero(mask: word.max)
fn new_index():Index<word> => ..0
```

Here `..0` creates an empty store and sets the mask to the largest
word. Callers can initialize an `Index` field without naming either
private field. A peer with access to only the outer record can use the
same fill. Use `derive zero` alone when the fields' own empty
values suffice. In the declaring module, `Index<word>(..0)` would
initialize each field separately, including a zero mask. Use the typed
fill for the declared empty value.

A variant can also supply a typed fill. For example,
`variant Cursor = Closed | Open key:word derive zero` initializes
`cursor:Cursor := ..0` to `Closed`. Put the empty case first.
A [resident](../core/std/README.md#keep-an-optional-item-at-a-stable-address)
uses this rule to start without an allocation.

For a private product containing a fixed array, the native backend
can fold a run of zero constructors into a typed initializer. This
works for both `..0` and explicit zeros. A nonzero field stays
explicit, including a floating-point negative zero. A wrapper with a
single field forwards its initialized value.

To share an existing reference, borrow it again. In the
[task library](../core/std/tasks.vive), `peer := &view` gives a
second worker a reference to the same destination arena. The first
worker keeps `view`. Their caller waits for both workers to finish.

A variant can share a type within a case. The
[binary tree](../examples/benchmarks-game/binary-trees.vive) declares
`opaque variant Node = Leaf | Branch left right:Box<Node>`.
`Branch(move left, move right)` takes both boxes in that order.
Field groups, `places:`, static field spreads and integer defaults
work separately in each case. With `variant Delay = Short ticks:u16=5 | Long ticks:u16=9`,
`Delay.Long()` supplies 9. Use `Delay.Long(..0)` for zero ticks.
Add `derive zero(ticks: 1)` to the variant and `d:Delay := ..0` gives
`Short(1)`, the first case with the specified override.

A variant gives each case a zero-based ordinal. In the
[queue example](../core/tests/integration/packages/queue/jobs.vive),
`Payload::Mark` is zero and `Payload::*.len` is two.
`jobs[i].payload.tag` reads the active case without copying the job.
`word[Bin::*.len*Payload::*.len]` reserves one counter per bin and case.
Reordering cases changes their ordinals. Use a `codes` family with
explicit values when numbers must stay fixed across revisions.

Use the case name when the destination selects the variant. To infer a
fresh local's type, name the family too, as in `t := Token.Letter(n)?`.
Append `?` to check each integer field before evaluating the next one.
For `variant Maybe<T> = Empty | Some value:T`, `m := Maybe.Some(n)`
infers `T` from `n`. For an empty case, write `m:Maybe<u16> := Empty()`
or `m := Maybe.Empty<u16>()`. A declared destination also supplies
unused type arguments when the qualifier names the same alias.

<!-- vive:check -->
```vive
variant Token = End | Letter byte:u8

fn letter(n:word): Token
  return Letter(n)?

fn code(take token:Token): word
  match token
    End => return 256
    Letter(..) => return word(byte)
```

`letter(255)` produces `Letter(255)`. `letter(256)` refuses.
If an unknown procedure has the name of a local variant case, check
the destination type. For a fresh local, write `item:Token := Letter(n)?`.
If a procedure or closure named `Letter` is also visible, write
`.Letter(n)?` for the case or `` `Letter`(n)? `` for the call.
You can also use `Token.Letter(n)?` to infer the type. If `Token`
names a receiver with a `Letter` method, rename the receiver or use
`item:Token := .Letter(n)?`.
In a match, `Letter(..)` binds `byte` by its declared name for this arm.
For a larger case, `Data(first, .., last)` renames the two ends and
keeps the declared names in between.

### Borrow or copy record fields

To use all the fields of a record throughout a procedure, write `(..)`
after the input name. The caller still passes the whole record.

<!-- vive:check -->
```vive
record Span repr C low high:word derive copy forget
fn width(span(..):&Span) -> n:word => high - low
fn trim(edit span(..):Span, start:word) -> n:word
  low = start
  return width(&span)?
```

Here `low` and `high` name live fields of `span`. The edit to `low` remains
visible even if `width` refuses. To bring just `low` into scope, write
`edit span(low):Span`. You can still read `span.high` or pass the
whole record. List several names as `span(low high):&Span`.
Use `place span(..)` inside a block to limit the scope, or
`place first = span.low` if another place already uses `low`.

The same selection works when you create a local record. For example,
`span(low) := next_span()?` names just `low`. Write `span(..) := next_span()?`
to name every direct field. The names come into scope after the
initializer succeeds. Assigning to `low` then writes to `span.low`.
If `span` is a shared borrow, its fields stay read-only.
[Worked example with both exits](../core/tests/integration/source_forms/logical_calls/members.py)

When a loop should use the same small configuration throughout, pass
the record by value to the procedure containing the loop.

<!-- vive:check -->
```vive
record Mask repr C keep high:u8 derive copy forget

fn filter(edit dst:mutbytes, src:bytes, val mask(..):Mask)
  guard dst.len >= src.len
  for i, x in src
    dst[i] = (x & word(keep)) | word(high)
```

`val` gives the call a private copy. `..` names its fields. A write to
`dst` cannot change either field, so the native compiler can keep them
in registers across iterations. The caller retains its mask on both
exits. Borrow the record when the procedure needs a live view or when
copying it would be expensive.

When a helper takes `rows:T[]`, pass a `buffer<T>` place directly.
For example, `count(bank.rows)?` lends the live elements of `bank.rows` for
the call. As with `bank.rows[..]`, the argument captures the length before
the caller evaluates the next argument. Use `bank.rows[first,count]` for
a shorter interval. [Buffer arguments](../core/tests/integration/source_forms/logical_calls/windows.py)

Use a named input group such as `..Sample` in a procedure header or
compose it into another signature. At the call, write `..` on its own.
The callee’s expanded signature supplies the names between any explicit
arguments. In
[`edit.call(replace_value, items, index, ..) ?`](../core/tests/integration/objects/storage.vive),
the store supplies the first place. The caller supplies `value` and
receives `old` by name.

To return a taken group member, name its full path on the exit.
Given `signature Offer(take box:buffer<word>)`, a procedure with
`(..left:Offer, ..right:Offer) -> left.box ! right.box` returns the
left buffer on success and the right buffer on refusal. The caller
gets each buffer back in its original place. If a path also names an
imported type, write `(inputs):module.Type` to select the type. In the body,
`value:m.Row := m.Row(m.Row)` selects the type, its constructor,
and the input in that order.

### Update a stored record

Use an indexed edit when the caller has a sequence of updates for one
resident. The body names the item and captures the outer places it uses.

<!-- vive:check -->
```vive
places: word
arithmetic wrapping
record Score repr C points derive copy forget

fn add_score(edit rows:slots<Score>, at, edit attempts, amount) -> total
  edit rows[at] as row(points) -> total?
    attempts += 1
    points += amount
    guard points < 100
    yield points
```

The index is evaluated once. An unoccupied slot refuses before either
increment. If the guard refuses, both increments are visible. On success,
`yield points` binds `total` and continues below the block. `yield fail`
refuses the block. Use `else label` in place of `?` to handle a local
refusal. `return` and `fail` leave the enclosing function or closure,
even through nested edits. An arm can `return move job` while another
keeps the captured `job` or passes it to an output with `yield move job`.
If only those transfers move `job`, a local refusal leaves it live.
Omit the output group for edits that
return only a status. [Counter and owner examples](../core/tests/integration/source_forms/logical_calls/places.py)

Inside a fragment, the resident name can be local to each expansion.
For example, `fragment Add rows i amount local row` can use
`edit rows[i] as row?` and update `row.points` in the block. The caller
keeps its own `row`. For a stored array, open `edit row[..]` inside
the block to keep the window within the resident edit.
If a fragment declares `read:word[1] := ..0`, then `edit read[0] as item?`
opens that private array.

To call a function on fields of one resident, pass the fields directly.
For example, `insert(edit store[i].values store[i].edits, value)?`
edits two fields of the same item. As in a signature, a comma ends
the group. `Image(move left right)` transfers both fields. Use `edit store[i]` for the whole item.
Pass a window of the item in the same way. For example,
`mark(rows[i][..cut], edit rows[i][cut..], step(edit i)?)?` reads the
prefix and edits the suffix of the original row. Vive captures the
index at the first selected operand and evaluates the bounds and
remaining arguments in order. If several arguments select fields or
windows of one item, repeat the same index name or integer literal.
With `rows:mutview<Row>`, a call can split an array field into three windows.
In `stamp(rows[i].data[..a], edit rows[i].data[a..b], rows[i].data[b..])?`,
all three use the first selection of `rows[i].data`.
The same rule covers different fields. For example,
`stamp(books[i].cover[..], next(edit i)?, edit books[i].pages[j].data[..])?`
keeps the first book and selects its page when evaluating the third argument.
With [packed elements](#read-or-edit-packed-fields-in-place) such as
`type Cell = bytes<u16be>`, write
`mix(rows[i].data.Cell[..a], edit rows[i].data.Cell[a..b], rows[i].data.Cell[b..])?`.
The cuts count cells. Two names for the same layout can share a
selection. Layouts with different widths or byte orders cannot.

A whole packed field keeps its trailing bytes. If `data` has five bytes,
`rows[i].data.Cell` lends all five and its `.len` is two.
`rows[i].data.Cell[..]` lends four bytes. A call that also edits a
plain field of the row lends from the row snapshot. The
[packed field example](../core/tests/integration/source_forms/logical_calls/windows.py)
copies the last byte through `.bytes` and keeps the write on refusal.

If both inputs accept windows, use `[..]` to pass one whole field
alongside a window of its sibling. In
`touch(data[..a], tick(edit i)?, edit data[a..])?`, the windows
share the cut if `tick` cannot edit `a`. For packed elements they
also share its checked byte offset. An edit to `a`, even through a
place alias, ends that sharing. The windows must still be disjoint.

With a logical call like
`stamp(i, edit rows[i][step(edit i)?..])?`, the first argument
captures the old value of `i`. An explicit `invoke stamp` reads the
same value. Both forms capture the row index before evaluating the cut.
When you test the call with `if try` or `match try`, a missing item or
invalid window goes to the caller's `on fail` handler. Any earlier
edits remain visible and named offers still belong to the caller.
The [storage example](../core/tests/integration/objects/storage.vive)
shows how the caller recovers both edits even when the function refuses.

You can follow an indexed field into another collection. With
[the standard swap](../core/std/owned-vector.md#exchange-two-live-values),
`swap(edit books[i].pages[j].image next)?` installs `next` in the
selected page and gives you its previous image. If either index is
invalid, both owners stay in place.

To handle refusal immediately, name the whole frame. The receiving
signature supplies the argument modes, and `..` can supply output
names too. You can write `edit` or `move` explicitly. The compiler
then checks that the argument has that mode.

```vive
total := 0
if try invoke pair(edit a[0].left, edit b[index].right, ..)
  total = sum
```

In the [two-store example](../core/tests/integration/objects/packets.vive),
`..` supplies `accept` and `sum`. A vacant second item skips the call
and leaves both stores unchanged. If `pair` edits the items and then
refuses, both stores keep those edits and `total` stays zero.

Use [`Option<T>`](../core/std/option.vive) when one field must leave
the store for a while. For example, a job can hold an optional buffer.

```vive
text := option_take(edit jobs[i].body)?
on fail drop(text)
slots.reserve jobs more ?
jobs[i].count += 1
option_put(edit jobs[i].body, move text)?
```

The buffer keeps its allocation while the table grows. The other
fields stay in the table. A missing row or an occupied destination
refuses the put and leaves `text` with the caller. Here the failure
handler drops it. Use `option_ref(&jobs[i].body)?` for a short read
while the store stays put.

### Visit a collection

Use `for i in ..limit` to visit indices from zero up to the exclusive
upper bound. Use `for i in first..=last` to include `last`, even
`word.max`. Equal bounds give one visit with `..=` and none with `..`.
Reversed bounds skip the body. The loop evaluates both bounds once.

To visit a collection, choose what the loop body needs.

| Loop header | What the body receives |
| --- | --- |
| `for job in jobs` | A copy of each item |
| `for i, job in jobs` | Its index and a copy |
| `for job in &jobs` | A shared reference to each item |
| `for i, job in &jobs` | Its index and a shared reference |
| `for value in data.u24be` | One word per complete three-byte big-endian cell |
| `for i, value in data.u24be` | The cell index and that word |
| `for i, value in data[start,size].u24be` | The index and word within the selected byte range |
| `for i, job in &jobs[first,count]` | The index within the selected window and a reference to the job |
| `for i, value in table.rows[key]` | The index within this immutable row and that word |
| `for a b in table.rows[key] xs over first..limit` | Elements at the same index within this row and `xs` |
| `for i, job in &jobs over first..limit` | The original index and a shared reference |
| `for value in data.u24be over ..count` | The first `count` packed words |

After `place values = rows[i].values`, `for x in values` reads every
element of that array. Changing `i` leaves the selection on the original row.

When a row is an array or buffer, `for x in rows[i]` visits its elements.
For a field, write `for x in rows[i].data`. The loop opens the whole
window once before any `over` bounds. `rows[i].data.u16be` visits complete
packed cells. To read a byte column, write `for octet in Label::message[i]`.
On a mutable native view, `for place x in edit rows[i].data` permits
writes. For a buffer inside a slot, name the field with
`place values = rows[i].data` and write `for place x in values`.

For a word allocation, `for value in src` works with `src:owner`
or `src:&owner`, including type aliases. It copies each word in
index order and leaves the allocation in place.

If each job has fields `start` and `limit`, write
`for i, job(start limit) in &jobs` to read them by name.
Use `for job(..) in jobs` to name all the fields of a copy.
These names refer to the current item for the duration of the body.
An outer name becomes visible again when the loop ends.

To update the element in a collection, use `for place job in jobs`.
The indexed form below works like a count loop with `place job = jobs[i]`
at the start of its body. The place captures the index for that iteration.
Each access uses the collection’s usual permissions and bounds check.
For a writable window use `for place job in edit jobs[first,count]`.

<!-- vive:check -->
```vive
record Job repr C ticks:word derive copy forget
fn charge edit jobs:mutview<Job>, start:word
  for i, place job in jobs over start..jobs.len
    job.ticks += i
```

An iteration that skips the access can keep going, even when the given
range runs past the end of the collection. To access fields by name,
write `for place job(ticks) in jobs` or `for place job(..) in jobs`.

The place has the same type as a read of `jobs[i]`. For example, a
`mutbytes<u16le>` view gives you a `word` for each complete two-byte
cell. Writing back checks that the new value fits in 16 bits.

To update an outer `job` each time, write `for set job in jobs` or
`for i, set job in jobs`. This assigns `job = jobs[i]` before the body.
If you previously opened `job(start limit)`, those names follow each new
value. An empty loop leaves `job` unchanged.

To read corresponding items from several collections, give the item names
and the collection paths in the same order. Without `over`, a length
mismatch refuses before the first visit. Put `where` after the inputs
and any bounds to filter visits.

<!-- vive:check -->
```vive
fn apply samples factors:word[] edit dst:mutview<word>
  for sample factor place output in samples factors dst where sample != 0
    output = sample *% factor
```

Both inputs are read before the condition. A zero sample skips the
output access. Use `for sample place factor place output` to defer
both the factor read and the output write.
The filter can use any condition you would put in an `if`, including
`where try invoke find key value` to bind a result for the body.

Use `for i, sample factor in samples factors` to name the absolute index.
For `for i, x y in samples[2,count] factors[5,count]`, `i` starts
at zero. Both windows must fit. The loop opens them once, from left
to right, before it evaluates any `over` bounds.
Use `over ..samples.len` to visit all samples even when lengths differ.
Each reached read or write checks its own bounds. If an access refuses,
previous writes survive. A mode applies to one item, so
`for set x y in left right` assigns the existing `x` and creates a fresh `y`.
[Paired traversal](../core/tests/integration/source_forms/logical_calls/traversal.py)

With byte storage, choose a layout for each collection. For example,
`for delta place balance in changes.u16le totals.u32be` reads each
two-byte change. The lengths count complete cells in each layout. A body
of `if delta != 0 then balance += delta` reads and
writes the corresponding four-byte total only for nonzero changes.
The [product loop](../core/tests/integration/packages/ambient/client.vive)
uses this form with three layouts.

Use the borrowed form for a large record, an owner or a
[list of callable objects](../core/tests/integration/open_interface/README.md#call-a-list-of-workers).
By default, the loop reads the length once. Use `over first..limit`
or `over first..=last` to set the range. The start defaults to zero.
Both bounds are evaluated once, in order. The index is absolute and
counts elements, including when those elements are packed words.

Each read checks only the element it reaches. An early exit skips the
unchecked tail. If a later read refuses, earlier edits remain visible.
To require a whole byte window up front, open it before the loop.
In sparse storage a vacant index refuses. For records decoded from a
byte view, use the copy form because there is no typed object to borrow.

Use [`ByteWindows`](../core/std/byte_ranges.vive) to read and write
corresponding rows in byte views. Give it the row count and index.
Each entry names the child type, child, parent, first byte, row width
in bytes and pitch. The pitch is a word encoding a signed byte
displacement. Here `pitch.bits` lets the source rows run backward,
and the destination rows are contiguous.

<!-- vive:check -->
```vive
import std.byte_ranges (ByteWindows)

pub fn copy_rows(inputs:bytes, edit outputs:mutbytes, rows start width:word, pitch:i64)
  step := pitch.bits
  for i in ..rows
    expand ByteWindows rows i
      bytes src inputs start width step,
      mutbytes dst outputs 0 width width
    for j in ..width
      dst[j] = src[j]
```

Each entry opens a [strided window](../core/spec/SPEC.md#byte-windows-and-call-arguments)
in the written order. The first invalid layout or index takes the
caller's refusal edge. For a single selected row, expand the same
fragment with its index outside the loop.

A shared record reference lets you observe its indexed storage in place.
For example, with `b:&Bin`, write `if try slots.has b.entries i return b.entries[i]`.
The field stays owned by the record. See [the complete example](../core/tests/integration/place_values/values.vive).

For a fresh local, `slots.borrow row jobs i ?` infers the reference
type. Likewise, `job := buffer.take(jobs)?` infers the element type,
`dup item source` copies a copyable referent, and
`if try case(item, Some, value)` infers the selected payload.
`compact.open(cur, jobs)` infers the cursor type from the buffer.
The cursor supplies item and loan types and determines the buffer type
in `compact.close(dst, cur)?`.
When [reserving a result slot](../core/std/sync.md#reserve-a-result-slot),
`slots.claim ticket out i ?` ties a fresh ticket to `out` and
`slots.finish results pool` infers the sparse result type.
For a single access, you can often skip the intermediate binding.
The [image example](../core/tests/integration/packages/queue/image.vive)
reads and updates `store[0].pixels[i]` in place.
For deeper edits, such as `pages[i].items[j].count += 1`, each
owning collection lends its selected item. Other fields can keep
move-only resources. A missing inner item refuses the assignment.
The [nested sheet](../core/tests/integration/objects/storage.vive)
uses two slot stores and a buffer.

For `box:cell<Row>`, use `box.count` to read or edit the visible field
`box[0].count`. If `Row` [exposes a child field](../core/tests/integration/source_forms/logical_calls/places.py)
with `child(count):Child`, `box.count` selects `box[0].child.count`
with the same permissions. If the field has an `increment` method, call
`box.count.increment()?`. A parameter `box.count:&cell<Row>` binds that field as
`count`. Opening `box(..):cell<Row>` binds visible stored fields. With
`child(count):Child`, it binds `child` and you can write `child.count`. In
`fn reset(edit box(..):cell<Row>, count:word)`, the assignment
`box.count = count` writes the argument into the resident. Use
`box[0].len`, `box[0].capacity` or `box[0].tag` for resident fields
with those descriptor names.

When the cell holds an array or buffer, `box[start..]` lends
`box[0][start..]`. Pass `edit box[start..]` to write through that window.
A single index `box[i]` selects the cell's resident and requires `i == 0`.
For `box:cell<u8[6]>`, `rows:bytes[] := [box]` lends all six bytes
as the first row. [Cell and byte table examples](../core/tests/integration/source_forms/logical_calls/native_data.py)

For `rows[i].values[j] = item` with `rows:slots<Row>` and an inline
array `values`, `sourceFramed` checks that the editor returns the
removed row to slot `i` on both exits. Success preserves the other
cells and the occupied count. A missing row or invalid `j` leaves the
storage and replacement as they were after evaluation.

The same check follows longer paths through `cell<T>`, `slots<T>`,
arrays and buffers. A `cell<T>` admits only index zero. Each inner
buffer checks its own length. The sheet editor must restore both outer
slots even when the last array index is out of range. After building
the Core tools, inspect the proof from the checkout root.

```sh
core/.lake/build/bin/vive coverage core/tests/integration/objects/storage.vive mark_sheet
```

In `vive coverage`, `sourceResidentEdit` checks the generated resident
adapter. For a call such as `change_color(edit store[0].pixels[i], color)?`,
`sourceFramed` checks the saved indices in source order, the selected
procedure, its ordered arguments and both exits. Each enclosing adapter
recovers its resident even if an inner index check or the callee refuses.
If selection fails, the handler never runs. The adapter drops any live
captures omitted from its refusal exit, in reverse
parameter order. It preserves the remaining arguments and provider
state. If there are no such drops, memory is unchanged.
An index check can refuse even when the handler always succeeds. In that
case the proof checks the handler’s success continuation and proves the
other return impossible.

The reader covers indexed edits that select the same resident or fields
of it through a common chain of subscripts. Calls that edit separate
stores or different levels of the chain are outside this rule.
Surrounding expressions and all reached procedures need independent
readings too.

To edit one field of a stored item using another, pass the whole
item. For example, `change` reads `hi` and updates `lo` under one
exclusive borrow.

<!-- vive:check -->
```vive
record Pair repr C lo hi:word derive copy forget

fn change(edit item(lo hi):Pair)
  lo += hi

fn caller(i:word) -> code a b:word
  rows:Pair[2] := ..0
  rows[0].hi = 3
  rows[1].hi = 4
  place item = rows[i]
  if try invoke change(..)
    return 1, item.lo, item.hi
  return 0, 0, 0
```

The `place` declaration saves the coordinate. The editor borrows the
slot at the time of the call and returns it on either exit. Trying
index 2 takes the last return without entering `change`.

### Generate match arms

When cases follow the same rule, generate the arms of a single
`match`. This [queue reader](../core/tests/integration/packages/queue/jobs.vive)
borrows a differently typed payload in each arm.

```vive
match body
  static for choice field in [Mark tick, Sweep last]
    choice(item) => return item.{field}
```

Each row supplies a case and a field. Commas separate the rows.
Write exceptional cases alongside the loop. The checker names missing
alternatives and rejects duplicates.

### Share a signature across procedures

Use `: Name` for the whole local signature, including the exits.
Declare shared type parameters on the signature.
The checker reports malformed types or loan roots, unknown bounds and
repeated parameters at the declaration, even in an unused signature.
In a frame signature, this also covers the `ok(...)` and `err(...)` masks.
In `ok(=,out:Code)`, the provider’s `Code` keeps its meaning when an
importing file defines another `Code`.
For example, `signature Echo<T>(x:T):T` lets you write
`fn echo cold:Echo => x`. The procedure inherits `<T>` and keeps
its placement hint. To name the result, use
`signature Echo<T>(x:T) -> payload:T`.

A local function or interface method can borrow a signature if its
enclosing declaration supplies all the type parameters and bounds.
For example, after `signature Read<Self>(self:&Self) -> value:word`,
write `fn read:Read` inside an interface.

To reuse the inputs and choose the results separately, leave the
exits off the signature. The functions below inherit the same
type parameter and input. Only the second names its result.

<!-- vive:check -->
```vive
signature Input<T>(x:T)
fn value:Input:T => x
fn named:Input -> y:T => x
```

To splice generic inputs, declare each variable where you write the
type. Bind it by name on the consuming procedure, with any bounds
the procedure needs.

<!-- vive:check -->
```vive
type T = u8
places<T> extra:T
signature Input<T>(x:T)
fn add<T:integer>(..Input, extra):word => word(x +% extra)
pub fn run():word => add<u16>(255, 1)?
```

`run` returns 256. Both inputs use `u16`. Use `signature Input(x:T)`
to fix `x` at the declared type `T = u8`. With no such declaration,
that spelling reports a missing type, even in an unused signature.
`places<T>: T` shares a default type for generic fields or places.
`signature<T> edit: dst:T` also shares the input’s edit permission.
A local `f := fn:Echo => x` using `signature Echo<T>(x:T):T` needs an
enclosing procedure that declares `T`. If the signature declares a
bound on `T`, put the same bound on the enclosing procedure.

[Core exports](spec/SPEC.md#s-export-001) preserve these labels.
An emitted `= core(out)` names an anonymous result inside the
instructions. With named outputs, `= core` needs no local alias.
For a signature group `..price:Rate`, `set out price.base` reads
the same input that `price.base` selects in a Surface expression.
Keep backticks on protected roles in the instructions, including the
root of a group such as `` `else`.cost ``. For a field named `else`
inside a grouped record, write `read.place out src.value.else`.

<!-- vive:check -->
```vive
pub fn increment(`true`:word) -> `false`:word = core
  add `false` `true` 1
  return ok
end
```

A public native declaration keeps its roles and provider binding.

A [named signature](spec/SPEC.md#physical-frame-procedures) can give
ordinary functions and interface methods the same inputs.
For example, a worker needs two queues and a counter. Define the common
inputs once, then add the counter where needed.

```vive
signature Queues edit left right:slots<Job>
signature Work ..Queues edit completed:word
```

A worker can take `..Work`. An interface method can take
`fn visit(self:&Self, ..Queues)` to borrow just the queues.
Composition keeps each input's declared name, type, order and access
mode. In a direct header such as `fn visit ..Queues limit:word`,
the two edited queues come first. The ordinary input `limit` follows
them. Parentheses and commas also work, as in
`fn visit(..Queues, limit:word)`.

To share the queues across files, put
`pub signature Queues edit left right:slots<Job>` in `queues.vive`.
After `import queues as q (Queues)`, a worker can take `..Queues` directly.
With a qualified binding `q.Queues`, write `fn visit(..q.Queues)`.
To name the inputs `work.left` and `work.right`, use
`fn visit(..work:q.Queues)`. The name of the group is still `q.Queues`.
The declaring file supplies the types, modes, field selections and
argument defaults. Use `pub import queues (Queues)` to re-export the group.
For a [packed library](../core/design/packages.md#publish-source-templates),
list the exporting file under `sources`.

To share a whole contract, put `pub signature Echo<T>(x:T):T` in
`codec.vive`. After `import codec`, write `fn echo:codec.Echo => x`.
For `pub signature Split(n out?:word) ok(=,out) err(=)`, write
`proc split:codec.Split` and return `ok(out = n)` on success.
The provider supplies both exits. Its masks and loans can refer to
hidden frame members. To pass that frame on, reuse the signature and
[forward with `..`](spec/SPEC.md#declare-inputs-and-the-two-exits).
Only nonempty input groups without parameter bounds can be spliced.
A family can supply the worker’s name. In `family Make name`, write
`fn name:codec.Echo => x`, then use `instantiate Make echo`. In
`fn name<Kind:ord>:Group:word` a family can supply the worker name,
type parameter and input group. The keyword can be a composed name.
For example, if `tail` is `n`, `f{tail}` gives the same header as `fn`.
In a family, fragment or static loop, `f := Head:Group:word` can take
`fn` from `Head` and the signature from `Group`. If one fragment
supplies the header to another, both can refer to the worker's inputs
and opened fields in the worker body. This also holds when the
supplier selects the keyword in `static for Head in [fn]`.
The colon in a call such as
`f(Kind: value)?` keeps the label `Kind` literal.

If a splice repeats a place already in the header, the diagnostic names
that place. Omit the extra declaration or give each splice a qualifier
when a procedure needs two sets of the same inputs.

<!-- vive:check -->
```vive
places: word
signature Cell values:view<word> index
fn read_at ..Cell => values[index]
pub fn difference(..left:Cell ..right:Cell):word
  a := read_at(..left)?
  return a -% right.values[right.index]
```

Each qualified name selects one independent input. The C caller passes the
view and index for each cell in declaration order. In `read_at(..left)`,
each operand comes from the member with the corresponding name, using
the called parameter's access mode. Named overrides work here too. With
several ranges, write `difference(..x, ..y)` to supply each complete group.
After the last fixed group, you can supply more inputs. Suppose
`score` takes two groups, a required `current` and an optional `fee`.
Write `score(..x, ..y, current: now)?` to use its default fee or
`score(..x, ..y, now, fee: 5)?` to supply both. A label immediately
after `..y` that matches a member of that group overrides the member.
Use a positional operand for a later input with the same short name.
The same rules apply to trailing fields in a record constructor.
A further bare `..` can fill the remaining operands. Qualified groups
can be nested in a signature, such as `signature Pair ..a:Cell ..b:Cell`.

You can also forward a group when handling both exits. For
`combine(..point:Point, delta=7) -> total ! code`, write
`if try invoke combine(..left, total: n, code: why)`. The group supplies
its declared inputs. The call uses 7 for `delta`, binds `n` on
success and binds `why` on refusal. Add a bare `..` after `..left`
to prefer a local `delta`.

Use the full path when naming a member of the receiving group.
For example, `difference(a, i, b, right.index: j)?` sets the last
input to `j`. A caller with both groups in scope can also use
`difference(.., right.index: j)?`. After `..y` in
`difference(..x, ..y, right.index: j)?`, the shorter `index: j`
selects the same slot.
If the signature declares a member named `view`, use `right.view:`
even in a caller with no local named `view`.
If Vive reports `no visible place 'right.index' to forward`, supply
`right.index: j` explicitly or pass a group that provides `index`.
A local function can use the same groups and result syntax. Inside
`difference`, write `read := fn(..right:Cell) => right.values[right.index]`.
Its own `right` hides the outer group. The enclosing `left` stays available
for capture. Here `=>` uses the default result type, `word`.
You can name both in a returned loan, such as `@left.data|right.data`.
If the body never uses an enclosing lender, pass that lender as a local input.

The [page log](../core/examples/page_log.vive) uses the same
qualified inputs in two functions. In its `edit` block, `pages(..)?`
passes those inputs and writes the two returned counts to the open
record fields `before` and `after`.

[The bfloat16 module](../core/std/bfloat16.vive)
uses `signature Row(edit dst:mutbytes, src:bytes)` for its row conversions.
Each exported function keeps its own name and body.

An open dynamic receiver can declare its method contract inline.
The following declares the interface `Reader` and binds
`dynamic Reader = Reader`.

```vive
pub dynamic Reader(cursor)
  fn begin(start:word) -> input:u8[]
  fn finish()
```

Both methods take `cursor:&Self` first. In an inline open contract,
the first input defaults to `&Self` unless you give it a type in
the header or a named declaration. A fresh shared reference or slice
result borrows from that input, so `input:u8[]` means `input:u8[]@cursor`.
This holds even with type aliases or more borrowed inputs. A named
signature such as `..Session` can supply the shared inputs. Write each
implementation with the complete parameter list.
[Borrowed hash queries](../core/std/hash_buckets.vive)

Each method starts with `fn` and receives `Self` or `&Self` first.
Declare associated types with `pub interface Read<Item>`. Bind each
method to a procedure under `impl Read<word> for Counter`.
With `impl Read<u16> for Point`, `word(Read.get(&point)? +% 1)`
adds in `u16`. It yields zero when the method returns 65535.
For a generic receiver `P`, use `Read.get<P,word>(item)?` if the
arguments and destination leave `Item` open. For a
variant whose cases each hold one receiver, omit the bindings to
delegate through the active case. [Worked examples](../core/std/accumulate.md)

If many methods borrow the same receiver, write `places self:&Self`
once above the interfaces. With `places: word`, the method
`fn visit self slot value` then takes a shared receiver and two words.
Use a comma before a group with an explicit type, as in
`fn visit self, value:u32`.

Use `signature: row:&Row items:Row[]` when just the
headers share those types. In `places` and `signature:`, each type
ends a group of names. A comma between groups is optional. Words
such as `edit` and `take` name places in these declarations. For instance, `fn count(items) -> n:word`
can still declare a word named `row` inside its body.

With the same signature, `fn area(row(width height)) -> size:word`
opens two fields of the shared row. A local worker can use
`area := fn(row(width height)):word => width * height`.
Write `row(..)` to open every field.
Leading `..` in a header always selects an input signature.
Each opening keeps `row` available, so you can pass it to another
reader. The named input supplies the type. A general default like
`places: word` alone cannot supply it.

To share an edited input, write `signature edit: state:Counter`.
The bare `state` in `fn increment state` then means `edit state:Counter`.
An opening such as `state(..)` also inherits that mode. Writing a type
or a mode gives the parameter its own declaration. A caller can
pass `edit state` explicitly or use the ordinary receiver syntax.
See how [UTF-8 search](../core/std/utf8_search.vive) names a string
and its open view together. The same names work in a shorter
signature such as `fn utf8_str_contains text view pattern needle -> found`.

Borrow a declared role by writing `&` before its name. With
`signature edit: meter(value):Meter`, `fn read &meter => value`
reads the `value` field through `meter(value):&Meter`. A caller
passes `&meter`. In `fn compare &meter other` only `meter` gets
the loan. The name needs its own type declaration.

In `fn reset(edit p(..):Point, x:word)`, writing `y = x` copies the
argument into `p.y`. Use `p.x` for the stored coordinate. Named parameters,
results and selected fields take precedence over a wildcard in either
order. If two wildcard inputs have an available name in common, select
the fields of one input explicitly. [Checked assignments](../core/tests/integration/source_forms/logical_calls/members.py)

Use a [place selection](#name-a-place-and-choose-its-lifetime) in a
header when the procedure works with one row of a larger collection.
If several procedures need the same selection, put it in the role.

<!-- vive:check -->
```vive
record Cell repr C low high:word derive copy forget
signature edit: cells[which](low):Cell[2]

fn reset cells, which:word
  low = 0
```

The caller still supplies `reset(edit cells, which)?`. The body starts
with the equivalent of `place cells[which](low)`. It saves the index
at entry and checks the row when `low` is used. To select a different
field, write `cells[which].high` in the header. A row in `slots<Cell>`
may be vacant on entry. Filling it before reading `low` works, and an
early return can skip the read entirely. To use the whole input without
opening any fields, write its type explicitly.

### Call a method on a place

A method supplies the place before the dot as the first input. An inherent
method such as `Pair_read` lives in the module that declares `Pair`. Use
`methods` to select another function or an interface member for this file.

<!-- vive:check -->
```vive
record Pair left right:word derive copy forget
type Row = Pair

fn Pair_read(p:&Pair):word => p.left + p.right
fn increment(edit p:Pair, n:word)
  p.left += n

methods increment as advance
pub fn total(n:word):word
  p:Row := Pair(1, 2)
  p.advance(n)?
  return p.read()?
```

For input 4, `total` returns 7. `p.advance(n)?` supplies `edit p` to
`increment`. Adding an inherent `Pair_advance` leaves that selection
unchanged. The alias `Row` shares `Pair`’s methods, so `p.read()?` borrows
`&p` for `Pair_read`. Use `rows[i].advance(n)?` for an indexed pair.
The caller evaluates `i` once before `n`. A shared reference cannot make
that edit. To transfer the receiver, name the function and pass `move p`.

If this file exports `Pair` and `Pair_read`, a client can select the
type with `import layout (Pair as Row)` and use `row.read()?`.
Re-exporting `Row` carries the original public method with it.

Use `if try row.receive(move msg)` to test a method’s outcome.
For a physical destination, name the procedure and supply the receiver
in its frame position. In the [inbox example](../core/tests/integration/source_forms/logical_calls/places.py),
`if !try invoke messages_receive(edit lanes[i].inbox, move msg, first)`
keeps `msg` live when the inbox refuses. On success it takes `msg` and
returns its first byte in `first`.

With `methods Weight.cost, lib.adjust as update`, write `policy.cost(x)?`
or `row.update()?`. These selections leave ordinary calls such as
`cost(x)?` unchanged. Choose different method names with `as` if two
declarations have the same name. Importing another implementation
cannot displace either selection. An interface-typed closure or open
host table already designates its interface.

Inside an exported fragment, a literal `row.size()?` uses the defining
file's selections. It can also call that file's private inherent method
on its own type. For a caller-selected operation, declare `syntax op`
and write `row.op()?`. The [packed client](../core/tests/integration/packages/import_methods.py)
exercises both forms in one nested fragment.

To use the same arithmetic on several integer types, [bind a typed
method in a declaration loop](design/private-domain-generics.md#share-integer-arithmetic-in-logical-functions).

An open method can take a mobile record. Write
`fn submit(self:&Self, take job:Print)` and
`printer.submit(move job)?`. Once called, the method owns the job on
both outcomes. For a fresh result, write `-> job:Print`. Only a
successful call gives the owner to its caller. See [retaining a job in C++](../core/design/packages.md#transfer-a-mobile-value-to-a-host-method).

To see the available call forms and live places in a file you're editing, [ask for its signature](BUILDING.md#inspect-a-call). Consult the [procedure reference](spec/SPEC.md#physical-frame-procedures) when writing a logical header, a physical `proc` or a call across those forms.

### Share private operations with a sibling

A storage module can expose a small public API and let one other file
implement the rest. In `row.vive`, name that file on each declaration
it needs.

```vive
pub opaque record Row open in edit-row.vive value:word
pub fn make(n:word):Row => Row(n)
fn adjust open in edit-row.vive (x:word):word => x +% 1
```

In `edit-row.vive`, import the storage module.

```vive
pub import row (Row, make)
pub fn advance(edit item:Row):word
  with edit item as v
    v = adjust(v)?
  return item.value
```

The grant loads neither file. `pub import` selects and re-exports
`Row` and `make`. Use `import` to keep the selections local. You can
rename the type with `Row as Item`. Built-in type names such as `owner`
stay reserved. Only the owner and its named sibling can open `Row` or
call `adjust`.

Put a cursor's parent type after its layout options. For example,
`pub opaque record Cursor<K> open in peer.vive align 8 anchored Store<K> left:word`
keeps the declaring module's `Store<K>` as its parent even if the peer
imports that module under another name. The grant lets the peer read
`left`. Each cursor still belongs to the particular store it borrowed.
This client returns 42.

```vive
import "edit-row.vive" (make, advance)
pub fn answer():word
  using item := make(41)?
  return advance(edit item)?
```

[Hash map storage](../core/std/owned_map_storage.vive) uses the same
grants for its bucket, entry and lookup. Importing
[the larger module](../core/std/owned_map_core.vive) also gives
callers cursors and disjoint edits. [Access checks](../core/tests/integration/packages/import_files.py)

### Declare a record layout

You can use a record, variant or transparent alias before its declaration. An alias shares its target’s constructor and field permissions. It can supply type arguments to a constructor or a generic call. Those types keep their identities even if your procedure uses the same names as parameters.

Declare each alias parameter once. For example, `type Pair<T> = T[2]` names an array of two values of the same type. If a constructor call reports a repeated parameter or an alias cycle, fix the indicated type declaration first.

Use `pub` to publish a type name. For example, `pub opaque record Meter read stamp:word secret:word` lets a client read the stamp on a meter it receives. It cannot create a meter, change its stamp or read its secret. A `pub sealed variant` lets a client match cases that only the defining file can construct. Use `pub opaque variant` when clients must go through your operations to inspect a case. To allow transfer to another worker, write `pub opaque mobile variant` or `pub sealed mobile variant`. The checker follows every payload in every alternative.

Declare one case per indented line. End with any permissions you want to request.

```vive
pub variant State
  Down
  Up low high:word
  derive copy forget
```

`State::*.len` is 2 and `State::Up` is 1. The one-line form
`pub variant State = Down | Up low high:word derive copy forget`
declares the same two cases. Each payload group has its own type or
takes the current `places:` default.

Consecutive fields in a [place record](spec/SPEC.md#open-records-and-borrow-their-fields)
can share one type. In `record Cursor repr C start count:word tag:u8`,
the two words keep their names and positions in the C layout. A leading
marker applies to the whole group. For example, `read x y:word z:word`
makes only `x` and `y` readable outside the defining module of an opaque record.
A client can write `rows[i].x` or `row.x` to read the field, including
when each row has a generic type. Importing the declaration from
another file or a compiled package gives the same read access.
The field stays read-only and the record stays opaque.
In `x read y:word`, `read` is the second field's name. At the start of a
group, spell that field `read:word`.

To give a nested field a name on its parent, list it after the child name.
For `record Page repr C bounds(start limit):Span tag:u8 derive copy forget`, an edit to `page.limit`
writes `page.bounds.limit`. The constructor takes a span and a tag.
A call such as `resize(..page)` can take its `limit` from that nested field.
To use a local `limit` instead, write `resize(..page, limit: limit)`.
A package that imports `Page` sees the same field names. Removing
a selection requires updating callers that use its short name.

Write `bounds(*):Span` to select the direct fields of `Span` that the
file declaring `Page` can read. An unreadable field in an imported
opaque record occupies no name on `Page`. Any newly readable field
needs a free name there. A parent declared by an imported family
doesn't inherit the caller's `open in` grant. Each caller still needs
access to the full path. Use a list to keep the selection fixed.

For longer declarations, keep the layout on the header and indent complete
field groups below it. Put any `derive` clause on the last indented line.

```vive
places: word
record Cursor repr C
  start count
  tag:u8
  derive copy forget
```

The `places:` default supplies the type for the last group on each
record or resource line or variant case when the annotation is omitted. Here `start` and
`count` are words, and `tag` is a byte. You could also write
`record Cursor repr C start count:word tag:u8 derive copy forget` on one line.

When a static table already lists the fields in layout order, use its
first column directly. For example, the [pixel encoder](../core/examples/byte_pixels.vive)
uses the same names to declare the record and to pack each channel.

```vive
static table Fields
  red 5 3, green 2 3, blue 0 2

record Pixel repr C ..Fields:u8 derive copy forget
```

This declares `red green blue:u8`. A code family supplies its labels
in declaration order, even when their numeric values are out of order.
Use an earlier or imported collection and give the group an explicit
type. In a family, `..Fields:u8` uses the family's own `Fields`.
Write `..{Keys}:u8` to take the collection from the `Keys` argument.
Each label must be unique within the record, resource or case.
Changing the row order changes the C layout and positional constructor.

The layout and permissions are independent. Use `repr C` for C objects.
Request `derive copy forget` when each field permits both uses. A field
holding a resource carries its own settlement duty into the record.

For a `Cursor` named `row`, write `row.tag = row.count != 0` to store
a zero or one in the `u8` field. Use `flag := u8(row.count != 0)` to
choose the type of a new local. Both forms work while a resource is
live because converting this comparison cannot refuse. In the
[pinned-page example](../core/tests/integration/allocators/pins.vive),
`Accepted` allows only 1, so `Accepted(held == exclusive)` refuses
when the flags differ.

The [record sorting example](../core/tests/integration/object_views/access.vive)
uses an `order` group followed by a separate field.

### Test several inputs

Write `lo < x && x < hi` to test both bounds. Use parentheses to compare
a test result with another Boolean, as in `(x in lo..hi) == selected`.
All comparisons share [one precedence level](spec/SPEC.md#s-expr-001).

Use `all` when every input must pass the same test and `any`
when one is enough. Here all three peers must be ready and none
can be waiting.

<!-- vive:check -->
```vive
codes Link = Down Ready
record Peer repr C state:word waiting:bool derive copy forget

fn ready(a b c:Peer):bool
  return all [a b c].state == Link::Ready && !any [a b c].waiting
```

The test runs from left to right and stops once the answer is known.
For example, `guard all [rows width] != 0 else empty` branches to `empty`
as soon as either [row dimension](../core/std/strided_disjoint.vive) is zero.
Separate at least two cells with whitespace. Inside parentheses, the
column can span lines. Write names, fields or unsigned integer literals,
or [select an expression per row](#bind-and-return-several-results)
with `static for`. A field path after the brackets applies
to each cell. A final `()` calls a method on each receiver, with `?`
to propagate refusal. Compare the result with an integer literal,
a code, a named place or a field.

<!-- vive:check -->
```vive
record Run repr C start:word stop:word derive copy forget
fn Run_size(r:Run):word => r.stop - r.start
fn fits(a b:Run, needed:word):bool
  return all [a b].size()? >= needed
```

Each comparison reads its bound after the method returns. When a method
edits a place used as the bound, the next test sees the edited value.
A comma starts the next call argument. A following `&&` or `||` joins
the completed test to the next condition. In a result rule, `=>` begins
the selected value.
[Checked example](../core/tests/integration/source_forms/column_methods.vive)
An indexed read such as `all[i]` keeps its ordinary meaning.

### Select and combine integer codes

To test an integer, write `tag in lo..hi` to exclude `hi` or
`tag in lo..=hi` to include it. For example, `delta in -2..=1`
matches four signed values. The inclusive form also works when
the upper bound is the largest word. Both forms evaluate the
subject, lower bound and upper bound once, in that order.
An interval with reversed bounds is empty. For `domain Count = 1..=9`,
`n in first..10` accepts two `Count` values as `n` and `first`.
The literal 10 is an exclusive bound. A bound held in a different
domain requires an explicit conversion.

For [named integer codes](spec/SPEC.md#share-named-integer-codes), use
`tag in Event::[Start, Stop]` to select members or `columns event:u8<Event>`
to name the family once for a column of bare member names.
With `event:u8<Event>=..`, an omitted cell selects the member of `Event`
that shares its row name. A grouped row resolves each name separately.
In a match, name the family once for all labels. A bit mask uses
the assigned codes as bit positions. With `columns flags:u16<Event.mask>=0`,
a member name selects its bit and `0` supplies the empty mask.

If a generated member still contains a hole, the `S_SYNTAX` diagnostic
gives the expanded spelling at the invocation. For `row_{key}`, check
that `key` names an input or a visible selection.

Use backticks when a code family shares its name with a template input.
Inside `family Make Colors`, write ``codes `Colors` = Red Blue`` and
`` `Colors`::Blue `` to keep the literal name. Quote a hyphenated name
in the same way, as in `` `paint-colors`::Blue ``.

<!-- vive:check -->
```vive
codes Event = Start=1 Resume=2 Stop=7
fn allowed(tag:word):word
  return match tag as Event
    Start | Resume => maskof(Event, Resume, Stop)
    _ => 0
```

This returns 132 for either starting event. Only labels use the new
scope, so a bare name inside an arm still refers to a local.

An integer or byte-string statement match can list just the cases it handles.
When none matches, execution continues after the match. A result used there
needs a value on this path, just as it does after an `if`.

To test a single bit, write `flags & Event::Stop.mask != 0`. Here `Stop`
has code 7, so its mask is 128. Within a selection of `Event`,
`::Stop.mask` means the same thing. Codes 0 through 63 have masks.

Quote a column name to select the declared field, even when its name
is `mask`. Here `Ready` has code 0, so its bit contributes 1 and its
column contributes 41. `read()` returns 42. Explicit type arguments
can also use quoted names. The fixed array in `capacity()` holds 41 bytes.

<!-- vive:check -->
```vive
codes Mode columns mask:word
  Ready 41
pub fn read():word => Mode::Ready.mask +% Mode::Ready.`mask`
pub fn capacity():word => sizeof<u8[Mode::Ready.`mask`]>()
```

`maskof(Event, Resume, Stop: finished)` always sets the Resume bit.
It also sets the Stop bit if `finished` is true. Conditions run once,
from left to right, even when a member repeats. In `Stop: Stop`,
the label selects the code and the condition reads a local or field
called `Stop`.

Use the same masks during expansion. With the `Event` declaration
above, `static bits := maskof(Event Resume Stop)` binds 132.
Conditions must be static too. After `static Stop := true`,
`maskof(Event, Stop: Stop)` uses the name before the colon and
the Boolean after it. To keep bare `Stop` elsewhere, as in
`maskof(Event Stop)`, bind `static {Stop} := true` and use
`{Stop}` where you want the Boolean.

Use a conditional mask when a flag comes from a narrow field.

<!-- vive:check -->
```vive
codes Notice = Changed=12
pub fn observe(changed:u8):word
  return maskof(Notice, Changed: changed != 0)
```

Any nonzero byte sets bit 12 of the result, giving 4096.
In `changed << 12`, the left operand fixes the shift width at eight
bits. Checked arithmetic refuses that shift. Wrapping arithmetic
shifts by four, so an input of 1 gives 16. To shift a multibit value
as a word, widen it first with `word(changed) << 12`.

### Choose a code family for one procedure

Use an `as` clause on a match to name the family for its arm labels.
A value such as `Event::Resume` carries its family wherever it appears.

```vive
pub fn advance(event:word):word
  match event as Event
    Start => return Event::Resume
    Resume | Stop => return Event::Stop
    _ => fail
```

With the `Event` declaration above, 1 becomes 2, and 2 or 7 becomes
7. Any other input refuses. Write `event in Event::*` for the whole
family. A local named `Start` keeps its meaning in an expression.

Inside a template, `Offset::delta` keeps the literal member `delta`
even if `::` ends a line inside parentheses. Write `Offset::{delta}`
to use the bound name.

Here `pick()` returns 21. The first member is `delta`. The family
argument selects `blue` for the second member.

<!-- vive:check -->
```vive
codes Offset = delta=2 blue=19
family Pick delta
  pub fn pick():word => (Offset::
    delta + Offset::{delta})
instantiate Pick blue
```

### Share code names across procedures

Declare `pub codes Event` to share a family. Import it by name or
choose a shorter name, as in `import events (Event as E)` followed by
`E::Start`. An unmarked family stays in its defining file.

<!-- vive:check -->
```vive
codes Event = Unknown Start Stop
codes Outcome = Unknown Accepted Rejected

pub fn handle(event:word):word
  if event == Event::Start return Outcome::Accepted
  if event == Event::Stop return Outcome::Rejected
  return Outcome::Unknown

pub fn known(event:word):bool => event in Event::[Start Stop]
```

Both families define `Unknown`. Each use names its family, even if
their values coincide. Adding a member leaves fields, parameters and
calls unchanged.

A numeric list such as `x in [-128 0 127]` compares an `i8`
against three values. Negative members require a signed subject.
A call such as `next(edit cursor)? in [-1 1]` runs once and compares
its result at the declared integer width.

The family prefix applies to every name in `event in Event::[Start Stop]`.
Use commas for qualified names or constant expressions, as in
`event in [Event::Start, Event::Stop]` or `x in [1 << 4, max(2, 3)]`.
A procedure call cannot supply a constant member, even if the
procedure is named `min` or `max`.
Static conditions use the same lists, intervals and quoted byte sets.
For example, `static eol := 10 in b"\r\n"` binds `true`.

<a id="share-column-types-across-tables"></a>

### Read code columns

List the fields and their types in row order on each table.
Adjacent names share the next type. For example,
`columns start:u16 low high:u32` gives `low` and `high` type `u32`.
A default value belongs only to the field that names it.
Use `word` or `u64` for a full-width unsigned column. For example,
`flags:word<Mode.mask>` can store bit 63 for a member numbered 63.

```vive
codes Mode
  Fast Slow
codes IOAction c lookup io_action columns mode:u8<Mode>=Fast cost:u16
  (Poll Check) 4
  Scan mode: Slow 12
codes Timer columns cost:u16 mode:u8<Mode>
  Tick 1 Slow
```

Floating data cells can keep the fraction from a rate or calibration.
Write the two decimal integers together as in `1/3`. The compiler
rounds the exact ratio once to the declared precision. You can use a
negative numerator and digit separators. The denominator must be positive.

```vive
codes FrameTime columns seconds:f64
  film 1/24
  video 1/60
```

For a named row, `IOAction::Scan.cost` reads 12. For a computed row,
`IOAction::cost[index]` evaluates the index once and refuses if it is
out of range. Both forms select the catalog even when a local place
is also named `IOAction`.

`Poll` and `Check` take the default mode and have distinct row
numbers 0 and 1. `Scan` overrides `mode` in its declared position.
You can also write `Scan Slow 12` to supply both columns in order.
After the last required column, a positional row may end or give
remaining overrides as `name: value` in declaration order.
`io_action("Check")` returns 1. The `c` option exports every row
through `VIVE_CODES_IO_ACTION`. Hyphens become underscores in the
macro name, so ``codes `io-result` c = Done`` exports `VIVE_CODES_IO_RESULT`.
To choose another macro name, write it after `c`. See [how to use the same rows in
Vive and C](../core/design/packages.md#attach-attributes-to-named-codes).

In a byte column, a bare identifier supplies its ASCII spelling.
Quote text containing spaces, punctuation or escapes. Set
`label:bytes=..` to use each member's own name as its default label.

```vive
codes Task c lookup task by label columns label:bytes=.. cost:u16
  (Scan Poll) 4
  Finish label: done 8
```

Here `task("Poll")` returns 1 and `task("done")` returns 2.
For both `codes` and numeric `table` declarations, index a column with
`Name::field[i]`. A same-named place keeps `Name.field[i]`. For a catalog,
`Name::*.len` counts the members and `Name::len` selects a member named
`len`. These forms work inside a fragment and on an imported name such
as `palette.Color`.

Read a byte column directly with `Task::label[i].len` or
`Task::Finish.label[0]`. The latter yields 100, the byte for `d`.
`Task::label[i][1..]` borrows the suffix after the first byte.
To give each name the same prefix, write the first row as
`(Scan Poll) label: ("task-" ..) 4`. The two keys are now
`"task-Scan"` and `"task-Poll"`. Vive decodes each quoted piece
before joining the pieces at compile time.

In a `static codes` cell, `..Part.text` inserts the bytes from every
row of `Part.text` in declaration order. Use `Part::extension.text`
to insert just the extension.

```vive
codes Part columns text:bytes
  stem summary
  extension ".csv"

static codes Output columns path:bytes
  report ("results/" ..Part.text)
  backup ("backup" Part::extension.text)
```

The paths are `"results/summary.csv"` and `"backup.csv"`. Include any separators
in the pieces you collect. You can read the column from a visible catalog
in an imported file or compiled package.
If the import is named `file-parts`, write
`` ..`file-parts`.Part.text `` or `` `file-parts`.Part::extension.text ``.
Use the same catalog path in a column type such as `` u8<`file-parts`.Part> ``
or a group of fields such as `` ..`file-parts`.Part:u8 ``.

Use a plain list of codes if you only need the member spellings.
`nameof(Task i)` reads the name at index `i`.

If each ordinal has a computed value, write the procedure for one
ordinal and put `tabulate Task::*.len` before its first instruction.
In an instruction body, `locals` can come before or after `tabulate`.
Pass any locals a fragment uses as inputs to `expand`.
The [point example](../core/design/packages.md#tabulate-an-indexed-value)
returns a record and generates its lookup table at build time.

### Generate a numeric table

A declaration `family` or `static for` can supply a table's name,
column names, widths and cells. An integer table can also take its
offsets name and width from the template. A parameter can supply
the `table`, `columns` or `offsets` keyword.
Here `Rates::gain[0]` is `0.5` and `Rates::count[0]` is `2`.

<!-- vive:check -->
```vive
family Samples name field width value
  table {name}
    columns {field}:width count:u32
    value 2
instantiate Samples Rates gain f32 0.5

pub fn gain_bits():word => word(Rates::gain[0].bits)
```

Flat integer tables and untagged unsigned columns accept decimal,
`0x` and `0b` integers. You can put an underscore between digits.
For example, `0b0001_1000` gives 24.

Use family annotations such as `u8<Event>` only in a `codes` declaration.
Numeric tables take plain widths or floating types.

In an integer table or an unsigned column without a family annotation,
`be"..."` packs bytes into one cell, most significant
byte first. The bytes must fill the declared width exactly. For example,
`be"\x01e"` in a `u16` row gives `0x0165`. A
[static row](../core/tests/integration/source_forms/table_rows/data.vive)
can pass the same spelling to a generated table. In `codes`,
`columns separator:u16=be"::"` supplies `0x3a3a` when a row omits that cell.

### Derive a catalog

Choose members by their attributes at compile time. This example uses
the `IOAction` and `Mode` tables above.

```vive
static codes Quick
  static for action in IOAction
    static if IOAction::{action}.mode == Mode::Fast
      action
```

`Quick` contains `Poll` and `Check`. If you change `Scan` to `Fast`,
the compiler includes it too. Numbering starts at zero in the new
family. To keep the original numbers, bind
`static wire := IOAction::{action}` and write `action=wire`.

To reuse a projection, put it in a family. For example, this copies
the names and numbers of `Quick` into `Saved`.

```vive
family CopyCodes(name, source)
  static codes name
    static for key number in source
      key=number

instantiate CopyCodes(Saved, Quick)
```

An integer keeps its type when you pass it to a fragment. Here
`next` wraps at 255 because `cap` has type `u8`. The row stores
255 and 0 in the two `u16` columns. Pass `(255)` or `255` to
`MakeBounds` for an untyped cap. Then `Bounds::Upper.next` is 256.

```vive
fragment Limit(syntax cap)
  static next := cap +% 1
  Upper cap next
family MakeBounds(top)
  static codes Bounds columns capacity:u16 next:u16
    expand Limit(top)
instantiate MakeBounds(u8(0xff))
```

A primitive integer argument keeps its width in selectors and defaults.
For a `width=u8(3)` parameter, `word[width]` and `array<word,width>` have
three elements in records, signatures, physical frames and locals. Keep each
numeral intact. You can also bind `static top := u8.max` in a code
declaration. When a parameter supplies a code assignment or attribute,
its value must fit its own width. To retain the value 300 from a
previously unchecked `(u8(300))` or `(Custom(300))` argument, pass
`u16(300)` or `300`. Write `300` directly in a literal row. If you
previously passed `-` or `(i8(-))` to get zero, pass `0`.

Enclose an expression in parentheses to supply it as a static
initializer or guard. Suppose a file with `Sizes::W` equal to 3 declares
`pub family Measure(part, width=(part + Sizes::W))`. In its body,
`static count := width` adds the supplied part to 3. If a client imports
`Measure`, sets `Sizes::W` to 4 and calls `instantiate Measure(Sizes::W)`,
the count is 7. Each occurrence uses the file that supplied it.

A namespace or declaration loop can also contain `static codes` or
`static table Name =`. Each reads the collections visible when the
outer block starts. Use a second block to read the first one's results.

Use `static else` at the same indentation to emit a different row.
The choice introduces no runtime branch or storage.

To reuse a row pattern, invoke a fragment with `expand` and indent
its inputs underneath. The fragment receives the rows at its `..body`
splice after the enclosing selector binds its names. In a fragment,
`static for i, book in [Private supplied]` keeps each catalog’s scope.
Nest `static for key n in book` to read its entries. A name like
`{key}_{i}` uses the selected key and the outer row number.
Use `root.{field}` to supply the namespace and catalog separately.
In a fixed array type, `u8[palette.Ink_{shade}::*.len]` uses one byte
per label. The suffix can be quoted or supplied by a template
input, as in `u8[palette.Ink_{shade}::*.{property}]` with `property=len`.
In a static loop, `` in `book` `` selects the literal catalog even if
a row binds `book`. Backticks also work in list entries such as
`` `p`.Rows ``.
In a fragment, `book::*.len`, `book::Key`, `nameof(book, n)` and
`maskof(book Key)` read the selected catalog. Use `` `book` `` in
those expressions to read the declaration visible to the fragment.
A syntax input can supply the wildcard too. With `member` set to `*`,
`book::{member}.len` counts every member of the selected catalog.
A visible place named `book` supplies `book.len` and `book.field[i]`.
[Generate rows with a shared prefix and suffix](../core/design/packages.md#derive-a-lookup-from-several-code-families)

<a id="use-local-names-for-related-types"></a>
<a id="select-calls-from-a-procedure-family"></a>

Indent procedures under `namespace lane` to prefix their names with
`lane_`. Nested namespaces append to the prefix. An unnamed `namespace`
keeps the enclosing prefix. Each block inherits the file or parent
block’s place types and arithmetic. Dedenting restores them.
A short call such as `step(x)?` can name a sibling declared in the
same namespace of this file. A sibling cannot shadow an exact import selection or
a qualified interface call such as `Read.get(x)?`.
A local function named `Read_get` takes precedence for `Read_get(x)?`.
`Read.get(x)?` still calls the interface member. With `methods Read.get`,
so does `x.get()?`.
If both a file-level `step` and a sibling match, write `lane_step(x)?`
inside the namespace or `step(x)?` outside it.
For a quoted name such as `` `step-by` ``, quote the full name
`` `lane_step-by` `` when calling it outside the block.
Both `word(x)` and `` `word`(x) `` convert a number. Call the namespace
procedure as `lane_word(x)?`. Explicit type arguments select a generic
worker, including in a callback such as `via word<u8>`.

### Import and re-export a name

Use the qualifier to keep two providers distinct. You can select
individual names to use throughout this file.

```vive
import bridge (Item, get as left), "high.vive" as h
pub fn choose(x:word) -> result:word
  first:Item := left(x)?
  next := h.make(first.a)?
  return next.b +% min(8, 5)
```

Here `bridge.vive` contains `pub import low (Cell as Item, make as get)`.
The call `left(x)?` uses `low.make` and returns a `low.Cell`.
The other provider can export its own `Cell` with a different layout.
Adding `min` there has no effect on the builtin call above.
[Run the example](../core/tests/integration/typed_modules/check.py).

Write `import std.bitmap` for a standard module. Double quotes select
an exact file relative to the caller, even for `"std/bitmap.vive"`.
For a filename such as `"my steps.vive"`, choose a qualifier with
`as steps`. A public import lists the names callers should see.
A private declaration cannot be selected or re-exported.

The same rule applies to catalogs and static tables. With
`import sensor (Field as Channel)`, use `Channel::Flags.width`
or iterate its rows with `static for name width in Channel`.
A second module can export its own `Field` without changing this selection.
A column keeps the labels and values of the module that defined it.
Names selected by a template use the selector's scope. In a family,
`` static for T in `Widths` `` uses the provider's types. Passing
`` `Widths` `` as the collection argument selects the caller's types.
If you pass `Channel` for `Arg`, the unsigned cell `Arg::*.len`
and the default in `columns size:u8=Arg::*.len` both use the
number of members in your `Channel`.

Mark a template for export with `pub family`, `pub fragment` or
`pub asm fragment`. The marker applies to the template name. Each
generated declaration has its own visibility. Use a qualified binding
as in `instantiate layout.Rows` or `expand layout.Count(row)`.

### Visit and copy record fields

Inside a procedure, `static for field in Cursor(..)` expands its body once
for each declared field. Use `(field, index)` for the zero-based position.
Each copy is checked against the actual field type.
Write `row.{field}` to select the loop’s current field. In `row.field`,
`field` is literal. A call label works the same way. In
`read(field: x)` the label stays `field`, even when the colon
starts the next line. Use `read({field}: x)` for a bound label.
Given an input group `..r:Row`, `first(r.{field}: x)?` binds the field
name within the group. If `r` is a template parameter, its value
supplies the group name.

Append `(..)` to a record name or alias. The bare name selects a table
or code family. A procedure's open type parameter has no fields to
enumerate. If the parameter shadows the record, declare
`type Layout = T` outside the procedure and loop over `Layout(..)`.
In an imported template, use `in source(..)` to accept a caller's record
name. Use `in source` to accept either `Cursor(..)` or a catalog name.
A list or table can carry either spelling into a nested loop. The
[pixel example](../core/spec/examples/static-named-rows.vive) selects
positions from a record and weights from a table with the same name.

After the record declaration, the same loop can generate declarations,
code members or table rows. An alias such as `type Layout = Identity<Color>`
can use an imported `type Identity<K> = K`. It exposes the fields of
`Color` visible in this file. A generic record has the same labels for
all its arguments. A family can use a record, table or code family
it emitted earlier in the same call. This also works if the caller supplies
the declaration keyword. For example, with `type` as the argument for
`kind`, the row `kind Lane = u8` declares a local `Lane`. Write
`x:Lane` to use it. Give a file alias a distinct name if a worker needs
the file’s type. With `record` or `variant`, indent the fields or
cases as you would after a literal keyword. A caller can also supply
`pub` before a type or worker. For example, `flag kind Lane = u8`
declares a public alias when `flag` is `pub` and `kind` is `type`.
Imported families keep the original
catalog for earlier field spreads and code columns. Each copy of `instantiate`
in a module loop starts a separate call. Here `blue_index()` returns 2.

```vive
family MakePixels
  record Pixel<Channel> red green blue:Channel
  static codes Component
    static for field i in Pixel(..)
      field=i

instantiate MakePixels

pub fn blue_index():word => Component::blue
```

For numbered names, `static for i in ..4` binds `i` to 0, 1, 2 and
3. Write `w{i}` to select `w0` through `w3` in order. Use `1..4`
to start at `w1`. Write `1..=4` to include `w4`. A code or property
can supply either bound, as in `Span::First..=Span::Last` or `1..Color::*.len`.
Put calculations in parentheses, as in `static for j in ..(width / 2)`.
A member, column or property name can be quoted. Keep a named table
or range on the loop's logical line. Inside parentheses, the bounds
and range marker can span lines. Here
`pack()` passes 2 and 3 to `digits` and returns 23.

<!-- vive:check -->
```vive
codes Ends = first=2 last=3
fn digits(a b:word):word => a *% 10 +% b
pub fn pack():word => digits(static for i in Ends::first
  ..= Ends::
    `last` => i)?
```

For the next word in a ring, use `w{(i + 1) % 4}`.
Without a name, `{(4 * i)}`
supplies a constant byte offset. Start the calculation with `{(` and
use literals, static bindings or a selected code family’s length.
The [SHA-2 schedule](../core/std/sha2_rounds.vive)
uses this pattern to name the earlier words for each round.
Use a parenthesized argument list for calls that contain a computation,
as in `read_word(src, {(4 * i)})?`.
You can break the calculation across lines inside its parentheses.
In `read{(i)}<word>(x)?`, keep `<` next to `}` even if you put
`i` on a later line.

A parenthesized continuation in a static loop or conditional can
start at the left margin. In `add(x i)?` you can move `x i` to
the next line. The space still separates the two operands.

To step back in a ring, write `w{(i - 1 + 4) % 4}`. The temporary
value of `i - 1` may be negative. A final negative value such as
`{(0 - 1)}` is an error.

#### Share rows in static loops

A declaration family can accept rows and generate one procedure per row.
Here `step_left(10)` returns 12 and `step_right(10)` returns 15.

<!-- vive:check -->
```vive
family Steps({rows})
  static for side delta in {rows}
    fn step_{side}(rows:word):word => rows + delta
instantiate Steps([(left, 2), (right, 5)])
```

Braces keep the procedure input `rows` literal. Pass a visible table
name such as `weights.Steps` to reuse its rows at several instances.
If a family selects operations with `static for op in [Read callback]`,
it looks up `Read` in its own file and `callback` where that argument
was written. Passing `` `size<Width>` `` as a family argument selects
both `size` and `Width` in the caller's scope.
An inner loop can pass `op` to another template without
changing which name it denotes. You can also make `[Read callback]`
the default for a later parameter, `ops`, and write `static for op in ops`.
[Imported examples](../core/tests/integration/packages/import_templates.py)

A row can pair a comparison with an arithmetic operation. Write the
operator on its own in the table. Use its name between operands or
before `=` in a numeric update. Braces mark the comparison here.
Use backticks around a hyphenated table name in its declaration,
imports and selectors.

<!-- vive:check -->
```vive
static table `score-rules`
  > +% 1
  == *% 2

fn score n:word -> points:word
  points = 5
  static for {test} update amount in `score-rules`
    if n {test} 4
      points update= amount
  return points
```

`score(3)` returns 5, `score(4)` returns 10 and `score(5)` returns 6.
Write `points update= amount` without a comma. A comma starts another
destination, where an operator cannot serve as a place name.

Give a common choice a trailing default. Here `step_one` adds 1.
The loop supplies its own amounts and skips the zero row.

<!-- vive:check -->
```vive
family Step(name, amount=1)
  fn step_{name}(n:word) -> result:word => n + amount

instantiate Step(one)
static for name amount in [small 1, same 0,
                           large 2]
  static if amount != 0
    instantiate Step(name, amount)
```

You can wrap a list or a tuple across lines in a declaration or
worker. For a trailing comma, put the first item below `[` and `]`
below the comma.

Defaults can use earlier parameters. The [slot pool](../core/std/linked-list.md#reuse-stable-row-ids)
uses `Fresh=(Entry(..0))` so most callers can omit the initializer.
If a field needs a constructor, pass an expression such as `(new_row()?)`.
Each use of `Fresh` in the generated code evaluates that expression.

Statement fragments also accept trailing defaults. A default can
use earlier parameters. For a value input such as `n`,
it uses the value saved when the fragment started. In both templates,
`..` supplies required names and keeps optional defaults. In the loop
above, `instantiate Step(..)` would use 1 on every selected row.
Pass `instantiate Step(.., amount)` to use the row’s amount.

A loop that binds `Left` leaves the helper’s `syntax book=Left`
unchanged. Pass `Left` explicitly to read the selected column.
If the helper’s body uses `{prefix}_{T}`, bind `T` inside it or
give it a `syntax T` input. Passing `prefix` alone leaves
`{T}` unbound even in a caller’s `static for T` loop.
A default such as `syntax key={T}` requests that column for
`key`. Use `{prefix}_{key}` to read it.
With `syntax key, syntax via={key}, syntax saved={via}`, pass `right`
for `key`. Inside `static expand {via} in [left]`, `row.{via}` selects
`row.left` and `row.{saved}` selects `row.right`. Those selections
survive [a call to another fragment](../core/tests/integration/source_forms/logical_calls/native_templates.py).
A whole bare default such as `syntax alias=column` follows that input.
The alias can name a column itself. If the caller passed `{R}` from
`static for R in [right]`, then inside `static for alias in [left]`,
passing `{alias}` to a helper selects `left`. An inner `{R}` column
leaves that selection intact. To change it, bind `{alias}`.
The caller can also be a fragment with `` static for R in [`right`] ``.
If it passes `R` or `{R}` for `syntax via`, then
`static for via in [left]` binds `via` to `left`. Passing `via`
to the helper selects `left` in both `row.{field}` and `Fee::{field}`.
If the caller passes `` {`R`} `` from `` static for `R` in [right] ``
and the alias is named `R`, a later `` static for {`R`} in [middle] ``
can fill that same hole. Passing bare `R` to the helper selects
`middle` for its field and for a default that reads the field name.
A helper with `syntax field, syntax lane={field}_Lane` selects
`middle_Lane`. The bounds and byte order of `dst.{lane}[0]` come
from that layout. A default using `Cost_{field}::Fee` reads
`Cost_middle::Fee`.
Inside `static for column in [3]`, `alias` reads 3 even if the caller
supplied an open hole such as `{M}` for `column`. Defaults of
`{column}` and `[column]` keep the earlier selection. So does
`syntax saved={alias}`, even when `column` itself defaults to `{T}`. Inside
`static for {column} in [3]`, use `{column}` to read 3.
The bare alias still reads the supplied value. If the caller and
the fragment both define `Cell`, a column selecting the fragment's
`Cell` keeps that layout when passed through a bare alias, even
inside a private loop with the same name.
For example, pass `saved` to a helper with `syntax field,syntax ref=field.value`.
Both `change(..)?` and `change(edit ref)?` edit the saved record's field
if `change` takes `edit ref:word`. A live reference to that field prevents the edit.
Inside `` static for `r` in [left] ``, passing `{r}` supplies `left`.
If the helper saves that selection before rebinding its input, both
edits still use `left`. A saved index or field follows the same rule.
Pass `cell` for `syntax row` and let a private loop select `left` for `key`.
With `syntax ref=row.{key}`, `change(..)?` edits `cell.left`.
You can still hold a read on `cell.right`.
To edit `data[right2]` with `syntax ref=data[index]` and
`change(..)?`, pass the caller’s `right2` for `index`. Passing
`right` and writing `data[{index}2]` cannot select that caller local.
If a helper binds `key` to its own `Cell`, `data.{key}` reads that
layout even when the caller selected a different `Cell`. A separate
`syntax {key}` input keeps its own binding.
With `syntax outer=right, syntax inner=right`, binding `{outer}` to
`left` and then `inner` to `third` makes `row.{inner}` select `third`.
With `static n, syntax key={n}, syntax saved=key`, the input `n`
has a private name. Inside `static for {key} in [3]`, `saved`
still reads the constant supplied for `n`.
Later defaults such as `n:u8={book}::Width` follow the scope of
`book`, even if the helper comes from another file. With
`syntax T=u32, syntax rows=[{T}]`, passing `u8` for `T`
puts `u8` in `rows`. A later `static for T in [u16]` in
the fragment leaves that item unchanged. If `Visit` requires `dst` and
`rows`, both `expand Visit(dst,rows)` and `expand Visit(..)` let it
[iterate the original list](../core/tests/integration/source_forms/logical_calls/native_templates.py),
even when the caller supplies `rows` explicitly.
If the caller binds only `` {`Local`} ``, pass `` {`Local`} `` for
`T` to select that column. Passing `` `Local` `` keeps the lexical
name even when the default writes `[{T}]`.
Passing `Fees::X{key}` keeps the caller's selection of `key`
through a helper that binds that name. In a byte view such as
`src.{Layout}`, the selected layout still determines which bytes a
write changes when a helper forwards the view with `..`.
If `{key}` selects `` `Left` ``, `{key}_Tag` names `Left_Tag`.
If you pass `key` to a helper that rebinds its input, a separate
`` {`Left`} `` column cannot redirect the helper's field selection.
Write `` {`key`}_Tag `` to use the protected input when `{key}`
selects a nearer column.
A static list `[Lane_{key}]` makes one selection. To select `Lane_`
and the value of `key` separately, write `[Lane_, {key}]`.
You can also use an assembled code name in a static expression,
as in `static n := Check_{key}::N`.

If nested loops bind both `item` and `` `item` ``, `..` uses the bare `item` for
a role called `item`. Write `` `item` `` to select the quoted column.

Suppose your file declares `type T = u32` and a fragment binds
`static for T in [u8]`. Pass `` `T` `` to select the file’s type or
`T` to select the column. A helper that declares `` syntax `key` ``
and reads `{key}.bit_width` keeps your choice.

A relay can pass `{name}` as `item` to a fragment that writes
`static for item in [3]`. Inside this loop, reading `item` or
passing `{item}` to another helper selects 3, even if the caller
supplied the name of a runtime value. If `item` selects a two-byte
view, `data.{item}[0] = 513` writes two bytes. A nested column
named after the caller’s argument leaves that view intact. If two
nested loops both bind `{slot}`, an edit to `dst[{slot}]` uses the
inner index. If `{choice}` selects `peer`, a fragment can receive
`{choice}` as the name of a bare column. Its nested `{peer}`
column then supplies the place read by `&{peer}.value`. This also
works if the caller uses `static for {peer} in [peer]`.
If the fragment binds `{col}` to `a` and `` {`col`} `` to `b` in
nested loops, a bare local `col` leaves both choices intact.
Passing `{col}` to a helper still selects `a`.
If you supply the literal `One` for a separate input `prior`,
`dst.Cost_{prior}` selects `dst.Cost_One` even when a local
column also selects `One`. If a nested `{key}` selects `Three`
and you pass it as `tag`, a helper default `prior={tag}` reads
`Three`. Forwarding that default selects `dst.Cost_Three`.
See the [relay examples](../core/tests/integration/source_forms/logical_calls/native_templates.py).

If a caller binds `` `T` `` to `u16` and passes `` `T` `` for `syntax T`,
an inner row ``static for (T,`other`) in [(u16,u8)]`` can pass ``{`T`}``
as `key`. The helper's default `word({key}.max)` reads `u16.max`.
A row over an unrelated name leaves this choice alone. A selected
type alias keeps its supplying module. When the caller supplies
both `Other` components of `{S}_{S}`, the helper looks up
`Other_Other` in the caller’s module.
A default like
`syntax value={n}` can still select a nearer column when the
fragment uses `{value}` without supplying `n`.

Use [`Cases`](../core/std/catalog_rows.vive) to test a value against
a table. With one column, give its name and the value to match.
With several columns, pass the key in braces as the last operand.
An unbraced name there still refers to the caller’s value.

<!-- vive:check -->
```vive
import std.catalog_rows (Cases)

pub fn cell_bytes(width:word):word
  expand Cases [8 16 32] bits width
    return bits / 8
  fail

pub fn bonus(code:word):word
  total := 0
  expand Cases [1 7, 3 7] (weight, tag) code {tag}
    total += weight
  return total
```

`cell_bytes` returns at the first match and refuses an unknown width.
`bonus(7)?` adds both weights and returns 4. Each row tests the
current operands, including changes made by earlier rows.

You can also use `static else` and `static name := value` in the loop or at the
declaration margin inside a family. Bindings and arithmetic mode changes
inside an arm end at its dedent. Every declaration loop restores the
incoming arithmetic mode. If later declarations relied on a directive
inside a literal loop, write the directive again after the loop.

Put the position before a comma to number the values in a table.
For `static for lane, field in [lo, hi]`, the first body uses `lane`
0 with `field` set to `lo`, and the second uses 1 with `hi`.
Use `row.{field}`, `Label::{field}` or `{field}: value` to substitute
the selected name. A bare field, member or label keeps its spelling.
To number rows with several fields, write
`static expand i, field factor in [lo 2, hi 4]`.

You can pass the same rows to a family or fragment. For example,
`expand VisitLabels emit row ["begin" first, "end" last]`
supplies two rows with two values each. For one column, write
`[first last]`. The loop that consumes the table checks each row’s
width. In `expand VisitFields emit rows[i] [first last]`, the attached
`[i]` selects a row and the space introduces the field list. See the
[complete call](../core/tests/integration/packages/record-client.vive).

If several loops use the same rows, declare a `static table` once.
For example, the [string library](../core/std/utf8_search.vive) uses
the same two directions for a single split and for split iterators.

```vive
pub static table Utf8Splits
  split 0, rsplit 1
```

In `static for name backward in Utf8Splits`, the first copy binds
`name` to `split` and `backward` to `0`. The next binds them to
`rsplit` and `1`. The table can come from an imported module.
Start each row on its own line or separate rows with commas. A
parenthesized tuple can span lines. In a generated row like
`(i8(-128), -1)`, you can break after either opening parenthesis
or the comma. Keep `i8(` and the bare `-1` intact. A named
table keeps the spelling of every cell. Even if a fragment has a
parameter named `split`, the first cell above still supplies `split`.
To substitute a parameter or a local static binding, write an inline
list such as `static for value in [item.x, T.max]`.
When a row binds `T` to `u8`, `static bits := T.bit_width` gives the
word 8. Use `bits` as one operand in `invoke next bits raised ?` or
`select.eq answer n bits raised bits`. A nested `static for cell in [bits]`
forwards the same typed value.

An outer row can select the table or code family for an inner loop.
For example, if `static for mode sizes in Modes` binds `sizes` to
`Wide`, then `static for width in sizes` visits the rows of `Wide`.
An inner loop can reuse an outer name. After `static n := 3`,
`static for n in ..n` binds 0, 1 and 2 in the loop. Afterward `n` is 3.
You can use the same loops to generate procedures, assign codes
and dispatch calls. [Worked example](../core/design/packages.md#share-a-private-helper-across-modules)

Use `_` to skip a column in a static loop. For example,
`static for (_, tag) in Color` visits the numeric codes without
binding their names. You can skip several columns in one row and
use `_` again in nested loops.

Use `static if` to include only the selected rows. For example, with
[`LECells`](../core/std/byte_layouts.vive) in scope, this loop generates
a packed read only for widths greater than one byte.

<!-- vive:check -->
```vive
import std.byte_layouts (LECells)

fn read_wide(data:bytes, width:word) -> value:word
  static for cell n _ in LECells
    static if n > 1
      if width == n return data.{cell}[0]
  fail
```

`static if` selects its body when the Boolean expression is true.
For the false case, follow that body with `static else` at the same
indentation as `static if`. A plain `else` still pairs with a run-time
`if` in the selected statements.
You can also write `static wide := n > 1` followed by `static if wide`.
The ordinary `if` above selects the read at run time.

Write `static name := expression`
to calculate a Boolean or integer during expansion. A binding works in a procedure,
a declaration template, a generated table or an assembly fragment.
Use the result in names, loop limits and expressions.
Static `min` and `max` use the built-in integer operations.
After `static top := max(u8(1), 255)`, `static byte := top +% 1` binds zero.
With ordinary `+` the addition overflows and expansion stops.
At run time `top` still has type `u8`. Inside a name, `wrap{top}`
spells `wrap255`. A signed binding can be negative. For example,
after `static floor := i8(-128)`, `floor >>% 9` yields −64.
Use a nonnegative value for a loop limit.
A quoted initializer names a byte literal without opening a loan.
For example, after `static marker := "A\0é"`, `marker.len` is 4.
Each use acts as if you wrote the literal there. Use `static n := marker.len`
to make the byte count available as a static loop bound. For a visible
code family, `static n := Color::*.len` counts members in declaration order.

<!-- vive:check -->
```vive
fn dot_pairs(x0 x1 x2 x3:word):word
  sum := 0
  static for i in ..2
    static left := 2 * i
    static right := left + 1
    sum += x{left} * x{right}
  return sum
```

This computes `x0 * x1 + x2 * x3`. Both indices are known
before the procedure runs. A binding lasts to the end of its
indented block. Its initializer uses checked unsigned arithmetic
even in an `arithmetic wrapping` procedure. Write `+%`, for
example, to request wrapping addition explicitly. In
`static n := u8(255) +% 1 + 2`, the first sum wraps to zero.
The second sum uses checked `u8` arithmetic and yields 2.

When several variants share an algorithm, choose its parameters first.
The [row conversions](../core/std/float16_rows_api.vive) bind
`static read := if mode & 2 then 16 else 32` once for each policy.
The row and cell procedures both use that width. A wrapper with a known
policy uses `static id := mode` to call `float16_cells_{id}` directly.
Only callers with a runtime policy expand a choice among the procedures.
This saves checking a copy of every alternative for every policy.
An ordinary `if` requires both branches to be well-typed. In
`static n := if true then u8(7) else 256`, both arms determine the
type, and only the selected value must fit. Here `n` is `u8(7)`.
Choosing `256` stops expansion because it exceeds `u8.max`.

In `static for name in Opcode`, use
`static if Opcode::{name}.kind == Op::Copy` to select rows by an
unsigned column. A static binding can also read a qualified member,
its `.mask` or its unsigned columns. The compiler resolves these
names before evaluating the expression. To use the spelling of a
member in a template, write `static op := nameof(Op, tag)`. If
the tag belongs to `Op::Copy`, then `{op}` expands to `Copy`.
A number bound to `len` leaves the property in `Opcode::*.len` unchanged.

With `syntax sep=::`, `syntax part=one` and `syntax dot=.`, the guard
`static if Fee {sep} Tag_{part} {dot} cost > 10` reads
`Fee::Tag_one.cost`. The spaces separate the punctuation inputs from
the names. A loop column can also supply `if` in this row.

Test several values with `static if tag in Op::[Copy Add]`. The same
condition accepts a whole family (`tag in Op::*`), a literal set or an
interval (`tag in 1..=4`).

Static bindings and `static if` can use the integer-valued properties
of built-in numeric types. Inside `static for F in [f32, f64]`,
`static integral := F.exponent_bias + F.fraction_bits` computes the
first biased exponent for which all finite values are integral. Use
`i64.min.bits` for the word encoding of a negative limit and
`f32.inf.bits` for a floating encoding. This stage runs before type
aliases and generic parameters are resolved.

In a static loop, family or fragment, a parameter declared as `{field}`
replaces only occurrences of `{field}`. A bare `field` can still refer to
a local or to a member named `field`. A parameter declared as `field`
also supplies `{field}` unless a braced binding is in scope.
After `static {n} := 9` and `static n := 3`, `{n}` is 9 and `n` is 3.
Inside another static loop,
`static for {i} in [0, {i}]` uses the outer `{i}` to choose the
second value. Within the inner body, `{i}` refers to the selected
value and a bare `i` keeps its outer meaning.

An exact input such as ``syntax {`T`}`` can receive a column
from the caller. If the caller binds `{T}` to `First` and
passes `{T}`, the header ``static for (T,{`T`}) in [(i,j)]``
binds two distinct columns. Passing `T` and ``{`T`}`` to a
helper gives it `i` and `j`.

For `syntax K=u32`, nest `static for {K} in [u16]` inside
`static for K in [u8]`. The inner `sizeof<{K}>()` is 2 whether
you omit the argument or pass `u32`. If the caller selects
`K` in `[First]` and passes `K` to `` syntax `target` ``,
a declaration of `` {`target`} `` binds `{First}`. Selecting
`{K}` in `[First]` and passing `{K}` gives the same binding.
Inside that row, `` {`target`} `` and `{First}` read the selected
value. Bare `First` keeps its earlier meaning.
If no input refers to `other`, a caller's `static for other in [1]`
leaves the fragment's own `{other}` column name unchanged.
Suppose `static for label in [j]` passes `{label}` to
`syntax key, syntax next={key}`. Forwarding `{next}` to
`` syntax `slot` `` preserves the selection. Inside
`static for {slot} in [a]`, `` @{`slot`} `` promises a loan from `j`.
Write `@{slot}` to promise a loan from `a`.

A name can also come from several columns. Suppose a caller
selects `head=Head` and `side=Left` and passes `{head}_{side}`
to `syntax name, syntax earlier={name}`. Inside
`static for {name} in [Fresh]`, pass `{name}` for `Fresh` and
`earlier` for `Head_Left`. A bare `static for name in [Fresh]`
gives the same two values. A helper receiving these as `current`
and `prior` can write `Book_{current}_{prior}` to select
`Book_Fresh_Head_Left`. Passing `Head_{side}` also works.
Then `Book_{earlier}_{name}` selects `Book_Head_Left_Fresh`
both in the loop and when passed as one name to a helper.
If you pass a column `{slot}` to `syntax {name}`, a loop
`static for {name} in [Now]` binds that input again. Pass
`{name}` as `label` and a helper can use `Bid_{label}` for
`Bid_Now`, including in an input type or default.
If `syntax {Name}` receives `` `Cell` ``, then inside
`static for {Name} in [Narrow]`, pass `Cell` for the original
layout or `{Cell}` for `Narrow`. A helper that declares its own
`{Cell}` still writes through the layout you passed.
For example, if you pass `out` to `place dst` and nest loops over
`{dst}` and `` `dst` ``, `expand Write(dst,{dst})` passes `out` and
the value of the braced column. A caller local named `dst` stays untouched.
With `` syntax `Lane`=u32 ``, nest `static for Lane in [u16]`
inside `static for {Lane} in [u8]`. In the inner body,
`sizeof<{Lane}>()` is 1, `sizeof<Lane>()` is 2 and `sizeof<u32>()`
still gives 4.
Passing `{i}` to a nested fragment preserves that selection. Given
`syntax key`, both `key` and `{key}` read the supplied `{i}`. A loop
`static for {key} in [A]` changes only `{key}` and resolves `A` where
the loop was written. Inside that loop, `get_{key}_{key}()?` calls
`get_A_A` even if you passed the bare name `B` for `key`. For `Book_{area}_{tag}_{tag}`, supplying
`north_west` and `dark_blue` selects `Book_north_west_dark_blue_dark_blue`.
Adding `Book_north_west_dark_blue_light_blue` leaves that review unchanged. If a
helper takes `syntax key=eft`, its `L{key}` means `Left` when you
omit `key`. Pass a column explicitly to use its value in that name. If
a fragment takes `syntax mid=e, syntax side=L{mid}ft`, then
`Book{side}Price` spells `BookLeftPrice` inside a static loop too.

If `i` and `{i}` select different code families, `expand Read({i})`
passes the inner one even to a default like `n:word=book::Fee` that
uses the preceding `syntax book` input.

#### Use the field visitors

Import the visitors from [`std.record_fields`](../core/std/record_fields.vive).
In a package, also select `std = { modules = ["record_fields"] }`.
Given `emit(name:bytes, value:word)` and the `Cursor` above,
these statements report all fields, choose two external labels and
update just two fields of another cursor.

```vive
expand VisitFields emit cursor Cursor(..)
expand VisitLabels(emit, cursor, [("offset", start), ("size", count)])
expand CopyFields(next, cursor, [start, count])
```

If `start` and `count` are already local values,
`expand SaveFields(next, [start, count])` writes them into the
same-named fields and leaves `next.tag` untouched.

The first call visits `start`, `count` and `tag` in that order. The
`u8` tag widens to the visitor’s `word` parameter because every possible
tag fits. If the visitor refuses, earlier calls have already happened.
Choose an explicit list when adding a field must leave a wire format
unchanged. The [package client](../core/tests/integration/packages/record-client.vive)
exercises both choices.

Use `expand FillFields(next, 0, [start, count])` to reset both fields
and keep `next.tag`. Each field gets an ordinary assignment in the
listed order. A seed such as `cursor.start` is read once per assignment.
To update fields using different values, iterate over them directly.

```vive
static for {field} in [start count]
  next.{field} = min(cursor.{field}, limit)
```

Use `a == b` or `a != b` when both operands have the same concrete
record type and all its declared fields are visible and comparable.
The operands are evaluated once, from left to right. A reference can
stand for either operand. Comparing a stored record borrows it through
the last field read. Comparison visits the fields in declaration order
and stops at the first difference. Nested records follow the same
rule. Each leaf uses its own equality operator.

The [job scan](../core/examples/collect_once.vive) tests a two-field
key and marks matching jobs in a bitmap. `bitmap_exchange` sets a bit
and returns its previous value. Only a newly marked job adds to the
total.

```vive
for i, place job in jobs where job.key == wanted
  if bitmap_exchange(hits, i, 1)? == 0 then total += job.cost
```

The mark precedes the checked addition. If the total overflows,
the mark stays set. The example's `! total` returns the last
representable total to a Vive caller. Run it from the repository root.

<!-- vive:run -->
```sh
./vive run core/examples/collect_once.vive demo
```

```json
{"status":"ok","result":42}
```

To name a comparison or select a subset of fields, instantiate a
function at module scope.

<!-- vive:check -->
```vive
import std.record_fields (EqualFields)
record Cursor repr C start count:word tag:u8 derive copy forget

instantiate EqualFields same_cursor Cursor Cursor(..)
```

`same_cursor(&a, &b)?` returns 0 at the first mismatch and 1 if
all fields match. For just two fields, use the list form
`instantiate EqualFields(same_cursor, Cursor, [start, count])`.
Each selected field must support `!=`.
Integer arrays and slices compare by length and contents. Comparing
two inline array fields borrows their storage and skips record padding.
See the [signed samples and byte flags](../core/tests/integration/packages/record-client.vive).

Use `==` or `!=` on two byte ranges, including quoted byte literals.
For example, `guard data[..4] == "RIFF"` checks a four-byte prefix.
It refuses if the window is too short or any byte differs.
Use `"\u{ff}"` for the Unicode scalar U+00FF (two UTF-8 bytes, C3 BF)
and `b"\xff"` for the single byte FF. Neither form adds a terminator.
To measure a literal or take its suffix, count decoded bytes.
`"é.\0".len` is 4, and `"é.\0"[2..]` selects the dot and the zero byte.
Pass that range directly to a reader with `read("é.\0"[2..])?`.

You can also compare typed integer windows. For example,
use one function for different element widths.

<!-- vive:check -->
```vive
fn same<T>(left right:view<T>):bool => left == right
```

The comparison borrows both windows and allows them to overlap.
Vive infers `integer(T)` and `bytePlain(T)`. Each caller must supply
the same unrestricted integer type on both sides. Either operand
can also be a `mutview<T>`. [Compare overlapping samples](../core/tests/integration/object_views/README.md)

For unsigned octets, arrays, slices, typed windows and byte ranges can
also be compared with one another. For example, if `label` is a
borrowed `u8[]`, use `label == "hbm"`. The comparison borrows the
label through its last byte. [Query after a scoped edit](../core/tests/integration/object_views/access.vive)

For a variant field in an indexed row, the same library can generate
a getter for a single-payload alternative. See [borrowing from an
opaque buffer](../core/design/packages.md#borrow-a-variant-payload-from-an-opaque-buffer).

### Build a record that owns several collections

`let ..result` declares a vacant local for each field of the typed
result. Fill the fields in the order you want, then use `pack result ..`
to transfer them in declaration order. Changing a field type updates
the corresponding local, including when the type depends on `T`.
Inside `static for left in [row.value]`, `pack pair ..` reads
`row.value` for the field `left`. `unpack pair ..` writes it back to
the same place. If a family binds `{left}` to `row.value`, both
commands use that field when no local `left` exists. To unpack into
fresh locals named after all the fields, write `let ..pair` first.

<!-- vive:check -->
```vive
import std.acquire (Acquire)
import std.bit_indices (EachBit)

record Selection<T> indices:buffer<word> rows:slots<T>

fn select_rows<T>(mask limit:word) -> result:Selection<T>
  let ..result
  expand Acquire buffer.init indices limit
  expand Acquire slots.init rows limit
  expand EachBit i mask
    buffer.put indices i ?
  pack result ..
```

In a package, select `std = { modules = ["acquire", "bit_indices"] }`.
[`Acquire`](../core/std/acquire.vive) calls the named initializer,
then sets up cleanup on refusal for its destination.
If a later operation refuses, the handlers release the owners in
reverse order. Transfer them at the end of the scope so they remain
available to those handlers.

Use [`EachBit`](../core/std/bit_indices.vive) to visit set bits from lowest to
highest. The fragment starts with a private word, even if the mask is a byte.
`expand EachBit i mask & enabled` evaluates the intersection once.
A zero mask skips the body. See the
[complete selection example](../core/tests/integration/packages/record-client.vive).

To consume a mask in place, `expand DrainBits i bits` clears the
current bit before entering the indented body.
Use `expand ScanBits i bits` to clear the current bit after the body
finishes. Breaking out of the scan leaves that bit and the higher bits
in `bits`. Keep the mask unchanged in the body and let each continuing
iteration reach the end. Use `DrainBits` if the body needs `continue`.

To hold a host allocation in a collection, put a private token next to
the data it protects. A [C disposer](../core/design/packages.md#retain-a-host-owner)
releases the token when Vive drops the item.

For a local that stays in the block, write `using pin := claim(page)?`
or `using pin:PagePin := claim(page)?` to specify its type. To fill
an existing vacant place, use `using pin = claim(page)?`. If an
operation has already initialized the place, write `using pin`.
Indent a body beneath any of these forms to release the pin at the end of
that body. Keep every operation that needs the pin inside the scope.
Vive releases it on the way out, including on early return and loop
exit. On refusal, an earlier handler sees the owners it held when
installed. See [the scope rules](spec/SPEC.md#scoped-disposal).

In a function returning one word, `using pin := claim(page)? or return 0`
returns zero if the claim refuses. On success, later lines can use the pin
until the block ends. A later refusal goes to the enclosing handler.

To transfer a pin on success, write `using on fail pin := claim(page)?`.
This installs `on fail drop(pin)` after the claim succeeds. A later `?`
that reaches this handler releases the pin. On success, move it into
the result or consume it in the block. Use `using on fail pin` to
mark a place that already holds the pin.

For a function with `-> data:buffer<u8> ! error:word`, write
`using on fail data = byte_buffer_zeroed(size)? or fail 12`.
If allocation refuses, the function exits with error 12. On success,
a later refusal can release `data`. An inline `or fail` takes the same
exit as an explicit `fail` and bypasses enclosing refusal handlers.
[OS argument reader](../core/std/os.vive)

A successful call can return a nonzero diagnostic. For an editable
word `issue`, write `issue = read_status(input)?` followed by
`guard issue == 0`. The handlers run if the call refuses or returns a
nonzero code. With `if issue != 0 then fail` the nonzero case exits the
procedure immediately. It closes `using` scopes but skips `on fail`
and `using on fail` handlers. A handle stored as a plain integer has
no automatic disposer.

For a fresh owner that goes straight into storage, write
`vector_push(edit items, claim(page)?)?`. If the push returns the pin
on refusal, Vive drops it. Pass a named `move pin` to keep that pin
for a retry. To append without growing the buffer, use
[`vector_push_reserved`](../core/std/owned-vector.md#choose-an-edit).

### Find the size of a native row

A `view<T>` or `mutview<T>` has a `.stride` in bytes. The compiler
knows it as soon as it specializes `T`. You can read it without
opening the view, allocating a row or asking C++ for its size.

<!-- vive:check -->
```vive
fn row_size<T>() -> size:word
  let rows:view<T>
  return rows.stride
```

For the `Cursor` above, `row_size<Cursor>()?` returns 24. The fields
occupy 17 bytes. Seven bytes of padding align the next row. The
[standard library](../core/std/byte_views.vive) uses the stride to
refuse a byte region that ends partway through a row.

To lend typed rows to a byte reader, pass `view_bytes(rows)?`. For
example, a `mutview<u32>` can lend its bytes in native order, then
resume word edits when the byte loan ends. Use `view_bytes_mut(rows)?`
for a byte writer. Both require an element type with no padding that
admits every bit pattern, so the padded `Cursor` does not qualify.
[Borrow a whole range or a few rows](../core/tests/integration/object_views/README.md)

To edit two disjoint regions at once, use
`tags, values := byte_views_mut<u32,word>(data, n, offset, m)?`.
This lends `n` tags starting at byte zero and `m` values starting at
byte `offset`. To keep both parts as bytes, use
`left, right := byte_split_mut(data, offset)?`. You can split either
part again. [Bounds, alignment and gaps](../core/tests/integration/object_views/README.md#borrow-two-writable-regions)

If a private owner holds native storage, declare an
[`extern region`](../core/design/packages.md#borrow-a-native-allocation)
in its module. Callers borrow `mutbytes` from the owner and can use
`byte_view_mut<T>` to edit the rows in place. For read-only storage,
borrow `T[]` through a reference to the owner. Its extent counts
rows, so `u8[]` reads bytes and `bytes[]` reads byte descriptors.

To construct directly in vacant storage, declare
`extern region fn fill(address:word, seed:&Seed) -> dispose:word = initialize via make`.
The `make` worker borrows `&Seed` and returns the value to store.
On success, release it with the returned disposer after its last use.
See the [pin example](../core/std/native-services.md#reference-counted-native-storage)
for a library owner that handles disposal.

For a typed view, you can declare `type Item<T> = Row<T>` before
`record Row<T> repr C amount:T derive copy forget`. A function with
`edit rows:mutview<Item<word>>` can write `rows[i].amount += 1`. To name the
whole view, write `type Items = Writable<Item<word>>`. The declaration
`type Writable<T> = mutview<T>` can follow it.

In a type annotation, use `T[n]` for an array of `n` items and `T[]`
for a shared slice. For example, `u8[4][2]` holds two four-byte rows.
Keep each integer together. Binary, hexadecimal and decimal counts allow
digit separators, as in `u8[0b1000]`, `u8[0x10]` or `u8[1_024]`.
`&u8[4]` borrows one complete row. A return type such as `u8[]@row`
names the input that keeps the slice alive. Use the same notation in
calls. For example, `sizeof<u8[4]>()` returns 4, and
`keep<u8[4]>(row)?` passes a four-byte row to a generic procedure.
After `methods first`, `row.first<u8[4],word>(n)?` supplies the same
arguments as `first<u8[4],word>(row,n)?`.
If a helper takes two shared slices, `choose(row.items,row.items)?`
lends the same array twice. If the first input takes an array value,
`choose(row.items,row.items[start..])?` copies the value and lends
the suffix. Finish using a returned slice
before editing `row.items`. To lend the old contents while editing
the row, bind `saved := row.items` first and lend `saved`.
For a shared reference input such as `&word[2]`, a local array
name also lends the original array. A bare field such as `row.items`
lends a snapshot to this input. Pass `&row.items` to lend the field.
If `cells := part(&items)?` borrows `items`, finish using `cells`
and any slices borrowed from it. You can then edit `items` and
assign `cells = items[..]` to read the updated array.
With `held := items[..]`, you can still pass `items` to a reader or to
a helper that edits a private `val` copy. Neither changes `held`.
Array counts can use parentheses and members of an imported code family.
For example, `sizeof<u8[(Width::*.len + 1) * 2]>()` returns 6 when `Width`
has two members.

For a borrowed host schema, write `host Group rows:Row[]` or indent the
typed fields below `host Group`. Each `group.rows[i]` borrows a `Row`
and refuses if `i` is outside the slice. You can name the borrow with
`rows:Row[] := group.rows` and use an alias of `Row[]` in either annotation.
Write `view row := group.rows[i]` when you want the compiler to require a
host record or slice at this binding. If `view` is the name of a tuple
result, separate it from the next name, as in `view, n := pair()?`.
Fields and slice elements are read-only. To edit a scalar locally, copy
it with `amount := row.amount`. A copy such as `saved := rows` borrows
the same records. To update the original, call the host. After a callback
that can replace the records, project `group.rows` again.
[Host fields and callbacks](spec/SPEC.md#borrowing-application-records-in-framed-procedures)

To keep a native region borrowed after a helper returns, name the
retained owner on each result, as in `rows:mutview<u32>@book`.
The helper may reach the allocation through `edit book.page`.
[Return views of an owned region](../core/design/packages.md#return-views-of-an-owned-region)

### Read a table shared with native code

Inside a package function, `static bytes palette` brings a
[generated byte array](../core/design/packages.md#compute-a-shared-byte-array-at-build-time)
into scope. Use `` static bytes palette as `color-table` `` to choose a local name.
Inside a fragment, the view stays private even when a syntax input supplies `as`.
Read `colors[i]`, take a window or pass it to a function expecting
`bytes`. You need no input parameter or per-call initialization.

### Read or edit packed fields in place

When every element has the same layout, put it on the parameter.
With `samples:bytes<u24be>`, `samples[1]` reads the second big-endian
24-bit number. `samples.len` counts complete numbers, and `samples.stride`
is 3 bytes. `samples.bytes` includes any trailing bytes. A plain `bytes` or
`mutbytes` view has stride 1. You can read the stride before opening
either kind of view. Use `mutbytes<u24be>` for an editable destination. See the [converter](../core/tests/integration/object_views/README.md)
that changes the byte order and preserves the tail.
You can share `pub signature Samples(samples:bytes<u24be>)`. A type named
`u24be` in either file leaves the three-byte format unchanged.

Both bounds in `samples[first, count]` count fields. With this layout,
`samples[1, 2]` spans six bytes starting at byte three. The
[`sourceFramed` check](../core/tests/integration/source_forms/logical_calls/windows.py)
tracks both element bounds and the checked conversion to bytes, even when a
later argument changes a bound.

Give a byte sequence a named layout when the same storage has several
interpretations. Save these files together. The first exports the
layout and the second imports it.

```vive
# wire.vive
pub packed Packet words:u32le halves:u16be marker:u16be[3]
```

```vive
# update.vive
import wire (Packet)

fn update(edit data:mutbytes<Packet>, payload:word)
  data.words[0] = payload
  data.marker ^= 0x0101
```

`data.words[i]` reads or writes the four bytes starting at byte `4 * i`.
`data.marker` selects the two bytes starting at byte 3, so its high
byte shares storage with the last byte of `data.words[0]`. Given four
bytes and a fitting payload, `update` writes the payload and then refuses
at the marker. Each access checks the complete field in order.

With a byte array `data` in each row, `place m = rows[i].data.Packet.marker`
selects the row once. Changing `i` leaves `m` on the original row.
Each read sees the current bytes. [Assigning to `m`](../core/tests/integration/source_forms/logical_calls/packed.py)
requires editable storage. To bind two names, use
`place rows[i].data.Packet(words marker)`. Use `place rows[i].data.Packet(..)`
to bind all three. With `data:mutbytes<Packet>`, write `place data(..)`.
In a fragment, `local words marker` lets `(..)` bind those names privately.

Given `rows:view<Row>` and `data:u8[7]` in each row,
`rows[i].data.len` returns 7 and `rows[i].data.Packet.halves.len` returns 3.
Each evaluates its index once and refuses if the row is missing.

Use `src:bytes<Packet>` for a reader. `src.len` counts bytes and
`src.words.len` counts complete words. A caller with a raw byte view
can pass `src.Packet` or `edit dst.Packet` to a typed procedure. A
single field can be selected directly as `src.Packet.marker`. In another
module of the same package, `import wire (Packet as P)` lets you use
`src.P.marker`. The usual shared and exclusive loans apply to the
backing sequence.

The order of a window and a field matters. `src[4,12].words` opens
12 bytes at byte 4 and interprets them as three words.
`src.words[4,12]` opens 12 words starting at word 4.
Both forms can be passed or returned directly. Continue with
`src[4,12].words[1,2]` to select the last two words of the first window.

For `raw:slice<u8>`, `raw[a..].Packet[b..].marker` reads two bytes at
offset `a + b + 3`. In `raw[a..].Packet.words[b..][0]`, the second
cut counts words, so the read starts at byte `a + 4*b`.

In `inspect(src[4,12].words[i,n], tick(edit i)?)?`, the first window
must fit before `tick` runs. Vive reads `i` and `n` and checks their
conversion to bytes before `tick`. The call checks whether that saved
interval fits after `tick` runs. With a word `span`, bind the range
first and pass the local directly.

Use `for i, value in src[start,size].words` to visit complete words
from index zero. The byte window opens once, before the loop. Use
`src[start,size].bytes` to visit every byte, including the tail.
[Executable example](../core/tests/integration/source_forms/logical_calls/windows.py)

For a sequence of `u8`, write `data.u32le[@at]` to read four bytes at
byte offset `at` as one little-endian word. Use it on an array, a
buffer, a borrowed slice or a view. An editable array, buffer or view
also accepts `data.u32le[@at] = value`. No copy of the sequence is needed.
If `value` is a `u32`, write it directly. The store can also use a
fresh result such as `data[at] = encode(pixel)?`. Arithmetic keeps its
original width, and a value too large for the field still refuses.

Use `data.u32le[i]` to count cells. Cell 1 starts at byte 4.
The aliases in [byte_layouts.vive](../core/std/byte_layouts.vive) keep
the same units. In `src.LE32[@pos + stride]`, the entire sum is a byte offset. With a
parameter `row:LE32`, write `row[pos]` for a cell or `row[@pos]` for a
byte offset. On `01 02 03 04 05`, `row[@1]` reads `0x05040302`.
`row[1]` and `row[@2]` both refuse because fewer than four bytes remain.
The extent check also applies inside a wrapping function.

For a runtime byte order, write `data.u16(order)[i]` or
`data.u16(order)[@offset]`. Zero selects little endian, any other
value selects big endian. In `data[start..].u16(order)[i] += delta`,
both the read and the write use the order and index selected before
`delta` runs.

You can name a layout for the values your program works with.

<!-- vive:check -->
```vive
type Samples = bytes<u24be>

fn read_sample data:bytes i:word -> sample:word
  return data.Samples[i]
```

`data.Samples[i,n]` borrows `n` complete samples starting at sample
`i`. `data[start,size].Samples` takes a byte window first. You can
also use `packet.data.Samples` on a fixed array of octets in a record
or `src.Samples` on a borrowed `buffer<u8>`. Pass the result to
another procedure without copying the bytes. An edit requires exclusive
access to the underlying storage.

In an imported family or fragment, `data.Samples` uses the layout in
the defining file. Write `data.{layout}` to use a layout name the
caller supplies as an argument. A [place alias or loop item](../core/tests/integration/source_forms/logical_calls/packed.py)
keeps that choice. In `invoke first(data.{layout}[i..], sample)?`,
the layout must be visible to the caller. An [imported signature](../core/tests/integration/packages/import_templates.py)
such as `signature Read(src.Samples:bytes)` also keeps the defining
file's layout. In `fn first(..Read):word => Samples[0]`, the opened
place reads from `src`.

An indexed row can hold a fixed byte array, as in
`rows[i].data.Samples[j] += delta`. Vive evaluates each coordinate
once and reads the old cell before evaluating `delta`.
The window `rows[i].data.Samples[j..]` contains the complete samples
from `j` to the end of that row. A simple read selects the array
before evaluating `j`. If computing `j` could replace the array,
Vive may have to save it. Compute the index first if you want to
read the updated array.

If `next` edits only a separate scalar cursor, you can write
`rows[i].data.Samples[next(edit cursor)?]` without copying the
array. This also works for typed elements in nested storage, as in
`rows[i][next(edit cursor)?]` where each row owns a buffer.

Use `f32le`, `f32be`, `f64le` or `f64be` for encoded floating-point
fields. For example, `dst.f32le[j] = src.f32be[i]` swaps byte order
while preserving signed zero and every NaN payload. To work with
the encoding directly, use `f32.from_bits(raw)` and `sample.bits`.

Write `f32.inf`, `-f32.inf` or `f32.nan` for a typed infinity or quiet
NaN. The same names work on `f64`, a parameter `F:float` and
transparent aliases. For example, `-F.inf < x && x < F.inf` tests
whether `x:F` is finite at either precision. Use
`f32.nan.bits` to get its exact encoding or `f32.from_bits(raw)` to
choose a different payload.

To convert a float to an integer, use the integer type as a function.
`u8(x)?` takes the whole part toward zero, so 255.9 gives 255 and
−0.75 gives zero. It refuses −1, 256, infinities and NaNs. The same
rule applies to a named domain or an integer parameter.

For integers, choose `u8(x)` to check that the value fits or
`u8.from_bits(x)` to keep the low eight bits. A signed value's
`.bits` extends the sign to a full word. `word.from_bits(x)`
keeps all 64 bits. With `T:integer`, use `T.bit_width` and
`T.is_signed` to handle different integer representations. See
[bit conversions](spec/SPEC.md#floating-values-in-logical-frames).

Conditions require a Boolean. For a signed integer, write
`if enabled != 0 && advance_step(edit step)? != 0`. A negative
`enabled` runs the call once and zero skips it. Use `enabled == 0`
to test for zero. A Boolean result can return the comparison directly,
as in `fn nonzero<T:integer>(n:T):bool => n != 0`.
[Integer conditions](../core/tests/integration/integers/kernels.vive)

If `a` and `b` are shared Boolean loans, `guard (if pick then a else b)`
reads only the selected loan. In arithmetic the same rule applies.
If `hold` returns `&u8`, `(if pick then hold(&x)? else hold(&y)?) +% 1`
reads the chosen byte and wraps at eight bits.
With local bytes `x` and `y`, `r := if pick then hold(x)? else &y`
keeps a reference. To pass the loan directly, write
`r := hold(if pick then hold(&x)? else &y)?`.
A bare byte lends its value at call entry. If
another argument edits the byte, the call sees the earlier value.
An explicit `&x` opens the loan immediately and prevents that edit.
If `larger(a b:&u8):&u8@a|b` lends either input,
`r := if pick then larger(&x,&y)? else &y` does too. Finish reading
`r` before editing either byte.
Two procedures can take matching loans in different positions.
If each can lend a byte from `x` or a field of `row`, write
`r := if pick then left(&x,&row)? else right(&row,&x)?`.
The selected call evaluates its arguments from left to right.
Write `r:u8 := …` to copy the chosen byte instead.

Passing `row` to a shared input lends it at call entry, so the callee
sees an edit by a later argument. A named array works the same way.
Both arms can lend fresh owned values if they supply those lenders
in matching type order.
See [`choose_lent`](../core/tests/integration/place_values/values.vive).
If only one arm needs a fresh owner, finish reading its loan in that arm.

### Choose arithmetic defaults

By default a failed integer operation or conversion refuses. To end the
computation on such a failure, pin the function to `[trap]`. A Surface
body in a [split module](../core/design/packages.md#mix-surface-and-core-procedures)
uses the policy at its shared `fn` declaration.

<!-- vive:check -->
```vive
pub fn step [trap] (n:u8):u8 => n + 1
```

`step(254)` returns 255. At 255 the addition faults and unwinds the call
stack, bypassing `on fail`. An explicit `+%` still wraps. A failed bounds
check or a refused call inside `step` would still use its refusal handler.

Choose the default type and arithmetic policy independently.
Here `previous(0)` returns the maximum word.

<!-- vive:check -->
```vive
places: word
arithmetic wrapping
pub fn previous n => n - 1
```

Use `instantiate Counters word` to emit the declarations in a family.
Each function uses the policy where it was defined. Your own policy stays
in effect after instantiation.
[Example with checked and wrapping subtraction](../core/tests/integration/source_forms/logical_calls/families.py)

### Use the caller’s floating-point environment

For a module of native floating formulas, add `ambient` to the word
arithmetic policy. For example, the quotient in `duration` rounds
according to the calling thread's floating-point controls.

<!-- vive:check -->
```vive
arithmetic wrapping ambient
fn duration(cycles rate:f64):f64 => cycles / rate
fn average [checked] (x y:f64):f64 => (x + y) / 2
```

The `[checked]` pin gives `average` ordinary floating operations and
checked word arithmetic. A `[checked ambient]` pin keeps the word checks
and selects native floating operators. For a single region of a formula,
use `with ambient` and indent the statements it covers. Grant native
authority to the file that emits the operators.
[Package example](../core/design/packages.md#use-the-callers-floating-point-rounding-mode)

When a C provider sets the rounding mode for a synchronous callback,
declare it with `extern c noescape ambient fn … via handler`. The callback
and its callees must preserve that mode. Vive checks the implementation
selected for each generic call. A strict caller gets its own controls
back when the provider returns, even if the callback refuses.
[Callback and rounding example](../core/tests/integration/foreign_callback/rounding.vive)

In a [native binding](../core/spec/examples/grouped-provider.vive), name a grouped input
by its full path. This works for an address such as `*reader.fp`, a byte view
in `end(reader.src)`, a callback capture and a protocol operand.

A scoped C driver can carry several views in one opaque context.
For example, `via add_weight(weights, dst)` binds the first two
driver inputs in declaration order. C supplies the remaining callback
arguments. To update the tally in `dst`, both declarations must
grant edit access. The [weighted scanner](../core/tests/integration/foreign_callback/loans.vive)
shows the two signatures and their caller.

Use `max(a b c)` to select the largest of three values. Both `min` and `max`
accept two or more operands. Each step combines the previous result with
the next operand, so `max(a b c)` evaluates exactly like `max(max(a b), c)`.

Use `min` and `max` on signed integers just as you would use `<`.
For a signed `n:i64`, `min(max(n, -16), 15)` limits the result
to the range from −16 through 15. The literals inherit the type of
`n`. You can also give the operands different integer types when
one contains the full range of the other. See the [nested example](../core/tests/integration/integers/kernels.vive).

A selection keeps the common operand width. For `x:u8`,
`max(x, 255) +% 1` yields zero. You can write `255` as `0xff`
or `0b1111_1111`. An underscore separates digits in any base.
Use `word(max(x, 255)) + 1`
to get 256. In `if keep then x else 255 +% 1`, the alternative
wraps at eight bits, even if the receiver is a word.
In `min(255 +% 1, 2, x)`, the first two operands also take the
width of `x`. The sum wraps to zero and the minimum is zero.
If an imported fragment uses the built-in `min`, defining your own
`min` leaves that operation intact. Pass `min` as a syntax argument
to let the fragment call your procedure. A visible constructor also
takes precedence over a word operation. With `import bits (Choice as min)`,
`min(7)` constructs a `Choice`. A local function named `Choice`
cannot replace a constructor written in a fragment's body, even if
the caller and the fragment share a file.
For a `u8` field and two words `x` and `y`,
`set level(value: min(x y))?` checks the **selected** word.

In an ambient scope, `max(a,b)` selects the second floating value when
`a < b`. For `min(a,b)`, the test is `b < a`. Both preserve the first
operand's bits on a tie or unordered comparison. For example, `min(-0.0,0.0)`
yields negative zero. If either operand is NaN, the result is the first
operand, including its sign and payload. The comparison observes the native
floating environment and requires the module's ambient grant.

### Give an integer its own type

Use `domain` for values that callers must distinguish even when their
representations are identical. Use `type` for another name for the same type.

<!-- vive:check -->
```vive
pub domain Octet = u8
pub fn invert(x:Octet):Octet => ~x
```

`invert` returns 255 at zero. `Octet` inherits eight-bit arithmetic from
`u8`. To pass a `u8` value as an `Octet`, convert it with `Octet(value)`.

If `units.vive` exports `pub domain Volume = 0..=1000`, write
`import units as u` and convert with `v := u.Volume(raw)`.
To use `Volume(raw)` without a qualifier, select `import units (Volume)`.
Both calls refuse when `raw` exceeds 1000. Assigning a `word` such as
`raw` directly to a `u.Volume` slot gives `S_TYPE`. The suggested
conversion uses a name in the importing file's scope.

Use an interval to give each value a checked range. `domain Count = 0..20`
ends at 19. `domain Count = 0..=20` ends at 20. The bounds may select
built-in limits, as in `domain Below = i8.min..0`. `domain Done = 0`
accepts only zero. Read the first and last legal values as `Count.min`
and `Count.max`. Choose an explicit representation before using bits,
shifts or wrapping arithmetic on an interval, for example `u8(count) << 2`.

### Widen a value and keep the original arithmetic

A declared integer destination can accept a narrower integer of
the same signedness when every value fits. Here the comparison and assignment
widen `floor` to `i16`. Neither can refuse.

<!-- vive:check -->
```vive
fn raise_floor(floor:i8, score:i16) -> result:i16
  result = score
  if floor > score
    result = floor
```

Two typed operands can also share an integer domain for arithmetic
and bitwise operations. In `i16(raw + 1) + base`, if `raw` is a `u8`
and `base` an `i16`, the inner addition still refuses at 255.
Its result then widens to `i16` for the outer addition. A literal,
a shift count or a wider assignment target leaves the operand’s
domain unchanged. A call with a literal argument still supplies its
result type. For `v:u8` equal to 255, `1 +% v` yields 0 and `word(1) +% v`
yields 256. When bounds and signedness agree, choose the wider
representation. Convert explicitly between `u64` and `word`. Wrapping and bitwise
operations still require an unrestricted result.
A Boolean field or array element contributes 0 or 1. With `bit:bool`,
`-1 + row.bit` gives an `i64` equal to −1 or 0.

If `result` is an `i16`, write `result = floor +% 1`. The addition
wraps at eight bits before the result widens. Use `i16(floor) + 1`
to add at sixteen bits instead.

You can use a signed integer as a storage index. For `i:i8`,
`items[i + 1]` reads element zero when `i` is −1. The addition
happens in `i8` before the access checks that its result is
nonnegative and within bounds. The same rule applies when you
write `items[i]` or borrow `&items[i]`.

For a byte index `i`, `items[i + 1]` refuses at 255. Write
`items[i +% 1]` to wrap to zero or `items[word(i) + 1]` to reach
index 256. Each access still checks the bounds of `items`.

If two names denote the same restricted range, converting between
them just copies the value. See the [integer examples](../core/tests/integration/integers/kernels.vive).

When `x` is a `u16`, `word(x)` is still at most 65,535.
In `dst.u16le[i] = word(x)`, the optimizer can prove the value fits
and keep the independent check that two bytes fit at offset `i`.

For a byte field, write `if header.kind == 255`. The byte
and the literal have the same ordering as their full word values,
so the compiler can test them directly. A type whose range includes
negative numbers keeps its signed comparison.

Without a receiving type, `delta := -4` and `low := i64.min` bind an
`i64`. With two literal expressions, a negative integer makes the
comparison signed. Both `-1 < 0` and `~0 == (-2 + 1)` are true.
For an all-ones word mask, use `word.max`.

Vive evaluates inputs in order. In `digits(state, word(x))`, the
conversion cannot change `state`. In `digits(state, word(Tick(edit state)))`,
the first input keeps its original value because `Tick` can change it.
Use `word(x)` for an unsigned 64-bit conversion. A transparent alias
such as `type Count = word` gives `Count(x)` the same conversion.
The name `Word` refers to your own declaration.

In `x = word(next()?)`, the assignment happens only after `next` succeeds
and its value fits a word. If `next` promises the same fresh word on both
exits, `x = next()?` also publishes that word on refusal.

You can widen both the arguments and the result of a call.

<!-- vive:check -->
```vive
places: word
record Quote repr C base:u16 fee:u8 fallback derive copy forget

fn total(base fee:u16) -> due:u16 => base + fee

fn receipt(q:Quote) -> amount
  amount = q.fallback
  on fail
    return amount
  amount = total(..q)?
```

`..q` selects `base` and `fee` by name. The fee widens to `u16`.
The sum is still checked at 16 bits. On success it widens to a
`word`. On overflow, `amount` still holds the fallback.

In `if try invoke total(q.base, q.fee, due)`, the fee also widens to `u16`.
A later argument can edit `q.fee` without changing the input already
read. The output `due` uses the declared type `u16`. With a generic
`fn total<T:integer>(base fee:T):T`, the same inputs select `u16` for
both the sum and the vacant result. In `invoke total(q.base, 1, due)`,
`1` must fit the type of `q.base`. With only integer literals as inputs,
an existing typed vacant result can supply the width. A trailing
read-only literal in `edit.call` takes the selected input type as well.
For example, `-0.0` at an `f32` input is negative zero in binary32.

When `enabled(x)` returns a boolean on success, write
`count:word := enabled(x)?` to receive zero or one. Aliases of
either type work the same way.

### Compute with a type's bit layout

Use a type’s properties to write a single operation for both float formats.

<!-- vive:check -->
```vive
fn exponent<F:float>(x:F):word => x.bits[F.fraction_bits,F.exponent_bits]
```

This extracts the encoded exponent. For a normal finite value, subtract
`F.exponent_bias` in a signed domain to get the power of two.
`F.bit_width` counts the stored bits. `F.bit_mask` selects all of
them and `F.msb_mask` selects the top bit. These properties also work
on integer types. For a signed endpoint, `i8.min.bits` gives the
sign-extended word and `i8.min.bits & i8.bit_mask` gives 128.

Apply a generic type alias before selecting a member. Given
`type Sample<T> = T`, `Sample<u16>.msb_mask` gives 32768 and
`Sample<f32>.inf.bits` gives `0x7f800000`. The opening `<` touches
the name. A space before it selects comparison.

In a generic function, the same properties produce words at
specialization. For example, `fn one<F:float>():word => F.exponent_bias << F.fraction_bits`
returns the encoding of 1. `one<f32>()?` gives `0x3f800000` and
`one<f64>()?` gives `0x3ff0000000000000`. A bit window accepts
`T.bit_width`, `F.fraction_bits` or `F.exponent_bits` as its count.
See [both calls and a signed sort key](../core/tests/integration/integers/generic.vive).

Use `flags & ~mask` to clear the bits selected by `mask`.
The complement keeps the operand’s width. With a `u8` called `b`,
`word(~b)` flips eight bits and then widens. `~word(b)` flips all
64 bits. Literal arithmetic takes its width from a typed peer or
destination. For example, `b ^ ~0` uses the same mask as `b ^ 255`.
A shift count is independent. In `step := 1 << b` the data defaults
to a word, so `b = 8` gives 256. With a signed integer, `~x` equals
`-1 - x`.
The [library's finiteness test](../core/std/ieee_bits.vive) uses
`F.inf.bits` to test for an all-ones exponent.

To read the highest stored bit of a scalar, write `sample.msb`.
For a float, this is its sign bit. Use `x.low` and `x.high` to
split the stored representation into equal halves. For a word,
`x.high` is `x >> 32` and `x.low` is `x & u32.max`. For an
`i8` holding −2, the stored bits are `0xfe`, so `x.high` is 15
and `x.low` is 14. The same rule applies to `cells[i].high` when
`cells[i]` is an `i8`. A record field named `high` takes precedence.
All three numeric selectors return words.
You can bind both halves by name. For example, `high low := ..d`
gives two local words in the [long division routine](../core/std/word_product.vive).

Read the sign of a binary32 `sample` with `sample.msb`, its
exponent with `sample.bits[23,8]` and its fraction with
`sample.bits[..23]`. The same selectors work on integers and
words. On a word, `x.bits` reads `x` itself. Each selector returns a
word. Use a constant width from 0 through 64. For example,
`x.bits[..word.bit_width]` reads `x` before a later operand edits it.
For a word input and a vacant output, `invoke echo(x.bits[..3], out)?`
passes the low three bits.
You can read the bits of a numeric limit directly.
For example, `i64.min.bits` is `0x8000000000000000`.
[Bit positions and shift checks](spec/SPEC.md#select-bits-of-a-scalar)

Select a range first when the **whole record** must fit.

<!-- vive:check -->
```vive
fn increment(edit data:buffer<u8>, start:word)
  data[start,12].u16be[@2] += 1
```

This checks all 12 bytes before reading the two-byte field at offset 2.
It leaves the record unchanged on a short input or a value above 65,535.
A direct store such as `data.u32le[0] = data.u32le[1]` reads its value
before taking an exclusive loan for the write.

For consecutive fields, use `read data[at] u16be(a, b)` or
`write data[at] u16be(a, b)`. If the second field is short, the first
is already committed. To visit only complete fields, use
`for value in data.u32le`. Shared storage always stays read-only.

### Forward template arguments

Use `..` where several arguments already have their parameter names.
Here `expand Add(result, .., 1)` expands to `expand Add(result, x, y, 1)`.
The declaration loop supplies `name` and `T` to `instantiate Sum ..`.

<!-- vive:check -->
```vive
fragment Add(place dst, x, y, extra)
  dst = x + y + extra

family Sum(name, T)
  pub fn name(x y:T) -> result:T
    expand Add(result, .., 1)
    return result

static for name T in [(add_offset, word)]
  instantiate Sum ..
```

A captured fragment input can use a place name such as `` `true` ``.
For `` fragment Add(place `true`, n:word) ``, `expand Add(.., 7)` passes
the enclosing place named `true` and the number 7.

A call can also forward a private place with a keyword name. If
`pick` takes `` `read`:word ``, `pick(..)?` passes the fragment's
`read`. Inside `static for read in [item]`, both `pick(read)?`
and `pick(..)?` pass `item`. After the loop they use the private
`read` again. In `static for chosen in [read]`, use `chosen` to read
that same private place. In `[read[take]]`, both the array `read`
and its index `take` can be private. If `move` is a private record,
`[move.max]` selects its field even when a type is also named `move`.
In `[data[family::Last]]`, `data` can be private while a supplied
`syntax family` selects the caller’s codes. If the fragment declares
`syntax family=Slot` and you omit it, `Slot` belongs to the fragment.
Passing an array gives the fragment no access to other caller names.

Forwarding uses the formal’s spelling. In a fragment that declares
`local {value}`, a forwarded `{value}` names the private place.
For a plain `value` formal, pass `{value}` explicitly. The range
can use only the fragment’s inputs and locals.
For `fn bump(edit item:word):word`, a function or fragment can write
`static for item in [row.value data[Slot::Last]]` and call `bump(..)?`.
Each call edits the selected place, just like `bump(edit item)?`.
A column shadows an enclosing local or worker input named `item` until the row
ends. In `fn(..Both)` with inherited roles `item` and `alt`, a row
`static for item in [alt]` makes `bump(..)?` edit `alt`. Passing `item`
to a fragment that forwards it selects the same place. Within that row,
`{item}` also selects `alt` unless an explicitly braced column is in scope.
For example, in `fn(item alt:word) => next(static for item in [alt] => next(..)?)?`,
the inner call forwards `alt` to `next`’s `item` input.
If `bump` declares `-> output:word`, create `let output:word` in the
row and write `invoke bump(..)?`. It edits the selected place and
initializes `output`.
Supply a caller’s array or index to the fragment explicitly.
[Binding rules](spec/SPEC.md#expand-declarations-at-compile-time)

### Pass a mixed input list through a template

Parentheses keep the comma between `base:word` and `delta:u8` inside
one argument. The indented addition completes the declaration opened
by `Named` and uses its wrapping arithmetic. The fragment passes two
values to that procedure. With `base = word.max`, `shifted` returns 6.

<!-- vive:check -->
```vive
family Named name inputs
  arithmetic wrapping
  fn name inputs -> result:word

instantiate Named offset (base:word, delta:u8)
  return base + word(delta)

fragment Apply syntax worker syntax inputs
  return worker inputs?

pub fn shifted(base:word) -> result:word
  expand Apply offset (base, u8(7))
```

### Capture a value in a fragment

To have a fragment guard an expression, declare a `syntax` parameter
and put the expression in parentheses. For example, `expand Set dst
(next(edit counter)?)` evaluates the call each time the body reaches a
use of the parameter. If the body skips every use, the counter is unchanged.

An ordinary parameter evaluates its argument once. Each
invocation gets a private place for the value. In `Head`, `using`
holds the supplied owner until the caller leaves the scope.

<!-- vive:check -->
```vive
fragment Head(place dst, block)
  using block
  dst = block[0]

fn parcel(x:word) -> item:owner
  owner.from item x ?

fn first(x:word) -> result:word
  expand Head(result, parcel(x)?)
```

To transfer an existing owner, write `expand Head(result, move item)`.
Runtime values and place aliases initialize in argument order before the
first body statement. If an initializer refuses, the caller takes
its refusal path immediately.

Give the parameter a type when it determines how the body should
compute. For example, `value:word` widens a byte into a private
word. The same annotation can describe an array or a view. For
example, `fragment Sum(static count, row:word[count], data:word[])`
takes an array of the chosen length and a read-only view. A type
parameter lets the caller choose the element width. If an alias name
contains a hyphen, quote it, as in `` value:`byte-lane` ``.

<!-- vive:check -->
```vive
fragment Twice syntax T place dst value:T
  dst = value + value

fn twice_byte(x:u8) -> n:word
  expand Twice(word, n, x)
```

For `x = 255`, this returns 510. With `expand Twice(word, n, x + 1)`,
the addition in the argument uses bytes and refuses at 255. Write
`word(x) + 1` to widen before adding.

Pass every caller place that the body uses, including the record
opened by `with edit` or the collection in `edit rows[i] as row?`.
When `bytes.load byte src 0 ?` creates `byte`, list `local byte` at
the end of the header, or accept `syntax byte` and let the caller
choose where the result goes. The same rule applies to `invoke`.
An input `x` of a local function can shadow the fragment’s `x`.
The function keeps the role name `x`, so `f(..)` takes the `x`
visible where you call it. In `fn(x:&Job) -> current:&word@x`,
the lender is the function's input. If the function has no input
named `x`, it can borrow from a captured `x`.
Inside a fragment, `suffix:bytes@edit := tail(edit)?` borrows
from the same `edit` that you pass to `tail`. If you bind a private
record `read`, both `read.len` and `scale(..read)?` select its fields
even when the caller has a `..read:Meta` input group. If `length` takes
`..read:Bounds`, `length(..)?` forwards those fields. Within a local
`fn(..read:Data)`, `read.src` and the lender in `bytes@read.src`
use the function’s inputs.
To use the caller’s group, declare `syntax source` and pass the
qualifier to `expand`. In `value(..source.inner)?`, `source` selects
the caller’s group and `inner` selects a group within it.
Passing the qualifier to another fragment keeps the same binding.
A declaration family takes syntax inputs. In `` family Make(name, `if`=2) ``,
write `` `if` `` for the supplied value and `if` to start a conditional.
The [family and static row example](../core/tests/integration/source_forms/logical_calls/native_templates.py)
uses a protected `else` column. It selects the column with `{else}` and
the row index with `` {`slot-index`} ``. The ordinary `else` arm stays literal.
Inside a worker, `` static for `item` in [alt] `` makes `read(..)?`
forward `alt` to `read`’s `item` role.
With `` family Build(name, `source-key`=Rows) ``, the loop
`` static for x in `source-key` `` reads the provider’s `Rows` by default.
Use `instantiate Build(first, Rows)` to select the caller’s table.

The same rule applies to each field of a generated layout. Suppose a
library defines `type Lane = u8` and `pub family Make name T` declares
`pub frame name x:Lane y:T`. If your file defines `type Lane = word`,
`instantiate Make Both Lane` gives `x` eight bits and `y` a full word.
[Runnable example](../core/tests/integration/source_forms/logical_calls/native_templates.py)

All four kinds of fragment input accept quoted names. When you quote
the name in the declaration, quote it again to read the input.
In the [worker example](../core/tests/integration/source_forms/logical_calls/native_templates.py),
`` static `fn` `` and `` place `word` `` leave `fn(x:word)` intact.
A bare syntax parameter leaves a quoted name literal, just as in
a declaration family. With `syntax Assign=Fixed`, `expand Assign n`
uses the default `Fixed`, while `` expand `Assign` n `` selects the
[fragment named Assign](tests/component/test_modules.py).
To supply the protected spelling itself, declare `` syntax `Assign` ``.
An explicit `{Assign}` also selects that input. For example, with
`` syntax `else` `` bound to `right`, `join({else}: 7)?` supplies `right`.
The [label and default example](../core/tests/integration/source_forms/logical_calls/native_templates.py)
also passes a private place through this spelling.
With `` syntax `T`=i ``, pass `` Fee_`T`_`T` `` to a helper that
reads a price from the named catalog. Omitting the input selects
`Fee_i_i`. Supplying `j` selects `Fee_j_j`. An edit to `Fee_i_j`
leaves the review unchanged.
If the input leads the name, as in `` `T`_`T`_Fee ``, the default
selects the provider’s `i_i_Fee`. Passing `i` selects the caller’s.

In a fragment with `static for T in [Next]`, a nested
`` static for U in [`T`] `` keeps the literal catalog `T` for
`U::Item` and `static for k in U`. Use `[T]` to select `Next`. If you declare
`` static for `T` in [Next] ``, the quoted operand selects `Next`,
even when an imported fragment forwards it to another fragment.
If `T` is a type and the column is bare, an inner
`` static for {U} in [`T`] `` selects that type in `sizeof<{U}>()`.
`{U}.bit_width` reads a visible record field if the cell names a
place. Otherwise it reads the property of `T`. For a procedure `T`,
`{U}(x)?` calls it unless the cell names a visible local worker.
`{U}<word>(x)?` applies the type argument to `T`.
If a fragment declares a bare `item` alongside `` syntax `item` ``,
`{item}` reads the private place and `` {`item`} `` selects the input.
Quote a hyphenated input in an interpolation, as in `` {`first-name`} ``.
A forwarding range `..` selects by role name across bare, quoted and
braced inputs. With `` syntax {`item`} ``, `next(..)?` can pass the
supplied place to `next(item:word)`.
If two nested loops bind `{item}` and `` `item` `` and there is no bare
`item` input, `expand Read(..)` forwards `{item}` for the `item` role.
Write `expand Read(item)` to supply a catalog named `item` from your file.
With `` fragment Read(syntax `item`) ``, both `expand Read(..)` and
`expand Read(item)` in `static for item in [source]` supply `source`.
If the helper reads `` `item`::One ``, the catalog is `source`.
This also holds in a typed input or a default. To keep the caller’s
literal name, pass it explicitly as `` expand Read(`item`) ``.
That name stays protected when the fragment forwards it to another call.
In a fragment with `syntax {item}`, `next(..)?` can supply the braced
input to `next(item:word)`. Write `next({item})?` inside a selection
over `item` to keep using that input.
If you supply `rows[Slot::Pick]`, forwarding reads your `Slot::Pick`.
The same rule holds for `Slot::*.len` and indexed columns like `Slot::rank[i]`.
In `rows[position(..)?]`, the inner call forwards the roles visible
where you wrote it.
Literal code names in a default belong to the template.
Within `static for i in [keys[Slot::Pick]]`, a forwarded `rows[i]`
uses the `Slot::Pick` from the loop's selector.

Suppose `family Make({item})` declares `fn run(n:word):word => next(..)?`.
With `instantiate Make(n)`, the call supplies `n` for `item`. A module
loop such as `static for item in [n]` can supply the same place.
A selection or live place named `item` inside `run` takes precedence.
Passing `next(..)?` to a fragment preserves the range’s original scope.
A default such as `term=next(..)?` can use earlier inputs.
In a code or table projection, `fragment Emit(static {width}=7, syntax tag={width})`
can name a row `row_{tag}`. The default produces `row_7`. Put the
static input first so its selection is available. A private `static n := 7`
in the body leaves a supplied `syntax {n}` alone. To let a deferred
`{n}` select a body column, declare `static {n} := 7` or
`static for {n} in [7]`.

Likewise, pass `` `min` `` explicitly for a user procedure named `min`.
For example, in `` fragment Put(syntax `out`) ``, the declaration
`` `out` := 7 `` binds the supplied name. After `expand Put(answer)`
the caller can read `answer`. A separate `out := 9` stays private.
For `syntax out`, a separate `` `out` := 9 `` stays private.
If you pass a type for `syntax T`, `sizeof<{T}>()` uses your type
even inside a `` static for `T` in [Local] `` in the fragment.
For `syntax {out}`, write `{out} := 7` to declare the supplied name
and `out := 9` to declare a private place.
With `` syntax `true` ``, `` `true`.value `` reads the supplied
input. `guard true` tests the Boolean literal.
In `fn(name count:word)`, `name` denotes the function input in the
body, including when `..` forwards it. Write `{name}` to select an
enclosing syntax input or static column.

A literal worker name stays private to the fragment. Here `run(0)`
returns 51. The worker adds its own `i` to the caller's `i` supplied
as `extra`. With `run(1)` the supplied block returns 50 from `pick`.

<!-- vive:check -->
```vive
fragment Choose(place dst, syntax extra)
  pick := fn(i:word):word
    ..body
    return i + extra
  dst = pick(i:1)?

pub fn run(tag:word):word
  i := 50
  let answer:word
  expand Choose(answer,i)
    if tag == 1 return i
  return answer
```

Enclose the `expand` and its block in `static for i in [40]`.
Now `run(0)` returns 41 and `run(1)` returns 40. The worker still
receives 1 if you declare `signature Args(i:word)` before `Choose` and write
`pick := fn(..Args):word`. The same rule applies when a declaration
loop, family or fragment supplies `i`. To read that supplied value
inside the worker, write `{i}`. If a loop selects `[Other, Args]` and only
`Args` declares `i`, the first worker reads the supplied value with
bare `i` and the second reads its own argument. With inputs `i` and `alt`, `` static for `i` in [alt] ``
lets `read(..)?` forward `alt` to an input named `i`.

To let the block name the worker's argument, pass its name to a
`syntax key` input and write `fn({key}:word)`. With `place value`
and `syntax key=value`, you can omit `key`. Inside the worker,
`{key}` reads its argument and `{value}` reads the captured place.
Declaring `syntax {key}=value` keeps those two reads distinct.
Bare `value` depends on who supplied the name. With the default
it names the argument. When the caller passes `value` as `key`,
it names the fragment's place. A call with `..` follows bare `value`.
In `fn({key}:&Row)`, the result `cell:&word@{key}`
can borrow a field from that input. Write `cell:&word@{key}|{value}`
if it can also borrow from the captured place. If the caller passes
`held` for `value`, write `@{value}`. The caller's name `held` is
outside the fragment's scope. With `place read`
and `syntax key=read`, `{read}` and `@{read}` still name the capture.
For a paired position, `@{key}&{value}` puts the worker input first
and the capture second. This order holds when `key` defaults to `value`.
A position tied to a capture still belongs to that view if a later
block reuses the name for another view.
If `outer` and `key` both default to `read`, a nested `fn({key}:&Row)`
shadows the enclosing `fn({outer}:&Row)` even in `@{outer}`.
If the caller supplies `read` for `key` and only `outer` defaults,
`@read` and `@{outer}` name the outer input. `@{key}` names the inner
input. Forwarding `key` through another fragment preserves who
supplied it, as in the [nested lender example](../core/tests/integration/source_forms/logical_calls/native_templates.py).
Passing `fn` as syntax for the keyword preserves each role’s supplier.
If you pass `fn(item):word` as a single heading, the receiving worker
binds `item` and any fields opened by its signature. If a loop passes
its column to a helper that supplies `fn(key):word`, `key` names the
selected cell even when the column name has a signature of its own.
Passing `fn` to that helper as a separate syntax input keeps the same cell.
You can supply group names, opened fields and the resident in an indexed edit.
In `fn(..{key}:Data)`, `{key}.value` selects the group member,
`{read}.value` selects the captured field and `read.value` follows
bare `read` even when both fields have the same type.
Write `@{key}.value` to borrow from that member. If `{key}` has
no such member, a group from another scope cannot supply it.
In `static for key in [read]`, a worker input declared with `{key}`
uses that cell. `{read}` still selects the captured place.
If you pass bare `key` to a helper taking `syntax {label}`,
`fn({label}:word)` names its input `read`. A call such as
`f({label}: Book::{label})?` passes `Book::read` to that input.
With a second column `static for {key} in [saved]`, pass
`{key}` to use `saved`. Bare `key` still supplies `read`.
The same selection gives `Tag_read` in `Tag_{label}`, including when
you pass the name to another helper with `expand Pick(dst,Tag_{label})`. If
`` `key` `` and `` {`key`} `` are both in scope, passing `` `key` `` for
`{label}` selects the quoted column in either nesting order. This also
applies to `expand Pick(dst,{prefix}_{label})` with `syntax prefix=Tag`. In
`{label}{suffix}`, each hole supplies its own text and `{label}`
determines which module owns the name.

A caller can bind `` {`T`} `` to `left` and pass `` {`T`} ``
for `syntax field`. Inside the fragment’s `static for field in [right]`,
`row.{field} = 7` edits `row.right`. A live read of `row.right`
prevents that edit, as in the [field loan example](../core/tests/integration/source_forms/logical_calls/places.py).

Suppose you pass `{key}` as `syntax label` while `{key}` is 16.
A helper that binds its own `{key}` to 8 builds `Pair16_8` with
`Pair{label}_{key}`. If you pass an unbound `{key}`, the helper
fills both holes with 8. See the [forwarded name example](../core/tests/integration/source_forms/logical_calls/families.py).
If you bind `{read}` and `` `read` `` in nested loops, pass
the spelling of the column you want. Neither declaration binds
bare `read`. This also holds if you reverse the loops or supply
`static`, `for` or `in` through an earlier column. The [selected loop example](../core/tests/integration/source_forms/logical_calls/native_templates.py)
uses `f{tail}` for `for` and passes `{col}` and `col` separately.
For example, suppose `T` names `u32` and a loop binds `{T}` to `u16`.
A helper taking `syntax key` can use `{key}.bit_width` in its defaults
and body. Pass `T` to read 32 or `{T}` to read 16. This works inside
a procedure or a fragment, including one from another module.
If the fragment takes `syntax {T}` and receives a quoted type
`` `T` ``, `{T}` still selects the loop’s `u16` on this row.
Rename the column to `Q` to forward the caller’s type with `{T}`.
Use `n:{key}` with `word({key}.max)` or `n:key` with `word(key.max)`
to read the same type in a required parameter, its following default
and the helper’s body. Nominal domains remain distinct even when
their ranges match.
Inside `` static for {`Cell`} in [Wide] ``, pass `` {`Cell`} ``
to select that layout. A literal `` `Cell` `` still reads the
helper’s own type even if the caller has a quoted column.
When a protected caller column supplies `true` to `syntax key`,
`sizeof<{key}_Size>()` uses the caller’s `true_Size`. With
`static key`, it uses the helper’s `true_Size`. Binding
`static copy := key` in the helper and reading `{copy}_Size`
also selects the helper’s type.
Copying the flag that guards the call leaves that choice unchanged
when you pass the original label to the helper.
When a helper binds a private `` `T` `` column, both
`` Width::{`T`} `` and `` Cell_{`T`} `` keep its label beside
a separate input with the same spelling. An open `` {`T`} ``
column takes precedence in both expressions.
For example, an outer `` static for {`T`} in [X] `` passes `` `T` ``
to `syntax S`. Inside `static for S in [Y]`, pass `S` to a second
helper’s `syntax key`. There `key.max` reads `Y` and `{key}.max`
reads `X`. Each keeps that choice until you bind the input again.
With `syntax right=T`, forward `{right}` inside
`static for right in [Y]` to select `Y` in both reads.
The same holds if `` syntax `right`={left} `` copies an earlier input.
Bind `` `right` `` to `Y` and pass `` `right` `` to keep `Y`.
If you bind the original and its copy in separate loops,
the helper's defaults keep the column you pass. For example,
pass `{T}` to `` syntax `S`, syntax T=`S` ``. Bind `` `S` `` to `A` and
`T` to `B`. Pass `{S}` to read `A` in the helper.
A private helper can copy a quoted input with `syntax key={x}`.
If a default reads `word(Book_{key}::Price)`, the public fragment’s
approval covers the price from the column that `{key}` selects.
With `` syntax `R`=R, syntax `T`=`R` ``, bind
`` `R` `` to `j` and pass `{T}` to the helper. Review `Book_j::Price`.
If the caller binds `{T}` to `i`, a helper can declare both a bare
`T` and a second column named by its input. Supply `T` for that input
and the helper can still read `i` through `{T}`. When two inputs select
columns this way, review the price from the two selected cells together.
If an omitted input copies a supplied name, a later column can change
one of those cells. For example, if `{T}` now reads `q` and `{U}` reads
`m`, review `Book_q_m::Price`. This also applies when the preceding
helper assembles `Book_{T}_{U}` and passes the whole name. Supplying
both `T` and `{T}` can select another price inside a caller column.
When the caller supplies several cells, the helper can use them
together to complete an available private catalog name. Using a cell
twice repeats its spelling, even if one operand adds a prefix.
For example, `Read(dst,data,T,T)` passes the same column twice.
If the selected cell is `k`, a helper can read the price `Book_k_k::N`
and the byte layout `F_k_k`. Both edits require fresh approval.
A protected column such as `` {`item`} `` can coexist with a
quoted input. Review also follows `Rate_{item}` when the helper
selects that input and passes the name to another helper.
If you declare a separate input named `` {`right`} ``, forwarding
that spelling keeps its input even inside `` static for `right` in [Y] ``.
If `` {`T`} `` and `{T}` select different labels, forwarding one to
`syntax b` keeps that label in `Tag::{b}`, including in a syntax
or value default. If you bind a supplied `T` to `i` and then
`` {`T`} `` to `j`, pass `T` to keep `i`.
Pass `right` to `syntax stem`. In `word(stem{(1+2)}::Fee)`,
the helper reads `right3::Fee` in the module that supplied `right`.
In `word(Fee::{stem}{(1+2)})`, it reads its own `Fee::right3`.
After `Fee::`, bare `stem{(1+2)}` reads `Fee::stem3`.
With `i=3`, a default `syntax key=stem{i}` keeps the supplier of
`right3`. Another default can read `word({key}::Fee)`.
Pass `nameof(Keys,1)` to `static key` to use its label as a name.
If `1` names `Low`, `word({key}_Cost::Value)` and `nameof({key}_Cost,1)`
use `Low_Cost` in the module that captured `key` as a static word,
even after a helper accepts it as syntax.
In `word(Fee::{key})`, pass `Item.rank` for `syntax key` to read
the stored column `Fee::Item.rank` in the fragment’s catalog.
Passing `Item` alone reads its numeric code.
For a floating-point column, look for the type in `columnTypes`.
For a table named `Fee`, pass `cost[0]` to `word(Fee::{key})`
to read the first value in its `cost` column.
Pass `Item.data` to `word(Fee::{key}[0])` to read the first byte
of that cell. Pass `Item.rank+%Buyer::cost` to add the member's
rank to the first value in your `Buyer::cost` column.
If `pub family Make name key` emits the same read, use
`instantiate Make(read, Item.rank)` to select that column.
Pass `` Item.`mask` `` to read a stored column named `mask`.
Pass `Item.mask` to read the member’s bit mask.
Passing an open hole to `syntax key` and reading `{key}` again
keeps the supplier of the whole name.
For example, bind `` `T` `` to `i` and pass bare `T` to an input
named `` {`T`} ``. Bind that input to `j` and pass `{T}` to
`syntax key`. The helper writes `row.{key}` at `row.j` and
reads `Book_j` in `Book_{key}::Price`.
A default such as `syntax key={arg}` can also copy an open hole.
If `arg` supplies `{T}`, `word({key}.max)` can read the column
for `{T}` when its row opens.
If a caller supplies `{T}` to `syntax given`, a body that can read
`{T}` directly can also pass `{T}` to another helper.
If a helper instead binds `static for {arg} in [Y]`, pass `{arg}`
to read `Y`. Bare `arg` still needs a binding for the original hole.
If only the private columns `i` and `{i}` exist, a backticked
`` `i` `` can fall back to `{i}` in an interpolation. Both
`Tag::{key}` and `Book_{key}` then use that column. A whole
catalog name such as `{key}::Price` can still use the literal name.
A helper keeps the binding of each field name. Pass `tag` to both
`syntax {K}` and `syntax target`. Inside `static for {K} in [marker]`,
a helper receiving `Packet.{K}` and `Packet.{target}` gets
`Packet.marker` and `Packet.tag` even if it declares its own `{tag}` column.
In a fragment, `static for first in [first]` also keeps both uses
of the name. If you pass `first` to `syntax k`, `Fee::{k}` reads
`Fee::first`, `Lane_{k}` names `Lane_first`, and `row.{k}`
selects the field `row.first`. A value expression
such as `word(k)` reads the fragment’s local `first`.
Suppose you pass a protected column’s `Right` to `syntax name`.
Inside `static for name in [Fresh]`, `{name}_Tag` names
`Fresh_Tag`. A helper reading that layout’s extent uses
`Fresh_Tag.extent`, and the public review includes `Fresh_Tag`.
If you declare `syntax k, syntax peer=k` and bind both inputs,
`Lane_{peer}` follows the column named by `peer`. For example,
`static for peer in [Middle]` and `static for k in [Left]` select
`Lane_Middle` for that layout in either nesting order.
If an inner loop gets its column name from a syntax input, a
private `{col}` still selects its own column. Passing that
selection to a helper gives `Tag::{key}` and `Book_{key}` the
same component even if the input's value is also spelled `col`.
For example, supply `col` for `syntax label, syntax echo=label`.
In nested loops binding `col` to `i`, `label` to `j` and `echo`
to `k`, pass `{col}` for `Book_i` or `{echo}` for `Book_k`.
If `stem` supplies `` `A` `` and `{Side}` selects `left`,
forwarding `[{stem}_{Side}_end]` keeps `A_left_end`. An inner
`static for {Side} in [right]` leaves that name unchanged.
In a helper with `syntax key`, `static for {key} in [u8]`
lets `expand Read(dst,{key})` pass `u8`. Writing `expand Read(dst,key)`
passes the original input through the loop. Each later helper can make
the same choice. A loop over a literal column named after the supplied
type leaves that type unchanged. If `key` and `peer` independently
receive `right`, `static expand key in [left]` makes `row.{key}` read
`row.left`. Writing `row.{peer}` still requires access to `row.right`.
If that loop contains `static for {key} in [middle]`, passing
`key` to a helper selects `left`, passing `{key}` selects
`middle`, and passing `{peer}` still selects `right`.
If the inner loop declares `peer` or `{peer}` instead, `{key}`
keeps selecting `left` and `{peer}` selects `middle`. Reversing
the two declarations preserves both choices, even if the caller
passes the same quoted name twice. For example, inside
`` static for `key` in [Same] ``, you can pass `` `key` ``
for both inputs. If `left` and `middle` are records, `&{key}.value`
borrows from `left` and `&peer.value` borrows from `middle`. Name
the matching lender in the worker’s result.
Suppose `` static for {`peer`} in [peer] `` supplies
`` {`peer`} `` for both inputs. A helper receiving `{peer}` after
both loops still borrows from `middle`.
These choices also apply when the caller selects `right` by passing
``{`T`}`` from ``static for `T` in [right]``. An edit through
`key` requires access to `left` in the inner loop.
Even `static for right in [right]` selects a column. If the caller
passes `{right}` for both inputs, editing `peer` requires access to
`right` after the helper binds `key`.
If you pass `peer` to a helper’s `syntax {name}`, the helper’s
`data.Lane_{name}[0]` uses the layout and byte width of `Lane_right`.
A helper receiving `peer` also reads `right` in its defaults. To make
`peer` follow the bare column, declare `syntax peer=key` and omit
that argument. Passing it explicitly keeps the two inputs independent,
even when they name the same quoted column. For example, inside
`` static for `key` in [right] ``, `` expand Store(row,`key`,{key}) ``
passes the caller’s choice of `right` as `peer` even if `Store`
binds `key` to `left`. This holds even when the selected name is
`key` itself. To pass an open `{key}`, write it outside the caller’s
column scope or let the helper supply it as a default.
If you pass `peer,key` for `syntax key, syntax peer`, `{peer}` still
supplies `key` after the fragment binds columns through `{key}` and
`key`. Forwarding `{peer}` as `name` selects both `Fee::key` in
`Fee::{name}` and `Lane_key` in `Lane_{name}`.
With `syntax key=right, syntax peer=right`, the defaults are also
independent. A helper that reads `{peer}::Fee` reads `right::Fee`.
Suppose `prior` receives `right` and `names` receives `(right,tail)`.
Inside `static for {names} in [(left,middle)]`, `row.{prior}` still
accesses `row.right`. Write `row.{right}` to access `row.left`.
A default can supply a later declaration too. With
`syntax key=i, syntax prior=lane_{key}, syntax copy={prior}`,
`static for copy in [lane_j]` makes `expand Read(dst,copy)`
pass `lane_j`. If the helper uses this name as a worker’s loan
source, the loan must come from that member.
Give each column and its optional row index a different name.
Bracing or quoting the same resolved name twice in one header is an
error. For example, rename the second column of `(n,{n})` to
`{total}` and use `{total}` to read it. You can repeat the discard
`_` or bind the same name in separate nested loops. In a fragment
with input `` syntax `col` ``, an outer `static for col in [old]`
leaves both names in a nested `` (col,`col`) `` header intact.
Passing `other` gives that header two names. Passing `col` repeats
one name and is an error. The same comparison applies to
`` ({col},{`col`}) `` after two enclosing loops bind the bare
and quoted names to different values.
Suppose `{T}` and `{U}` both receive columns that select `u8`.
Even inside `static for {T} in [u64]`, the header `({T},{U})`
would declare `u8` twice. Supply distinct names for those columns.
If `syntax T` receives the caller’s quoted column `` `T` `` selecting
`u8`, the header `(T,{T})` also repeats `u8`. In `` (T,`T`) ``,
the first name is `u8`. The second is a separate quoted column.
Inside that row, use `T` for the first value and `` `T` `` for the second.
If the caller passes its protected `` {`T`} `` to both `T` and
a separate `prior`, pass `prior` to keep the original value.
In this row, forwarding `` `T` `` or `` {`T`} `` selects the
second column, even in a name built from both inputs.
If you pass `` {`T`},prior `` as `left,right`, the layout
`{left}_{right}` resolves in the file that supplied the second
column’s value. Passing `` prior,`T` `` uses the file that
supplied `prior`.
Inside a procedure’s `static expand key in [previous]`, write
`edit buffer[0] as key -> key:word?` to call the resident `key`
inside the edit and save the yielded word in `previous`.
In `fn(..key:key)`, the first `key` names the group and the second
selects its signature. With `place key` and the default `syntax label=key`,
write `add n key.x {key}` inside `fn(..{label}:Args)` to add
the worker's `x` to the captured word. With groups named `edit`
and `move`, read `edit.x` and `move.x` as usual. In
`invoke Bump edit dst move amount out ?`, the same words mark
the two operands. `Score(..edit move.x)` forwards the whole
`edit` group and then reads `move.x`. Write `Score(edit.x move.x)`
to pass one member of each group.
In `Prefix Head(item:word)`, syntax inputs can supply `move fn`.
A statement loop `static for Prefix in [move]` can supply the first word.
In a compact signature, write `Prefix {Head} item:word` to distinguish
the keyword input from a role. In `Prefix Head(Prefix:word)`,
the second `Prefix` names the worker input.
In `expand Make dst bind head T arrow value`, every argument uses the
enclosing scope, even when `bind head` supplies `:= fn` and `arrow` supplies `=>`.
The worker binds `item` even if an input supplies the expression arrow. If a fragment input supplies
`:=` as well, list the function name after `local` or pass it as a
syntax input. Use a literal `fn`
for an indented `using` worker with no result signature when a static
column supplies its keyword. Written and inherited worker roles
shadow bare syntax inputs and enclosing static columns. In a stored
worker declared with `using` or `using on fail`, `item` reads the method
input and `{item}` can select the enclosing column. In `expand Read(..)`, a required `item`
comes from the nearest worker with that role. An inner static
column can select a different place. Use `expand Read({item})`
to pass the surrounding template input explicitly.
Suppose you pass `left` to `syntax left` and omit `syntax column={left}`.
Inside `static for column in [right]`, a worker binding both fields reads
its own `left` by bare name. The value `{left}` selects `right` through
the default. A helper can receive `left` from a static row in
`syntax key` and forward it as `key` or `{key}`.
Pass `left` independently for `column` to keep `{left}`
at its caller value. Either way, `sizeof<{left}>()` and the byte layout in
`data.{left}[@0]` keep the caller’s type.
In `fn(x:Ty y:Ty) -> a:Ty b:Ty`, the
worker binds `x`, `y`, `a` and `b`. All four annotations can
use the same supplied `Ty`. For an implicitly opened
field, write `row.value` or open `value` explicitly.
The same rule holds in a `family` and a module-level `static for`.
A family can supply the worker header tokens inside the loop.
If you pass `fn(..key):word` to a fragment using `{head}`,
the splice reads bare `key`. Write `fn(..{key}):word` to
select a separate `{key}` column.
With `` syntax `col` `` and `static for {col} in [decoy]`,
write `` fn({`col`}):word `` or `` fn(`col`):word `` to use the
caller's worker signature. Passing either key through another
fragment keeps the same fields and edit permissions. The caller can pass `target`,
`` `target` `` or `{T}` under `static for T in [target]`.
Pass `{col}` to use `decoy`.
If a helper takes this column as `syntax key` and forms
`fn({key}_Tag):word`, the worker uses `decoy_Tag` from the module
that supplied `decoy`.

If you pass an unbound `{Left}`, a loop `static for {Left} in [Right]`
fills it. Inside a nested `static for {col} in [decoy]`,
`` {`col`}.tag `` still selects `Right.tag`. Use `{col}.tag` for
`decoy.tag`. If the nested loop declares `` {`col`} `` instead,
`{col}.tag` selects `Right.tag`. In either loop the bare
`` `col`.tag `` selects `Right.tag`, even through a helper.
The first loop can also use `{first}` with `syntax first=Left`.
If you declare `{col}` again inside the first `{col}` loop,
`{col}.tag` reads the inner loop’s column.
If you pass `key::Fee` as `syntax amount`, reading `{amount}`
keeps the same bare `key`. Pass `{key}::Fee` to use the other column.
A fragment can write `f {Op} Prefix Head:Whole => item` with
`Op=:=`, `Prefix=move` and `Head=fn`. If signature `Whole` declares
`item`, the worker reads that input.
For example, with `item` bound to 3, a local function
`fn(item:word):word => item +% {item}` returns 10 for argument 7.
In a [worker that inherits opened fields](../core/tests/integration/compatibility/1.0/worker_columns.vive),
the names selected by `row(left right):Pair` bind in the same scope
as those opened by `row(..):Pair`.
After `signature: reading.left:Pair`, both `fn(reading)` and
`fn(&reading)` bind `left` inside the worker.
An [imported fragment](../core/tests/integration/compatibility/1.0/worker_client.vive)
keeps the role settings declared before its definition. To use the
caller’s settings, pass the role name through a syntax input and
write `fn({name})` or `fn(&{name})`.
To generate a role name from `syntax name`,
write `fn({name}:word)` and refer to that input as `{name}`.
This works when a helper receives the name from another fragment.
A static row can also supply a private place. In the
[selected input example](../core/tests/integration/source_forms/logical_calls/native_templates.py),
`static for item in [selected]` gives `fn({item} alt:word)` the first
role `selected`. Inside the function both `selected` and `{item}`
denote that role. The enclosing `selected` keeps its value.
In a fragment with `static for Args in [Blue]`, `fn(..Args)`
uses signature `Blue`.
`` fn(..`Args`) `` uses the signature named `Args` in the fragment's
module. The same rule holds in a local annotation, a function heading
or a type argument such as `` read<`Lane`>(x)? ``. To select a
declaration from the row, write the bare name or `{Args}`.
Literal type names in a local declaration, function or indexed edit
belong to the fragment's module. In `Lane:Lane<u8> := Lane<u8>(255)`,
the first `Lane` names a private place. The annotation and constructor
use the type from the fragment's module, even in a caller with a
`<Lane>` parameter. To choose a type at the call, pass it as a `syntax`
input, including when the type is a parameter of the consuming
procedure. In a family, `<{Arg}>` declares a parameter in the scope
that supplied `Arg`. In a physical entry `(left:Arg,right:Lane)`, the family
can take `Arg` from its caller and keep its own `Lane` for `right`.

A name introduced by `edit rows[i] as n -> score:word?`
is private. To name that destination at the call, pass `syntax out`
and write `-> out:word?`. In `let x out:u8` or `out:u8 := read(out:x)?`,
the destination uses the supplied name. The call labels its input `out`.
A family, fragment or static loop can supply the statement word, for example
`{prefix}et x out:u8` with `prefix` bound to `l`. In a fragment with
`local x picked`, `static for tail key in [et picked]` can use
`l{tail} x key:u8` to declare `x` and `picked`. Write `{out}` for
a syntax input supplied before the loop. If `l` is private, `l{tail}`
builds a private name. In `u{tail} other:u8 := 17`, the group itself
makes `u` private. Write `using` to start a storage binding.
The fragment can declare `static read := 7`. Its own conditions and
expressions see 7. After `expand`, the caller's `read` keeps its value.
Within a loop, `static size_{i} := 3` binds a private constant.
It shadows a place of the same name in later expressions and loop bounds.
In a static loop, `cell_{i}:word := i` makes `cell_` private.
Inside the fragment, `{cell_}0` refers to the place created at
`i = 0`. A separate declaration of `cell_0` keeps its own slot, even
when an enclosing row supplies the declaration keyword. In a method
call such as `cell_{i}.bump()?`, the receiver
is the private place. To let the caller read `part_0`, declare `syntax cell_`
and pass `part_` to the fragment.
With `syntax m`, a fragment named `Set` can write `static n := 7` followed by
`static m := n+1`. After `expand Set(result)`, the caller can read
8 from `result` and still use its own `n`.
To choose complete names, pass a list such as `[first last]` to
`syntax names`. Under `static expand name in names`, write
`name:word := 17`. For a private list written in the fragment,
declare `local first last`.

If `syntax step` selects `for` and `syntax lead` selects `i`,
`static step n {lead}n [7]` introduces a private `n`. The suffix
of `{lead}n` stays literal here. Write `{lead}{n}` to include the
private selection. Use `static step {n} in [7]` to share the binder.

Suppose a fragment receives `u16` for ``syntax `key` `` and a row
selects `static for key in [u8]`. Passing `` `key` `` to a helper
gives it `u16`. Passing `{key}` selects the private `u8`.
The helper can pass either input to another fragment. If a helper
receives an unbound bare `key`, its default selects the nearer bare
column before a protected column in an enclosing loop. A name
already selected as another column of the same row stays distinct.
Suppose a wrapper passes `` `U` `` for `syntax U` to a helper.
Inside `static for U in [i,j]`, the helper passes `` `U` `` for
`key`. Then `Book_{key}` selects `Book_i` and `Book_j`, even
if an unrelated `` static for {`U`} in [k] `` surrounds the wrapper call.
To let the wrapper use this slot, pass it explicitly and bind the matching
input in the wrapper.

If a helper receives `{mid}` for `syntax key` and binds
`static for key in [typed]`, `key[0] = 9` edits `typed`.
Give that view edit access. To keep editing the place selected by
`{mid}`, pass it as a second input without rebinding it in the loop.

If the selected loop binds `k` to `X`, `Rates::k{k}` selects
`Rates::kX` and `f_{k}k()?` calls `f_Xk`. The member prefix and
the suffix after the hole keep their literal spelling.

An enclosing loop can supply the keywords in a static selection, a
runtime `for` or a `let` declaration. Both kinds of loop accept ranges
such as `1..3`. A generated local like `cell_{i}` keeps its private
prefix even when `i` is a number. When `static expand` repeats an invocation,
each copy gets its own local. In this example the default
`cell={n}` reads the outer 3. The fragment selects 7 for its private
`n`, so the generated call returns 37.

<!-- vive:check -->
```vive
fn f_3_7():word => 37
fragment Pick(place dst, syntax op, syntax step, syntax sep, syntax cell={n})
  op step n sep [7]
    dst = f_{cell}_{n}()
pub fn caller():word
  x := 0
  static for n in [3]
    static for a b c in [static for in]
      expand Pick(x,a,b,c)
  return x
```

Record field ranges follow the same scope. For example, `local x`
lets `with edit row as ..` name the first field of `record Pair x y:word`
as `x`. The other field remains available as `row.y`. To give the caller
an alias for `row.y` with `place row(..)`, declare `syntax y` and
supply the alias at the expansion.

With `local x`, you can write `place row(..)` and pass `x` to
`combine(..)?` without spelling it in the body. Each static copy
gets its own private alias.

`local x` reserves the name. If you read it before introducing a
place, Vive reports `unknown place 'x'`. Use `place` for a field
alias, `:=` to initialize a local, or `let` to declare a vacant slot.
A copied token keeps its written column in a Surface error.
For example, in `static expand k in names` over a `syntax names`
input, an unknown place selected by `{k}` points to `names`.
If `expand Set(..)` forwards an unknown value, the error points to
`..` even when it occupies its own line inside the parentheses.

If the body calls a local function from the caller, pass its name
as a `syntax` input. In this example the
`..` in `next(..)` selects the fragment input named `n`.

<!-- vive:check -->
```vive
fn next(edit n:word):word
  n += 1
  return n

fragment Advance(place n, place dst)
  dst = next(..)?

fn count(n:word):word
  steps := 0
  let total:word
  expand Advance(steps, total)
  return n + total
```

`count(14)` returns 15 because `next` edits `steps`. A caller
can also pass `next(..)?` to a `syntax` parameter. In that case
the range selects the caller's `n` each time the expression runs.
If a static loop supplies a place name for `syntax n`, `next(..)` in the
fragment uses the place selected for that iteration.

A `syntax` input can supply a list of names through a record or table.
For example, `expand AcquireEmpty(Selection(..))` passes the caller's
places named by the fields of `Selection`. A selector written inside
the fragment uses the fragment's scope.

Each expansion has its own labels, including each copy in a static loop.
Pass a label as a `syntax` input to share it with the caller. To define
the shared label inside the fragment, write `{target}:` for the input
`syntax target`. Give a private label a distinct name, such as `again:`.

<!-- vive:check -->
```vive
fragment Drain(place n, syntax empty)
  if n == 0 goto empty
  again:
  n -= 1
  if n != 0 goto again

fn drain(val n:word):bool
  expand Drain(n, none_left)
  return true
  none_left:
  return false
```

`drain(2)` returns `true` and `drain(0)` returns `false`. The caller can use
`again` for another label. A second expansion gets a distinct loop.

### Share an update between a record and a borrowed row

Use a [statement fragment](spec/SPEC.md#expand-declarations-at-compile-time)
when the same operations apply to places with different storage.

<!-- vive:check -->
```vive
record Tally repr C count bytes_seen:word derive copy forget

fragment Count(place row, size)
  row.count += 1
  row.bytes_seen += size

fn observe(edit total:Tally, edit rows:mutview<Tally>, i size:word)
  expand Count(total, size)
  expand Count(rows[i], size)
```

Write `expand Count(total, size)` on its own row. For a fragment
without arguments, write `expand Name()`. The inserted statements
use the caller's refusal path. An ordinary procedure call and an
expansion can use the same name without changing each other's meaning.

A subscript such as `rows[i +% 1]` also fits in one operand.
The second expansion reads `i` once and updates both fields of the
selected borrowed row. Earlier writes survive a later
refusal or fault. To check a whole row before calling a procedure and
skip writeback on fault, [pass `edit rows[i]` to that procedure](../core/spec/SPEC.md#editing-and-forwarding-a-mutable-child).

To share the loop as well, take a typed view. This worker uses
`Count` from above.

```vive
fn count_rows(edit rows:mutview<Tally>, size:word)
  for i in 0..rows.len
    expand Count(rows[i], size)

fn count_one(edit total:Tally, size:word)
  count_rows(edit total, size)?
```

Pass `edit total` directly. The callee borrows the address of `total`
with a length of one. No array or record copy is needed. Window
syntax like `total[0,1]` requires an indexed parent.

The same worker accepts a `Tally[4]`, a `buffer<Tally>` or
a `mutview<Tally>`. Arrays lend all rows and buffers lend the
initialized rows. The worker edits them in place. If a
`slots<buffer<Tally>>` holds the buffer, write
`count_rows(edit pool[index], size)?`. A vacant slot refuses before
the loop starts.

If only this module calls the worker, use `fn`.
The [package compiler](../core/design/packages.md#compile-a-host-export-with-its-callees)
can then specialize a single call site for a known array length.

For a shared reference `r:&Row`, write `compare(r, r)?` to let both
inputs read the same row. Any result that borrows either input keeps
the row borrowed.

If the type of `r.item` permits copying and forgetting, use
`invoke inspect(r.item, out)?` to pass that record field to a
`view` or `val` parameter. `val` lets the callee edit its own copy.

You can share a word span or a typed view among readers in a
logical call or an explicit `invoke`. For example,
`matching_row(rows, rows, i)?` passes the same descriptor to both
readers. If the returned row borrows `rows`, finish using it before
editing `rows`. If a helper uses `save` or `restore` on a reader,
bind `other := rows[..]` first and use `rows, other` to give each
reader its own saved-word stack.

For a generic `view<T>` or `mutview<T>` parameter, an array supplies
its elements by default. To work on the entire four-row array as
one object, pass `Tally[4]` as the type argument. The
[typed-view guide](../core/tests/integration/object_views/README.md)
shows how to project an element or field from that object.

`sizeof<T>()` and `alignof<T>()` return the inline size and alignment
in bytes without constructing a value. In a generic function, size,
alignment and the stride of a typed view can depend on `T`. Each takes
its value from the concrete type used at the call. A record with a word
and a byte, for instance, has size 16 and alignment 8.
The [layout example](../core/tests/integration/source_forms/logical_calls/native_data.py)
declares `` type `else` = u16 ``. Its size and alignment are both 2,
including inside a generic function.
Stores and borrowed views contribute only their descriptors.
For example, `sizeof<slots<Row>>()` measures the descriptor, and
`sizeof<Row>()` measures a resident. See the [aligned page](../core/tests/integration/objects/README.md#measure-storage-without-creating-it).

Use `all_bits_valid<T>()` to decide whether decoding a field of a C
object can refuse because of its stored bits. For example,
`all_bits_valid<u8>()` is 1. Put a boolean anywhere in that object and
the result becomes 0. Arrays and records use the types of their fields,
so a generic function can make this choice at compile time. Padding is
allowed. Raw byte loans still need the separate `bytePlain` permission.

For a typed float, write `weight:f64 := 16`. A whole decimal literal also works in a floating operation such as `weight * 2`. To infer a floating local from its initializer, write `weight := 16.0`.

Use `f32(x)` or `f64(x)` to convert a word, fixed-width integer, integer range
or float. The source type determines signedness. A conversion to the same
precision preserves every bit. Ordinary conversion rounds once to nearest with
ties to even. Under ambient arithmetic, a runtime conversion uses the caller's
floating environment and requires the module's native grant. An explicit decimal
literal such as `f32(18014399583223809)` rounds directly to the selected
precision at compile time in either mode. The target also sets the precision
of an untyped floating expression. For example, `f32((16777216.0 + 1) - 16777216)`
gives zero. With `f64(16777216)` as the first operand, the sum and difference
use binary64 and the conversion returns 1. In `f32(7 / 2)` the integer division
yields 3. A transparent alias such as `type Sample = f32` also works as
`Sample(x)`. Give a procedure or closure in the same scope a different name.

In a logical procedure, use `sqrt(x)` for a square root. Use `fma(a, b, c)`
to round the product plus the addend once. For example,
`fn magnitude(x y:f32):f32 => sqrt(fma(x, x, y * y))` rounds
`y * y` first. Both calls follow the enclosing floating-point policy.
To call a declared procedure named `sqrt` or `fma`, enclose its name in backticks.

Use `F:float` for either precision. To convert between two independently
selected precisions, write `pub fn cast<F:float,G:float>(x:F):G => G(x)`.
A conversion to the same precision preserves every bit. `F.from_bits(raw)?`
reads an exact encoding and refuses nonzero upper bits when `F` is `f32`.

A generic call can take its floating precision from another input or
the declared result, even when the caller uses a parameter such as
`F:float`. Here `x` gives `0.98` the precision selected for `F`.

<!-- vive:check -->
```vive
fn scale<T:float>(value factor:T):T => value * factor
pub fn reduce<F:float>(x:F):F => scale(x, 0.98)?
```

Whole and fractional decimal literals take that precision. For a computed
constant such as `static(7 / 2)`, the compiler rounds each step and passes
the result, here 3.5, as a literal. Use `sqrt` and `fma` inside `static`
to compute constants such as `static(sqrt(2))` in either policy. See the [rounding
examples](../core/design/ieee/README.md).

An argument, record field or array element can also get its precision from
a computed value of the same type. Given `x:f32`, the first element of
`row := [static(16777216 + 1 - 16777216), sqrt(x)]` is zero. The addition
rounds to `16777216` at the precision of `sqrt(x)`. With `x:f64`, the
first element is one. Without a typed operand, `[0, 2.5]` holds two
`f64` values. [Worked examples](../core/tests/integration/source_forms/logical_calls/arguments.py)

## Parameter access and writeback

Use `set` to assign several fields of one record. A bare field takes its
value from the same name in the caller. In this example, `step` comes from
the caller and the expression for `total` reads the newly assigned step.

```vive
set meter.counter(step, total: meter.counter.step + rows[0].total)
```

An indexed destination keeps its selected row for the whole statement.
In the [indexed update example](../core/tests/integration/source_forms/live_fields.vive),
`set rows[at](total: next_row(edit at)?, step: nonzero(input)?)` evaluates
`at` before calling `next_row`. Both writes target that row. If `nonzero`
refuses, the caller can still read the new total.

Pass a record once when several of its fields need to change together.
In [this cursor example](../core/tests/integration/objects/storage.vive),
`..` brings `pair` and `hits` into scope under their declared names.

```vive
fn visit(edit cursor:Cursor, query:&Pair)
  with edit cursor as ..
    pair.payload = step(edit pair.tag, 7, query.payload)?
    tally(&pair, edit hits, query.tag)?
```

The second call reads the updated pair while editing a separate field.
Both exits restore the cursor, including edits made before a refusal.
When the field slots belong only to the open record, the native worker
can lend their storage directly. It decides separately for each input.
In `recycle` in the same example, `tag` holds a new value after
`pack pair`. It keeps its own storage while `total` is edited in place.

An editable record can keep its arrays inline and lend them to existing
view-taking procedures. In [this example](../core/tests/integration/object_views/access.vive),
`mark(edit packet.data, edit packet.tags, i)?` takes a `mutview<u32>` and
`mutbytes`. Each view points into its own field. An out-of-bounds write
to `tags` leaves an earlier successful edit to `data` visible.

For a read-only call, pass the field directly. In the
[C provider example](../core/tests/integration/object_providers/provider.vive),
`inspect_row(row.items, row.flags, row.offsets)?` passes two slices and a
byte view from a shared record. The provider receives each field's address
and element count. A generic Vive reader uses the same storage.

Use `row[..]` to borrow the whole sequence. For example,
`using saved := vector_from_slice(rows[i].items[..])?` opens
a shared window on that field and copies its elements into a new
vector. The window itself allocates nothing. Pass `edit row[..]`
when the callee needs to write to the whole sequence.

Use `part := row[first, count]` to name a shared window, or pass
`scan(row[first, count])?` directly. The second bound is a length.
Write `row[..count]` for the first `count` elements or
`edit row[..count]` for an exclusive loan of that prefix.
Use `row[first..stop]` to exclude `stop`, `row[first..=last]` to
include `last`, or `row[first..]` to continue to the end. `row[..=3]`
selects the first four elements. Reversed endpoints fail. For example,
`for sample in data[4..].u24be` skips four bytes and visits each
complete three-byte cell. In `data.u24be[4..]`, the cut skips four cells.

Return several shared windows together. Here both borrow `src`.

<!-- vive:check -->
```vive
fn split(src:bytes, cut:word) -> front back:bytes
  return src[..cut], src[cut..]
```

If a later return operand refuses, implicit propagation releases the
earlier loans opened by that return unless the failure exit keeps them.
An explicit `on fail` handler owns the cleanup. You can also name the
windows first and `return before, after` to reborrow them.

Use `rows:bytes[] := [header payload[..n]]` to select among borrowed
regions. This captures the descriptors from left to right into a table
local to the call. The original regions stay borrowed through the last
derived read. A helper taking `bytes[]` can receive `rows` directly.

With `payload:bytes`, `rows := ["OK", payload]` infers `bytes[]`.
A shared `u8[]` slice can also supply a row. With a stored
`data:u8[4]`, `copies := [data]` copies the array. To borrow it,
write `rows := [data[..]]` or `rows:bytes[] := [data]`.
An empty table needs a declared type, as in `rows:bytes[] := []`.

Read `rows[i].len`, `rows[i][j]`
or `rows[i].u32le[0]` without naming the row. Each expression looks
up the row once. If `i` is out of range, `j` is never evaluated.

To take a window, bind `part := rows[i][..count]` or pass
`scan(rows[i][..count])?` directly. The row lookup runs once before
the bounds. The bytes stay in their original storage and the view
is read-only. Use `rows[i][..count].len` or `rows[i][..count][j]`
to inspect the checked window.
To choose between two shared sources, write
`scan((if use then data[start..] else rows[i])[..count])?`.
Only the selected arm runs. For an explicit `invoke`, bind the view
to a local first.

Read a window directly with `rows[first..stop].len` or
`rows[first..stop][i].key`. The compiler checks the range before
evaluating `i`. Index zero selects the first row in that range.
Use `&rows[first..stop][i]` to lend the row without copying it.
On a mutable typed view, `edit rows[first..stop][i].data[j..]`
lends a writable suffix of the selected row’s inline array.
You can also update a cell directly with `rows[first..stop][i].data[j] += 1`.
The same checked range and indices supply the old value and the write.
`rows[first..stop][i].update(delta)?` calls the row type’s method.
If its first input is `edit`, the range must be writable.
For an inline byte array, `rows[first..stop][i].tags.u16(order)[j]`
reads a 16-bit field in the selected byte order.
The window keeps the element type. For example, if `xs` holds
typed octets, write `word(xs[first..stop][i])` for word arithmetic.

`rows[pos].cells[next(edit pos)?].data[..]` borrows the selected array.
If `pos` is out of range, `next` never runs. A later argument cannot
replace the borrowed row. [Window example](../core/tests/integration/source_forms/logical_calls/windows.py)

For a word span `xs` and an owner `box`, write
`using part := if mode == 0 then xs else box[start..]`. The first arm
borrows all of `xs`. Only the second arm checks `start`.
[Span selection](../core/tests/integration/source_forms/logical_calls/windows.py)

If `pick` takes two children and an `index` and returns an `item`,
write `split.call pick rows 1 .. x ?` to pass `index` and name the
result `x`. In `ranges.call`, give all four endpoints before `..`.
Both forms can infer a generic result type from the parent.

In a `split.call` or `ranges.call` callback, a `mutslice<T>` child can
lend a shared slice. For example, `view := right[..]` borrows the whole
right child. `scan(right[1..3])?` lends its second and third residents.
It refuses if the child has fewer than three. If a helper edits a
`T[]` descriptor, bind `part := right[1..3]` and pass `edit part`.
To edit residents, end any conflicting loan and pass the range to a
helper with one leading `edit part:mutslice<T>` parameter. For example,
`turn(edit right[1..3])?` edits the same two residents. A live
`buffer<T>` can supply the window too.

For a helper with two leading children, write
`visit(edit data[a..b], edit data[c..d], edit state)?`. Both windows
select residents of the same parent. They can appear in either order if
`b <= c` or `d <= a`. The helper receives them in argument order.
Invalid bounds and overlap refuse before entry. If the helper edits a
resident and then refuses, the edit remains. Use `split.call` for two
halves at one cut.
Within a callback, `match try length(edit right, edit left)` forwards
the existing children in that order. Its `err` arm can receive a fresh
result from `length`. A split or window can refuse before the handler
runs, so every refusal result must already have a live input slot.
[Window and swap example](../core/tests/integration/source_forms/logical_calls/windows.py)

Given `data:&buffer<u8>`, write `part:view<u8> := data[first,count]`
to read a window in place. The bounds use the initialized length.
Finish using `part` before editing the buffer.

A local window can select a shared input or borrow stored bytes through
a field or a slot. To read from an owner that you need to edit later,
bind a shared reference first.

<!-- vive:check -->
```vive
places: word
record Pool values:slots<buffer<u8>>
fn read(edit rows:Pool, input:bytes, use start id n index):word
  pool := &rows
  view := if use != 0 then input[start,n] else pool.values[id][..n]
  return view[index]
```

Only the chosen branch reads its slot and checks its bounds. Both possible
lenders must stay live and available for shared access until the last use of
`view`. You may edit `rows` again after that read. To assign `view` in
separate branches, declare `let view:bytes@input|pool`
before the branches. A typed projection that materializes a temporary view
cannot lend bytes beyond the temporary’s lifetime. See the
[executable example](../core/tests/integration/place_values/values.vive).

For a read-only slice, write `part := if n > 1 then bank[..n] else src.row.items[..n]`
or pass the same expression to a function taking `T[]`. Here `bank` is a
slice input and `src` is a shared reference input. For both `T[]` and
`bytes`, an arm can name the whole input or nest another `if`. To use separate
assignments with `=`, first declare `let part:T[]@bank|src`. For an
edited or local owner, borrow its array field before the conditional.

For adjacent loans, use `row[..cut]` or `row[0..cut]` with `edit row[cut..]`.
For a split inside a larger interval, first bind that interval as an
editable window and then split it at a relative index.

In a logical procedure, `sourceFramed` traces the descriptor and element
bounds of a clipped slice or typed view. It also follows calls that name
their output place, as in `invoke width pair[0,part] used ?`.
[Window example](../core/tests/integration/source_forms/logical_calls/windows.py)
A `T[]` can also supply a shared `view<T>` input when `T` is a
scalar that admits every bit pattern.
Native calls reuse the backing storage. The loan ends on success or
refusal and cannot grant write access or back a returned view.
Use [`EmptySlice`](../core/std/coverage/SLICE.md#start-with-an-empty-slice)
if a loop can reach its first iteration before it has a row to read.

A `buffer<T>` lends its initialized elements to a `view<T>` parameter.
Pass `edit items` to an `edit rows:mutview<T>` parameter for writes.
`T` can be a `repr C` record with unrestricted fields. To lend only
part of the buffer, write `stamp(edit items[first, count])?`. To edit
it here, write `part := edit items[first, count]`.
An invalid range fails before the worker runs. An empty window at the
end is valid. [Worked example](../core/tests/integration/packages/record-client.vive)

For rows packed together in one sequence, use
[`Segments`](../core/std/borrowed-iteration.md#walk-packed-rows)
to keep the offset and bound each row for you.

A [worker taking two views](../core/tests/integration/objects/packets.vive)
can use two fields of one resident or one resident from each of two stores.

```vive
pair(edit image[0].left, edit image[0].right, 1)?
pair(edit a[0].left, edit b[index].right, 1)?
```

If the second resident is absent, the first is put back and the worker
doesn't run. Edits the worker makes before refusing stay visible.
[Pass the same buffers from C++](../core/design/packages.md#grow-a-buffer-and-lend-its-contents)

An inline array can lend a copyable, forgettable item even to a
worker that can fault. In the [pin example](../core/tests/integration/allocators/pins.vive),
an invalid index leaves the pin with the caller. A refusal keeps
the edit and returns the pin. A fault unwinds the pin in the worker.

When `packets` is a `mutview<Packet>` and `data` is a fixed array,
use `[..]` to lend the array in place.

```vive
values := edit packets[row].data[..]
values[1] = u32(8)
fill_field(edit packets[row].data[..], i)?
```

In the [field window example](../core/tests/integration/object_views/access.vive),
each write to the window survives a later refusal or fault. An array
alias on the field supplies the same element type to the window,
including when you split it into disjoint ranges. Omit
`[..]` in the call to edit a checked copy of the row. Vive writes
the copy back on success or refusal and discards it on a fault.

To split an array or buffer with a native element layout, write
`left right := frame.rows[..cut], edit frame.rows[cut..]`. The prefix
is a shared view and the suffix is writable. Keep the same named cut
so Vive can prove the ranges disjoint. Another parent can appear between
them, as in `left hint right := frame.rows[..cut], extra[..1], edit frame.rows[cut..]`.
All three ranges are checked before any loan starts.

To divide one parent into consecutive windows, write
`lo mid hi := rows[..a], edit rows[a..b], rows[b..]`. Only `mid` can
write. Repeat the same name or integer literal at each cut. When the cut names
identify adjacent windows, list them in any order. If `a > b` or
`b > rows.len`, the tuple refuses without publishing a window. Equal
cuts give an empty middle.
If you split `mid` again, finish using its children before editing `mid`.
An early edit is an error. The diagnostic names the lender, a child still
borrowing it and the site where you bound that child.

You can pass the same windows directly to a procedure, as in
`stamp(rows[..a], edit rows[a..b], rows[b..])?`. In a parallel call,
one worker can take the middle and the other can take the prefix and
suffix. Each argument keeps the bounds it had when evaluated. All the
ranges must fit before the callee or either worker starts.

A helper can return the same partition, including cuts of `rows[i].data`
when `rows` is a native view. The result types set the permissions.
If `data` is an array of bytes, `a` and `b` count bytes even when
the middle result reads packed 16-bit cells.

<!-- vive:check -->
```vive
fn split<T>(edit rows:mutview<T>, a b:word) -> lo:view<T>, mid:mutview<T>, hi:view<T>
  return rows[..a], rows[a..b], rows[b..]
```

[Window examples](../core/tests/integration/source_forms/logical_calls/windows.py)

For a single field update in a nested inline array, write
`rows[i].data[j] = value`. Vive evaluates both indices and the
right-hand side before opening the row for the write. It edits the
selected element in place, even when the row is a private record.
Earlier edits to its other fields survive. See
[`write_entry`](../core/tests/integration/objects/storage.vive).

Assigning to a scalar value parameter changes the helper's copy. The scalar bridge also snapshots each word passed to a Core provider, including repeated uses of one local. The provider can write these copies on either exit. The caller sees the declared payload through the result. The [writeback cases](tests/libraries/writeback/README.md) exercise both exits.

Use `pair:&WordPair` to lend a record for reading. For a generic type, borrow the whole value with `&PairStorage<word,word>`. Use `edit pair:WordPair` to let the callee change the record. A result `value:&word@pair` names the input that backs the returned reference. In the same [source file](../core/tests/integration/source_forms/logical_calls.vive), `bump` edits the first field. `first_field` then lends that field to `recover_owned`, which copies the word before dropping the references and the record.

Use a shared scalar directly in arithmetic, comparisons and membership
tests. For `x:&i8`, `next := x +% 1` gives an `i8` and wraps 127 to
−128. Use `total += x` to add the current value to an editable total.
With `src:&i16`, `value := src` copies the current integer.
The private helper `fn read(src:&i16) => src` also returns an `i16`.
Use `r := &src` to lend the same place again.
A scalar destination also reads a loan produced by the selected arm of
an expression. In `v:i16 := if row.bit then &row.n else 0`, the `i8`
field `row.n` is read and widened only when `row.bit` is true.
For a writable scalar `x`, `x = if keep then &x else &y` reads the
chosen value before replacing `x`. A separate live loan of `x` still prevents the write.
An ordinary input can lend its value to `read`.
For example, `fn copy(n:i16): i16 => read(&n)?` keeps `n` read-only.
An integer local, result or read-only argument can also receive a wider
value. For example, `fn widen(src:&i16): i32 => src` preserves the sign.
To narrow a value, write `fn narrow(src:&u16): u8 => u8(src)?`.

Suppose `get(&box)?` returns an `&i16` on success. Write
`r := get(&box)?` to keep the loan or `x:i32 := get(&box)?` to copy
and widen the integer. In a procedure returning `i32`, you can write
`return get(&box)?` directly. To update an `i32` field, write
`saved.value = get(&box)?`.
[Integer reference example](../core/tests/integration/source_forms/logical_calls/arguments.py)

An assignment can follow several record fields. For example, with `edit b:Box`,
`b.left.len +%= b.left.capacity` updates the length in the
caller's record. The [nested field example](../core/tests/integration/source_forms/frame_places.py)
starts at 13 with capacity 2 and returns 15.

In an indented procedure, `rows[i].counter += 1` uses the declared type of
`counter` and the same arithmetic rules as `+`. The indices are evaluated
once, left to right. The old value is read before the right operand, so an
invalid index skips that operand. See the [nested update](../core/tests/integration/object_views/access.vive).
The independent `sourceFramed` reader records the original index expressions
and reuses their evaluated coordinates for the read and write.

<!-- vive:run -->
```sh
./vive run core/tests/integration/source_forms/logical_calls.vive recover_owned 3
```

```json
{"status":"ok","result":71}
```

With input 3, `bump` increments the field to 4. Its guard `pair.a < 4` fails, so `on fail return 7` returns marker 7. The caller sees the edited field and combines it with the marker as `(4 << 4) | 7`. The [loan rules](spec/SPEC.md#vc-005) describe how long a field reference can live. The [cleanup example](spec/SPEC.md#framed-refusal-cleanup) follows a refusal through several handlers.

### Edit an optional boxed child

Use `cell<T>` when moving the owner must leave its item at the same address.
`cell.new(box, item)?` infers a fresh `box` from `item`.
For example, `cell.new(box, owner.from(n)?)?` makes an owner and
moves it into the cell. If the cell allocation fails, the caller drops
the temporary owner. `&box[0]` lends the item. After the loan ends,
`cell.take(box, item)` returns it and frees the cell. A recursive tree
can store a child only on branches that have one.

<!-- vive:check -->
```vive
opaque variant Branch = End | Next child:cell<Node>
opaque record Node visits:word child:Branch

fn visit(edit node:Node)
  node.visits += 1
  visit_child(edit node.child)?

fn visit_child(edit child:Branch)
  if child.tag == Branch::End return
  with edit child as Next(box)?
    visit(edit box[0])?
```

Giving the helper just the branch leaves its sibling fields in place.
For a node in a collection, call `visit_child(edit nodes[i].child)?`.
The helper can open the selected arm with `with edit`. It updates the original
child and the block restores the arm even if the call refuses. Use
`&box[0]` for a shared read. No new allocation is needed to edit the
child. The [worked example](../core/tests/integration/objects/README.md#edit-a-boxed-store)
keeps a collection inside the box.

Keep the selected branch exclusively available until the block closes.
If a host callback swaps in a new branch while the old one is open,
restoring the arm can overwrite the replacement with a stale pointer.
The box keeps its item at a stable address. It does not keep the item
alive after disposal or let two callers edit the same branch. Finish
the edit before publishing a replacement. For a synchronous callback
on the same thread, give each active call
[its own pinned version](../core/design/packages.md#keep-a-version-alive-across-a-callback).

### Edit an arm of a nested variant

`patch` needs a writable buffer. `length` only reads it. Both work
with the buffer owned by the frame.

<!-- vive:check -->
```vive
variant Payload = Empty | Data items:buffer<u8>
record Frame body:Payload

fn patch(edit frame:Frame, at:word, value:u8)
  with edit frame.body as Data(items)?
    items[at] = value

fn length(frame:&Frame) -> n:word
  match &frame.body
    Empty => return 0
    Data(items) => return items.len
```

An empty frame refuses the patch before the block runs. If the index
is out of bounds, the block puts `items` back into `Data` and restores
the frame before propagating the refusal. Earlier successful edits
survive. The reader borrows the active payload for its arm.

Use `with move` to keep the payload on success. If an enclosing record
must remain live, give it a replacement field or open the record itself
with `move`. See how [`visit_close`](../core/std/owned_hash_set.vive)
consumes a visit while editing the set inside its cursor.

Inside `with move box`, use `move box.data` to transfer the opened field.
In `.(move box.data, box.count / scale)`, the owner stays in its slot
until the division succeeds. If it refuses, the scope restores `box`.
See [nested moves and refusal](../core/tests/integration/source_forms/opened_moves.vive).

### Share acquisition and cleanup

A fragment inserts statements into the caller's scope. Use one when
several acquisitions need the same cleanup rule.

<!-- vive:check -->
```vive
fragment OpenBuffer(syntax name, syntax elem, capacity)
  let {name}:buffer<elem>
  buffer.init name capacity ?
  on fail drop(name)

record Frame samples:buffer<u8> offsets:buffer<word>

fn make_frame(count rows:word) -> frame:Frame
  expand OpenBuffer(samples, u8, count)
  expand OpenBuffer(offsets, word, rows)
  pack frame samples offsets
```

`let {name}:buffer<elem>` introduces a buffer with the name supplied by the caller.
If opening `offsets` refuses, the first handler drops `samples`.
On success, `pack` moves both buffers into `frame`. Each iteration
of a `static for` has its own scope, so a handler installed there
ends before the next iteration.

Write `..body` on its own line wherever a statement fragment takes
an indented block. The caller must supply that block. To update an
older fragment whose last loop or branch continued into the caller,
put `..body` inside that loop or branch. Forwarding also needs an
explicit splice, as in [EachBit](../core/std/bit_indices.vive).
If some calls used to omit the block, supply the work they should
do there or give those callers a separate fragment. When
[updating a draft](../docs/migration.md), check where each caller’s
block ran before choosing the splice position.

The block sees the caller’s names. Its `break` or `continue` targets
the innermost loop at the splice without crossing a worker or
resident edit. `yield` supplies the nearest value match arm or edit.
Returning or refusing there can
skip the fragment’s remaining statements. Use the normal cleanup
rules when a value has to be restored on every exit.
The [slot helper](../core/std/acquire.vive) does this so other
operations can use the store while an item is away.

<!-- vive:check -->
```vive
import std.acquire (UpdateSlot)

fn erase(edit rows:slots<buffer<u8>>, i at:word)
  expand UpdateSlot rows i row
    row[at] = 0
```

Select `acquire` from the standard library. The helper saves the
original index privately. On fall-through it puts the item back there,
even if the block changes the index. A propagated refusal drops the item. Use an
[edit loan](../core/design/packages.md#keep-private-state-between-c-or-c-calls)
if the item must stay in the store on refusal.

You can list parameters after the name of a fragment or family, as in
`fragment Match opcode worker`. In a call, separate scalar operands with
spaces, as in `expand Match Op::lt compare_lt`. A call without operands
can use just the template name, as in `instantiate ByteBuffers`. Use
the parenthesized argument list when passing a table of rows.

Pass the places a fragment can read or write as parameters. Give
temporary values ordinary names. Each expansion has its own private
bindings, even inside another expansion. If a fragment declares a
worker named `right`, `invoke right(x,a)?` calls that worker even when
the file defines a procedure named `right`. The same rule applies to
both workers of [`invoke parallel`](../core/tests/integration/typed_modules/check.py).

```vive
fragment Swap place a place b
  saved := a
  a = b
  b = saved
```

`expand Swap(row.saved, old)` exchanges two values. The name
`saved` in the caller's argument still denotes the field. Names in
a caller's `..body` block also keep their original meaning. Inside
`instructions`, a supplied block can use `static if`, `static for` and
`static name := value`. An assembly fragment takes a block only when it selects its `..body`, at most once.

Pass the whole name of an existing place. If `Store` writes a `place dst`,
`expand Store(right2)` updates the caller's `right2`. A caller with
`static for stem in [right]` can write `expand Store({stem}2)`.
Passing `right` alone to a fragment that adds `2` gives it no access to
`right2`. For a computed suffix, pass `expand Store(stem{(1+1)})`
in that caller's loop. Passing `stem` and `{(1+1)}` separately still
leaves the fragment without access to `right2`. Selecting the name
from a list or forwarding it preserves this rule.

### Complete a name or supply a whole operand

Joined pieces such as `size_{T}` must spell one name when the active
row finishes binding them. A later default can supply the final
piece. Keep backticks around a quoted name, including a hyphenated
name or a protected keyword.

In a value position, the pieces can also form one numerical literal.
With `idx=1`, `{idx}0 == 10` compares 10 with 10. The receiving
type determines which literals it accepts. A complete `..` argument
still forwards inputs by name.

Suppose a caller forwards its `Cell` of type `u32` as `syntax T`.
The receiving fragment also has a private `Cell` of type `u16`.
Inside `` static for `T` in [Cell] ``, `expand Count(dst,{T})`
keeps the caller’s selection. `` expand Count(dst,{`T`}) `` selects
the private column. The helper can complete and read the same name
in both cases.

```vive
fragment Count(place dst,syntax T,syntax amount=size_{T})
  static {amount} := {T}.bit_width
  dst = {amount}
```

The two calls write 32 and 16 respectively, even with an unrelated
private `size_Cell` in the outer scope. Ordinary duplicate-name
errors still apply to declarations in the same scope.

If an older template reports `S_SYNTAX` with
`joined inputs must form one name`, use the spelling for the operation
you intended.

| Operation | Source |
| --- | --- |
| Select a grouped input | Write `{root}.{field}` with `src,data`, or pass `src.data` to one `syntax` input. |
| Iterate up to a bound | Replace `0{mark}{hi}` with `0..{hi}` when `mark=..`, or pass the whole `0..Bound::N` range. |
| Add a value to a field | Write `{before}+%{name}.extent+%{add}`. Pass each value where it is read. |

The error can point to `{bounds}` in a helper’s `static for`.
Follow that input back to the call and change the expression
that supplied the range.

A forwarded `Offset::I` index still selects its supplier’s `Offset`.
An omitted index with that default uses the defining module.
The same distinction applies to a range endpoint. A computed digit
suffix such as `Item{(i+1)}` stays part of the name.

A fragment with `syntax stem` can declare a fresh place with
`{stem}_count:word := 0`. Supply `row` to expose `row_count` in the
caller. The expansion can read or update it and pass its complete name
to a helper. A later expansion needs the complete name to reuse it.

To call a local function, pass its complete name as a `syntax` input.
For example, suppose both a module procedure and a local function are
called `row_read`. A fragment that adds `_read` to the caller's `row`
selects the module procedure. Supplying `row_read` selects the local
function, including its captures.

Private bindings include `:=` declarations, typed groups such as
`a b:T := value`, all groups in a `let`, initialized `using` names,
`place name = root` aliases, loop binders and `static name := value`.
An assignment with `=` updates an existing place. If an instruction
supplies a fresh destination, make that name private with `local high`
for `mulhi high a b`. To let the caller keep a result, assign it to a
`place` parameter.

Each call inside `static expand` gets its own locals and typed inputs,
even when two rows have the same value. Pass an enclosing accumulator
by name to update the same place on every row.
Inside the fragment, `saved := row.saved` binds the field value
to a private name. `Code::saved` also keeps its member name. In
`value(saved: saved)?`, the first `saved` names the callee's input and
the second reads the private place. The same rule applies in
`maskof(Code saved: saved)`. A template parameter or an enclosing
static binding still supplies its value in a selector. To keep bare
`saved` literal everywhere, list `local {saved}` and use `{saved}`
for the private name.
Inside `static expand {i} in ..count`, use `{saved}{i}` to name one
private place per index. Read the first with `{saved}0`. If you
prefer `{saved}_{i}`, read it with `{saved}_0`. These names stay private
when passed to another fragment.
Private loop binders can appear anywhere in a generated name.
In [the transpose worker](../core/std/native/transpose.vive),
`panel_{variant}_{item}_{side}` becomes `panel_wide_1_4` when
the two enclosing loops select `wide`, `1` and `4`.
You can make a local function private too. Declare `local read` and
define `read := fn => value` in the fragment. Call `read()?` there
or from another local function. To handle refusal, use `if try invoke read(result)`.
The caller's own `read` stays in scope in the caller's block.
A local function can append to an enclosing buffer with `buffer.put(data, item)?`.
Pass the place name without an `edit` prefix. The function captures `data`
for editing. The same applies to an indexed assignment such as `row[i] = x`
that writes an enclosing owner. Opening `tail := edit row.cells[i..]`
captures `row` for editing. Writes through `tail` update `row.cells`.
`pack point x y` edits a captured
`point` and takes `x` and `y`. `inject state Item x` edits a captured
`state` and takes `x`. `unpack` and a successful `case` write to their
payload destinations. The [worker example](../core/tests/integration/source_forms/logical_calls/families.py)
also writes to indexed storage and handles refusal before and after the writes.
`isolated` and `permit` check the same local function and its captured inputs.
Use `read := fn => &row.key` to lend a field when you call `read()?`.
`relay := fn => read()?` lends the same field even if a local shadows `row`.
With `read := move fn => &row.key`, the loan comes from the moved record.
Finish using the result before changing its backing place.
A stored closure can capture a private local even if the caller has a
place with the same name. Write `using task:Read := fn` for automatic
cleanup. Indent the function body, then resume at the declaration's
indentation to call `task.get()?`. Use `using on fail` when success
transfers the callable and refusal leaves it live for cleanup.
[Stored closure in a fragment](../core/tests/integration/callable/private.vive)
Inside `static for head in [fn]`, `using task:Read := head` also
inherits the method's inputs. If the method names an input `item`,
an indented body reads it with `item`. Use `{item}` for an enclosing
column of that name.
For one expression, use `using task:Read := fn => saved`. The method
supplies the input names and result type. Keep the backticks on a
keyword input in the body and in a named call, as in
`` fn => &`else` `` and `` task.get(`else`: &data)? ``.
A single fresh result stays
anonymous, so a method result named `saved` cannot hide the capture.
To rename the inputs of a method with one fresh result, write
`fn(x, y) => expression`. Their types follow the method's input order.
Write `edit` or `take` on inputs that need those modes.
The [loan example](../core/tests/integration/source_forms/logical_calls/declarations.py)
uses `fn(x, y) => &x` to borrow the first input.
For `fn get(self:&Self) -> value:&word@self`, write
`using task:Read := fn => &saved` to lend the stored copy of `saved`.
Keep `task` live until the caller finishes using the loan.
The [field example](../core/tests/integration/callable/implement.vive)
lends either field of a copied record or a separate input.
Use `invoke first(%G, out)?` to pass the captured members of frame
`G` in order. The [shared method](../core/tests/integration/source_forms/logical_calls/places.py)
lends a stored member even when a local shadows its name.
Use `invoke parallel sum(%G, a) | sum(%G, b)?` when both workers
read the same ordinary scalar inputs. Each gets its own copy.
Any places they edit must be disjoint.
If `G` supplies the first two inputs of
`fn sum<T:integer>(a b:T, k:word=6) -> out:T`, write
`invoke sum(%G, out:x)?`. The two inputs determine the type of
`x` and `k` defaults to 6. A direct call lends the places in `%G`
after evaluating the other arguments.
An inner stored function reads its captures when you create it.
In the [nested example](../core/tests/integration/source_forms/logical_calls/declarations.py),
`early` supplies its stored copy of `row`. The lexical function `late`
reads `row` after the caller changes it.
You can also splice a signature in the list. If `Pair` supplies
`left.data` and `right.data`, write `fn(..Pair) => &left.data`.
If the method already takes `..Pair`, you can omit the input list
and use `left.data` in either an expression or a block. A fragment
can declare `using target:Pick := fn => &left.data` this way.
An input group of the method shadows the enclosing group of the same name.
For example, the method can borrow `left.box.data` while its caller uses
`left.box` as a word.
Without a body, `value:word := fn` reads an ordinary place named `fn`.
Private names follow the usual place rules. For example, `clz hi n`
can introduce a word, and `each [hi mid]` can read both private places.
For more examples, see the [binary search](../core/std/partition_point.vive)
and a [private loop over buffer fields](../core/std/small_buffer.vive).

A `static expand` copies the expanded
statements into one scope, where a repeated `:=` is a duplicate
declaration. Use `using` inside the fragment or `static for` around
the call to give each copy its own scope.

Pass names built from an enclosing loop’s bindings directly to a fragment.
With one bare parameter, each value in the list selects a row.
For example, in `static for suffix in [lt le]`, the first copy of
`expand Match(Op::compare_{suffix}, relation_{suffix})` uses
`Op::compare_lt` and `relation_lt`. You can also write
`{group}::{member}` when the loop selects both names. Keep the pieces
of each name adjacent.

Use an indented procedure body when a fragment declares private places
such as `let {at}:word`. A raw instruction operand has no lexical scope
for the generated name.

Use `static expand` when each generated statement should stay in the
enclosing scope. It accepts the same names, tuples and record fields
as `static for`. For example, these differently sized buffers need
cleanup through the final `pack`.

<!-- vive:check -->
```vive
import std.acquire (Acquire)
record Frame samples:buffer<u8> offsets:buffer<word>

fn make_frame(count rows:word) -> frame:Frame
  let ..frame
  static expand (field, size) in [(samples, count), (offsets, rows)]
    expand Acquire buffer.init field size
  pack frame ..
```

If every field uses the same initializer and size, import `AcquireAll`
and write `expand AcquireAll buffer.init Frame(..) count`.
An explicit list such as `[samples, offsets]` selects a
subset in the order you give.

To mix buffers and slot stores with zero initial capacity, import `AcquireEmpty` and use
`expand AcquireEmpty([indices, rows])`. Each vacant local receives
its typed `..0` initializer and a cleanup handler. After `let ..result`
in the [selection example](#build-a-record-that-owns-several-collections),
`expand AcquireEmpty Selection(..)` initializes both stores in declaration
order. You can reserve or fill them before `pack result ..`. A refusal
releases the acquired stores in reverse order. These fragments come from
[`std.acquire`](../core/std/acquire.vive).

## Principles carried forward

The sections below track design questions from the [recovered language design](../docs/vive/20-vive-2-design.md). Use the [implemented profiles](spec/SPEC.md#typed-cpu-programs) to decide which source forms to write today. The [feature ledger](FEATURES.md) tracks each recovered contract and its evidence.

When reading a type, ask who owns the value, which access it permits, what keeps it valid, how it is represented, whether it can cross a task boundary, and what happens on each exit. A record carries its fields' obligations. A sum carries those of its active alternative. A returned index can depend on a collection's structure even when the collection itself is still live. The [validity rules](spec/SPEC.md#vc-006) describe that distinction.

## Candidate source ideas

The SX identifiers track authoring experiments. SX-01 through SX-06 come from the recovered design. SX-07 through SX-10 combine it with the Surface and Core reviews. The linked rules describe the scope of each mechanism.

| ID | Design question | What to compare |
| --- | --- | --- |
| SX-01 | How should [access modes](spec/SPEC.md#vc-005) distinguish viewing, editing and taking? | Explicit words, symbols and local inference. Count tokens and check aliasing and move errors. |
| SX-02 | Where should a [numeric domain](spec/SPEC.md#vc-001) require an explicit physical layout? | Inference, overflow, conversions and the layout visible to a codec or foreign caller. |
| SX-03 | Can [result alternatives](spec/SPEC.md#vc-003) carry each outstanding obligation directly? | Exhaustive handling, cleanup and propagation on success, refusal and uncertain completion. |
| SX-04 | Which [task observations](spec/SPEC.md#vc-008) can outlive a helper inside a lexical scope? | Collection storage, scope escape, dropped observations and ownership of unfinished jobs. |
| SX-05 | When must a caller join or recover a task result? | Cancellation and early exit with an unobserved result that owns a resource. |
| SX-06 | Can one [mutable traversal](spec/SPEC.md#vc-014) express disjoint loans? | Overlap, escaping references, logical indices, uneven chunks and refused spawns. |
| SX-07 | Which [control-flow details](spec/SPEC.md#vc-002) can the frontend infer? | Evaluation order, joins, loops, recursive calls, error edges and source locations. |
| SX-08 | How do [records, sums and wrappers](spec/SPEC.md#vc-007) carry resources? | Cleanup of active fields, partial initialization, failed insertion and private types. |
| SX-09 | Which facts belong in a [public signature](spec/SPEC.md#vc-012)? | Dependencies, mobility and outcomes needed by callers, plus the cost of retrieving them. |
| SX-10 | How does [lowering](spec/SPEC.md#vc-015) preserve evidence for an optimization? | Which subject a fact covers, what invalidates it, and which native attributes remain justified. |

## Responsibility belongs in the result

The recovered design proposed the following two interfaces. These sketches describe who owns each value after the call.

```text
submit(take request: Request)
    -> Applied(Receipt) | Refused(Request) | Unknown(Pending)
```

`Applied` supplies the receipt. `Refused` returns the request to its caller. `Unknown` gives the caller a pending operation to resolve before deciding whether to retry.

```text
choose_index(view input: PlanningInput, edit scratch: Scratch)
    -> Candidate(IndexId, OrderFacts) | NoCandidate
     | NeedCapacity(required) | PlanningError(code, subject)
```

The caller retains the input and scratch on every outcome. Only `Candidate` publishes an index and the ordering facts that justify it. `NeedCapacity` gives the caller the required capacity before it tries again.

## Compact resource use without hidden obligations

An acquisition makes a caller responsible for a resource before the next fallible operation. The design question is which cleanup the compiler can infer from a library policy and which decisions require an explicit transfer, retry or recovery. The [resource profiles](RESOURCES.md) work through these questions for SSH, files, sockets and other families. For supported Surface operations, consult the [library and protocol rules](spec/SPEC.md#vc-011).

## Selection rule

Evaluate candidate spellings and structured edits with the [token protocol](TOKENS.md). Give each author the same API information and require the same observable behavior on every outcome. Measure independent task success and total authoring cost, including setup and repairs. The [authoring research](../docs/research/agent-authoring-and-deployment.md) describes the experiments for typed edits, outcome forwarding and dependency inference.
