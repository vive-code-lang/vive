# Reading Surface source

A value function describes a calculation in terms of its inputs and result. A logical procedure (`fn`) also describes the places its caller can read, edit, transfer or receive. Both forms can appear in one module. Start with the [quick start](README.md#start-here) to build the tools, then run the examples below from the repository root. For the full grammar and rules, use the [Surface specification](spec/SPEC.md) or its [browser edition](spec/SPEC.html).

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
| A lookup for each named code | [Read a column on the member](#share-column-types-across-tables) with `IOAction::Scan.cost` |
| A hand-built table of numbers or records | [Compute its entries during the build](../core/design/packages.md#tabulate-an-indexed-value) with `tabulate Family.len`. |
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
work on the caller's own places. A fragment can evaluate an argument
more than once if it uses that argument several times. Mark the input
[`:expr`](#capture-a-value-in-a-fragment) to evaluate it once.
Leave it unmarked when the body decides whether to evaluate it.
For example, [`expand EnsureState state (new_queue()?)`](../core/design/packages.md#keep-private-state-between-c-or-c-calls)
creates a queue only when the handle is empty.

## Read a value function

Group adjacent names with the same type and mode, as in
`adjust(value delta:Balance)`. The caller passes two arguments in
order. The [signed example](spec/SPEC.md#s-numeric-005) gives −2 for
`adjust(-5, 3)`. A comma starts a new group, so `value, delta:Balance`
leaves `value` untyped.

Use `word`, `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`
and `bool` directly. Integer widths set the checked range. For a
[signed difference of two bytes](spec/examples/value-widths.vive),
convert both inputs to `i16` before subtracting.
For a byte `x:u8`, `word(~x)` flips eight bits before widening.
`~word(x)` flips all 64 bits. A named domain such as `domain Octet = u8;`
sets the interval and keeps the 64-bit carrier.

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/value-widths.vive --entry difference --inputs '[4,254]'
```

```json
{"status":"ok","value":-250}
```

`i16(a - b)` would trap when `a < b` because the subtraction uses
`u8`. Use `domain` for a distinct named interval. For borrowed inputs,
write `view src:bytes`, `edit dst:bytes` or `view values:words`.

Value records accept the same integer and Boolean types. Write `record Interval { lo hi:u8; }` to group
fields with one type. The [interval example](spec/examples/value-record.vive)
passes `Interval(lo, hi)` to a helper that reads the two fields. An
interval can also be a field of a larger value record or a sum payload.
If the module has imports or a sum with a tag named `Interval`,
use `r := Interval(lo, hi);` or name `Interval` in a parameter or
result type. Both forms select the value layout. In a
[data-only library](spec/SPEC.md#s-record-001), a field can
name a local domain such as `Channel` alongside built-in widths.

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/value-record.vive --entry between --inputs '[3,1,4]'
```

```json
{"status":"ok","value":true}
```

A [mixed module](spec/examples/mixed-records.vive) can use both layouts.
Here `toggle` receives a `Sample` with a nested `Point`. The place
function `count` packs and unpacks a separate `Counter`.
You can import value types from a module that only declares domains,
records or sums. A public record of built-in widths, such as
`pub record Count { value:word; }`, works in both kinds of function.
After `import types as t;`, write `c := t.Count(n);` in either
function. A value function can `return c.value;`. A place function
can consume `c` with `unpack(c, out);`.

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/mixed-records.vive --entry toggle --inputs '{"point":{"x":2,"y":3},"valid":true}'
```

```json
{"status":"ok","value":{"point":{"x":2,"y":3},"valid":false}}
```

The [first program](../docs/first-program.md) returns a single number. For a single return, write `=> expression;` in place of `{ return expression; }`.
In the [complete example](spec/examples/concise.vive), the public signature
determines the input and result type of the private helper.

```vive
module concise;
domain N = 0..10;

twice(n) => n+n;
pub run(n:N) -> N => twice(n);
pub quotient(n d:N) -> N => if d == 0 then n else n/d;
```

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/concise.vive --entry run --inputs '[5]'
```

```json
{"value":10,"status":"ok"}
```

Input 6 traps because 12 exceeds the upper bound of `N`. Write an effect
annotation before `=>`. Use `= target;` only to bind a provider.

In `quotient`, `d == 0` selects the first arm, so the division cannot
trap on zero. Both arms must meet the result contract. Put parentheses
around a conditional used as an operand, as in
`n + (if d == 0 then 1 else 1/d)`.

A function can also return a `Result` with a different payload type for each alternative. In the [match example](spec/examples/returned-match.vive), the helper `choose(n:N) -> Result[N,Code]` returns `Ok(n)` when `n` is positive and `Err(0)` when `n` is zero. Its caller uses `match` to select an expression and bind the payload. Only the selected expression runs.

To continue with the payload, write `Ok(count) := read(ready) else return 0;`.
The [pattern binding example](spec/examples/pattern-bindings.vive) returns
zero on refusal and uses `count` on success. A single `return` can also
stand alone after an `if` condition, an `else` or a match arrow. Use braces
for other branch bodies.

The [vector client](../examples/stdlib/vector.vive) also binds an owner
this way. Name every owner on success and release it or pass it on.
Use an explicit `match` if an unselected alternative could carry an
owner or the result borrows a resident. The [map client](../examples/stdlib/hashmap.vive)
handles the iterator on success and the returned map on refusal.

`sum Choice { Empty, Item(N) }` declares a type. You can also name a
function `sum`, bind `sum := a + b;` or read a field with `row.sum`.
Use `v:Choice := Item(n);` or let `v := Choice.Item(n);` supply the type.
A private helper such as `wrap(n) => Choice.Item(n);` can infer both types.
For a public sum imported under `r`, write `r.Choice.Item(n)`.
Match arms still use the short names `Empty` and `Item`.

```vive
pub run(n:N,mode:Mode)->Out {
  return match choose(n) {
    Ok(value) => Out(value)+Out(mode);
    Err(error) => (Out(10)+Out(error))/(Out(1)-Out(mode));
  };
}
```

With `n = 3` and `mode = 1`, the `Ok` arm adds 3 and 1. With `n = 0` and `mode = 0`, the `Err` arm computes `(10 + 0) / (1 - 0)`. Both calls to `run` succeed because the caller handles both results from `choose`.

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/returned-match.vive --entry run --inputs '[0,0]'
```

```json
{"value":10,"status":"ok"}
```

Keep `n = 0` and change `mode` to 1. The helper still returns `Err(0)`. This time its caller divides by zero while handling the error, so the calculation traps and the driver exits with code 1.

<!-- vive:run exit=1 -->
```sh
./surface/vive run surface/spec/examples/returned-match.vive --entry run --inputs '[0,1]'
```

```json
{"status":"trap"}
```

Use explicit bounds for a restricted domain, as in `domain Count = 0..20;`.
Either endpoint can name a built-in limit. For example,
`domain NonZero = 1..word.max;` excludes zero, and
`domain Below = i8.min..-1;` contains the negative signed bytes.
For a single value, write `domain Done = 0;` or `domain Missing = -1;`.
The [set API](std/hashset.vive) uses distinct singletons for `Done` and `Refused`.
For a whole integer range, write [`domain Tick = word;`](spec/examples/full-word-domain.vive)
or name a fixed width, as in `domain Delta = i16;`. Each declaration gives
the integers a distinct type. Even if two domains have the same bounds, use
an explicit conversion to pass a value from one to the other.

Read the inclusive limits as `Count.min` and `Count.max`. For example,
`n == Count.max` tests the last count. The same syntax works with a built-in
integer (`i8.min`) or an imported domain (`clock.Tick.max`). A local value
named `clock` takes precedence, so the last expression would read its
record fields instead.

A numeric helper can use its caller's interval. For example,
`last[T](x:T)->Bool => x == T.max;` tests the upper bound of each
requested `T`.

Use `row.total = amount;` to replace an existing field. Use
`total := row.total;` to bind its value to a new local.

Write `total += amount;` for `total = total + amount;`. A single numeric
record field can also be updated. For example, `row.total -= price + fee;`
subtracts the sum of `price` and `fee`. Use `total++;` to add one or
`row.total--;` to subtract one. These statements read the previous value
once and trap if the result falls outside its domain.

A typed destination can supply the domain for a byte or word read. Here
`at` checks the index and returns the selected byte only if it fits `Digit`.

```vive
module digits;
pub domain Digit = 0..9;
pub domain Index = 0..65535;
pub at(view data:Bytes, i:Index)->Digit { return data[i]; }
```

`n:Index := data.len;` checks the length against `Index`. In
`total += data[i];` the byte must fit the domain of `total` before
addition. An unannotated local can take its type from a later use.
If the domain is ambiguous, choose it explicitly, as in `Digit(data[i]) == 0`.
Keep `Digit(data[i])` when widening to another domain if the digit check matters.
[Checked reads](spec/SPEC.md#s-library-018)

On built-in integers, `+%`, `-%` and `*%` wrap at the operand width.
For a `u8` equal to 255, `x +% 1` gives zero. `x <<% k` and `x >>% k`
reduce the count modulo the width. For `x:i8` equal to −128,
`x >>% 9` gives −64. These operators also work on a named domain
covering the full unsigned word.
Use `<<` and `>>` to require a nonnegative count below the width of
the data. For `x:u8`, `x >> 8` traps and `word(x) >> 8` gives zero.
Checked left shift also rejects overflow. [Shift rules](spec/SPEC.md#s-numeric-004)

See the [domain rules](spec/SPEC.md#vc-001) for checked arithmetic, the [outcome rules](spec/SPEC.md#vc-003) for matching and propagation, and the [export guide](CORE_INTERFACE.md#direct-runtime-scalar-export) for what a native caller observes.

### Infer private parameter and result types

In the [pair example](spec/examples/private-value-returns.vive),
`pair(a b) => Pair(a,b);` takes two inputs. The record constructor gives
both inputs type `Digit` and the result type `Pair`. The public caller
returns `choose(pair(a,b))` as `Result[Digit,Digit]`. That contract lets
`choose` use `Ok` and `Err` in the two arms of its conditional.

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/private-value-returns.vive --entry digit --inputs '[3,0]'
```

```json
{"value":3,"status":"ok"}
```

With inputs `[3,8]`, the result is 8. If no typed caller determines the result, add `-> Type` when returning a bare number or tag. If an unqualified name denotes both a tag and a function, record or numeric domain, the result type determines which one the return uses. An imported module can introduce the tag.

A conflict between two numeric domains can be resolved with a checked
conversion such as `Digit(x)`. For records, sums and owners, check
that the argument in each position has the exact nominal type the
callee expects.

After `import std.vector as v;`, write `size(view xs) => v.len(xs);`.
The library call determines both the [resource view](spec/SPEC.md#s-infer-008)
and the result. The helper borrows the vector and returns its length or a refusal.

Keep the type on byte and word views and on each `edit` or `take` input.
For example, `first(view data:bytes) => u8(data[0]);` returns a byte by value.
Returning ownership requires an explicit result type.
See [private value inference](spec/SPEC.md#s-infer-004).

In a logical procedure, a named signature can supply word types
to a private helper. For example, after `signature Bounds(x high:word)`,
`private fn relay: Bounds` can call `within(x high)?` to supply both
types for `private fn within(n limit)`. With `..cfg:Bounds` as the
input group, write `within(cfg.x cfg.high)?` or `within cfg.x cfg.high ?`.
You can name a trailing input, as in `within(cfg.x, limit:cfg.high)?`.
The supplied place determines the type of `limit` even when you skip
another input with a default.

A fully typed public function can supply the same word types. At the
outermost level of its body, write a direct call, return a call such as
`return next(cfg.x)?`, or test its outcome with `if try within cfg.x cfg.high`.
Use explicit private input types inside nested public scopes. In a private
caller, a formal can still supply its type inside a block until a local
shadows it. To pass that local, declare the helper's input types.

## Read both exits of a procedure

A *place* is a typed location that can hold a value or be vacant. The signature describes its state at entry and on each exit. Consider `pair` in the [logical call examples](../core/tests/integration/source_forms/logical_calls.vive). The file sets the default place type to `word`.

```vive
fn pair(?low, val x, ?high) -> low high ! low high
  low = x
  high = x +% 1
  guard x < 8
```

| Where | What the caller knows |
| --- | --- |
| Entry | `low` and `high` are vacant. `val x` supplies a word by value. |
| Success (`->`) | Both outputs are live. At `x = 7`, they hold 7 and 8. |
| Refusal (`!`) | Both outputs are also live because the assignments precede the guard. At `x = 8`, they hold 8 and 9. |

`+%` wraps on overflow. `guard` takes the refusal path when its condition is false. In the same file, `observe` uses `first, second = pair(..)?` to bind the outputs under local names and propagate refusal. Here `..` supplies the input by name. The trailing `?` describes control flow. The leading `?` in `?low` describes the place on entry. The [native caller test](../core/tests/integration/source_forms/logical_calls/native_calls.py) reads both outputs on each exit.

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
is required. Both words default to one. A type, default, field selection
or signature splice ends an input group. Keep a comma to end an untyped
group or before `&role`. See the [integer decoder](../core/std/leb128_read.vive).

A mode applies to the whole group. Without a type annotation, each name
keeps its own default type. In the [bit writer](../core/std/bit_writer.vive),
`fn bits_write edit dst pos, width value` edits a mutable byte view and a
word cursor. The comma ends the edited group. `width` and `value` are read-only.

Without parentheses, write `fn add x:word step:word=1 -> word = x +% step`.
`add(5)?` returns 6. The [bitmap operations](../core/std/bitmap.vive)
declare an optional input before `=>`.

The same defaults work in C bindings. With
`extern c add(x:word step:word=1) -> word = add_step`, `add(x)?`
passes both `x` and one to `add_step`. See the
[typed provider and C client](../core/tests/integration/object_providers/README.md).

### Give success results a default

Put related results in the final group of the signature. For example,
the usual shape in this decoder has zero width and flags.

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
Separate the two groups with a comma or a type annotation. The default must
be an integer literal that fits every result in the final group. Vive
checks the resolved types even if you supply every result explicitly.
A bare `return` publishes the slots already assigned. A refusal
uses only the `!` outputs. An explicit `..0` keeps its usual meaning,
including when it constructs one aggregate.

### Pass positional values

Inside a logical procedure, spaces can separate names, literals and
simple indexed paths in a call or constructor. Here the two constructor
fields become the two inputs of the tested call.

```vive
places: word
record Point repr C x y:word derive copy forget
private ordered x y
  guard x < y
fn width low high -> size
  p := Point(low high)
  if try ordered(p.x p.y)
    return p.y - p.x
  return 0
```

`width(2 7)` returns 5. With `width(7 2)`, the test refuses and
the caller returns 0. Use a comma around a mode or an expression,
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

In this indented file, the newline ends each statement. Omit the trailing
semicolon. `fn width` exports the procedure. You can also
write `pub fn width`. To use braces and semicolons, start the file
with a module declaration such as `module dimensions;`. In that
module, write `pub fn` to export a procedure.

`private ordered` declares a helper visible in this module.
`private fn ordered` means the same thing. Keep `fn` when generating
a name that might itself be a declaration keyword such as `table`.
If a qualified call such as `math.ordered(x, y)?` names a private
helper, the diagnostic points to its declaration. Call a public
wrapper from the importing file.

A signature can give its trailing integer inputs a default.
In `fn fault(kind:word, detail:word=0)`, a call to
`fault(kind)?` supplies zero for the detail. Use `fault(kind, pc)?`
to include a location. A group such as `low high:u8=u8.max` supplies
255 for each omitted value. `fault(..)?` takes `kind` from the caller and
uses a visible `detail` or its declared default. If `..p:Inputs`
contains only `kind`, `fault(..p)?` uses that same default.
`fault(..p detail: pc)?` overrides it. A range over a record still
requires each selected field. For a single named result, a binding
such as `sold = quote(..)?` selects the logical inputs and their defaults.
A physical invocation supplies its full frame. In a braced `proc`,
`(val x y:word, low? high?:word)` passes two words by value and
reserves two vacant words. Keep the comma between groups and put
`?` on each vacant slot. `read x y:word` requires the procedure and
its callees to leave both input words unwritten. Use `edit state:State`
to update a retained object in the caller’s storage.
[Physical frame example](spec/SPEC.md#physical-frame-procedures)

In a logical call, you can name inputs after any positional inputs.
Write each name once, in declaration order. With
`fn price(seed:word, fee:word=7, scale:word=2)`,
`price(seed, scale: 5)?` uses a fee of 7 even if the caller has a local
`fee`. Write `price(seed, .., scale: 5)?` to use that local.

### Give record fields a default

A `record` or `resource` can declare the usual value of an
integer field. Here `stride` defaults to one for a contiguous span.
The caller supplies `first` and names `count` after the omitted field.

```vive
places: word
record Span<T> repr C first:T stride:word=1 count:word derive copy forget

fn end_at first n =>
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

A group shares its default. Given `record Cursor repr C index offset:word=0 derive copy forget`,
write `Cursor()` or `let cursor:Cursor = .()` to start with both fields
zero. `Cursor(..)` uses a visible `index` or `offset` before its default.
`Cursor(..row)` takes those values from `row`. `Cursor(..0)` explicitly
supplies zeros even when the declaration gives other defaults.

### Forward arguments by name

A standalone logical call such as `add_to(.., word(n), field.x)?`
forwards matching input names, including their declared modes, then
evaluates the supplied arguments. For a procedure with only inputs,
the short call can widen a value or read a field before its owner is
edited. For example, these two calls have the same meaning.

```vive
advance(edit clock, clock.tick)?
advance(.., clock.tick)?
```

Here the declaration is `fn advance(edit clock:Clock, previous:word)`.
The gap supplies `edit clock`. Write `invoke` when you want to pass
physical places, including destinations. [Forwarding rules](spec/SPEC.md#physical-frame-procedures)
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

`count(..packet ..)?` looks for each input among the fields of `packet`.
The trailing `..` supplies a caller's place when the field is missing.
A stored `packet.limit` takes precedence over a local `limit`. If
`packet.limit` [names a nested field](#declare-a-record-layout) and
a local `limit` names a different place, the compiler asks you to
choose. Write `count(..packet .., limit: limit)?` to keep the local.

Ranges and overrides with simple values can share a group. For example,
`count(.. limit: n)?` forwards the local `data` and supplies `n` for
`limit`. In `count(.. packet limit: n)?`, the space after `..` still
belongs to the projection from `packet.data`. To follow the bare range
with a positional value, write `count(.., n)?`. Use commas around
compound operands, as in `count(..packet, limit: n + 1)?`.

For two signature groups, write `score(..a ..b)?` or
`score(..a, ..b)?`. The space before `..b` starts a new operand.
Keep a fallback marker with its source, as in `..a..`.

To pass the same literal to several inputs, write `..3` or `..0`.
For a method with four scalar inputs, `pair.score(..3 5)?` means
`pair.score(3, 3, 3, 5)?`. Vive checks each `3` against its own
input type. Use a named argument to override a position.

For a `val` or `take` input, `..0` can construct a fresh value of
the inferred type. Given `rows:slots<buffer<u8>>`, for example,
`state_install(edit rows, ..0)?` installs an empty buffer in slot zero.
If a later input refuses, the caller drops any fresh owners it staged.
Spell out edits and moves of existing places. See the [worked calls](../core/tests/integration/source_forms/logical_calls/arguments.py).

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
procedure, or change a slice boundary in a later argument.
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
place ..meter.counter, values = meter.samples, meter.count
step = input
if try invoke advance(..)
  values[count] = total
  count += 1
```

`place ..meter.counter` gives each direct field its own name.
`meter.count` introduces `count`. `values = meter.samples` chooses
a different name. Each access uses the original record, so a call can
see and update the live fields even if it refuses. The declaration
itself makes no copy and takes no loan. [Run both outcomes](../core/tests/integration/source_forms/live_fields.vive).

Use `count += step` to add to a writable place. In a braced procedure,
end the update with a semicolon. For example, [`bump`](../core/tests/integration/typed_modules/store.vive)
uses `revision +%= 1;` to wrap an unsigned increment.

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
into `cells`. A procedure header accepts a literal or a named word.

The row name also exposes the fields its type selects. For example, if
`Window` selects `first` from `span`, a `place row = windows[i]`
lets you call `row.first.bump()?` on `windows[i].span.first` at the
captured position.

With [byte layouts](../core/std/byte_layouts.vive) imported, use
`place next = data.LE16[i + 1]` to name the next 16-bit cell.
`place next = data.u16le[i + 1]` starts one **byte** past offset `i`.
See [worked examples](../core/tests/integration/source_forms/logical_calls/places.py).

To pass a different step without writing `meter.counter.step`, use
`if try invoke advance(.., step: 1)`. In a frame call to a visible
procedure, put the overrides immediately after `..` in declaration
order. You can rename an output on either exit the same way.
You can also name trailing operands without `..`. Supply every destination.
For `fn read(x:word, scale:word=2) -> value:word ! code:word`,
`if try read(x, value: n, code: reason)` uses scale 2 and binds `n` on
success or `reason` on refusal. With `if try read(x, .., value: n, code: reason)`,
a visible `scale` takes precedence over 2. The same defaults and labels
work in a tested method such as `if try meter.read(x, value: n, code: reason)`.
Names such as `view` can denote a field in `page.view` or a fresh
destination in `if try page.read(value: view)`.

For `fn process(take msg:Packet) -> msg ! msg`, both exits give the
owner back. Test the call with `if try process(move msg)`. In the
callee, `return msg` and `return move msg` both keep the original
slot live. Use `fail msg` or `fail move msg` on refusal.

Pass scalar literals directly to typed inputs. For a procedure that
takes `tag:u8`, `scale:f32` and `ready:bool` and returns a single
value, write `if try decode(0xff, 2.5, true, result)`.

Use `if !try` when you want to handle refusal next to the call.
For example, `if !try invoke advance(..) return 0` takes the early
return on refusal. On success, execution continues on the next line.
For simple operands you can write `if !try invoke advance .. return 0`.
Use `then` to separate a test from another operation on the same line,
as in `if try adjust count item value then invoke add total value ?`.
On the next line, write `else` followed by one statement, such as
`else data[pos] = value`. Each arm can also have its own indented block.
Use parentheses and commas when an operand needs its own spaces.
For example, `if try quote(&prices[i], edit i, cents)` borrows the
selected price before the call can change `i`. With matching names
you can write `if try quote &prices[i] ..`. A missing price takes the
enclosing failure path before the call. A refusal by `quote` takes
the `else` branch.
The operation runs once. Each branch has exactly the places and
permissions on its declared exit, including any returned owners.
[Example with an owner and a diagnostic](../core/tests/integration/source_forms/logical_calls/results.py)

For a generic constructor, give the result type once. With the
[owned map](../core/std/owned_hash_map.vive), for example, write
`let table:HashMap<word,word> = map_init(0)?`. If the arguments
determine the result type, you can write `table := make_table(n)?`.
A helper can write several results directly into fresh locals or the
caller’s vacant outputs. In [`observe`](../core/tests/integration/source_forms/logical_calls.vive),
`pair(..)?` writes `first` and `second` on both exits. Splitting a
declaration from its initializer or using a type alias preserves this
choice. Return, move or drop each owner on every exit that holds it.

Write `let mask:u32 = if enabled then u32.max else 0` to choose between
two literals in a known integer type. A generic call can infer that type
from another argument or the result. Both literals must fit.

With `fn first<T>(a b:T) -> value:T = a`, write
`item := first(9, u16(n))?`. The second argument supplies the type
of the first. Likewise, `first(1.5, f32(2))?` uses `f32` for both.
Given `record Cell repr C value:word derive copy forget`, `first(.(9), Cell(n))?` returns a
`Cell` whose value is 9. This also works in arrays and generic
constructors, as in `cells := [Cell(n), .(7)]`. A row of literals
can use the type of another row. With `b:u16`, `[[1 2], [b 4]]` has
type `u16[2][2]`. The compiler reads the types first and evaluates
arguments in order.

An inferred arithmetic local keeps the chosen width. With `item:u16`
and `fn second<T>(a b:T) -> value:T = b`, `v := second(9, item)? +% 1`
binds a `u16`. Write `v:word := second(9, item)? +% 1` to widen the
sum before later arithmetic. The first addition still uses `u16`.

If `sample` is an `i16`, `pick := if enabled then sample else -1`
infers `i16`. With two integer literals, `step := if enabled then -7 else 2`
infers `i64` because one value is negative. Integer arms with nonnegative
domains infer `word` unless you supply a destination type. A decimal
literal takes the precision of a floating arm. Only the selected arm runs.

A call inside a loop can introduce a scalar local in its result position.
Here each visit to `read_small` starts with a vacant `part`. On refusal
the branch supplies the value used by the sum.

```vive
places: word
fn read_small i =>
  guard i < 3
  return i + 1

fn subtotal n =>
  sum = 0
  for i in ..n
    if !try read_small(i, part)
      part = 0
    sum += part
  return sum
```

If you declare `part` separately, the call needs that existing place
vacant on every visit. Use `drop part` after its last use in the loop.

A loop can also pass a freshly returned value directly to a reader, as in
`sum += weight(make_piece(i)?)?`. Each visit gives `make_piece` a vacant
result place when the value is unanchored and permits forgetting.

Use `using` for an owner that should be dropped when you leave the
block. To transfer a fresh owner straight to another procedure, put
its constructor in the call. With `owned_hash_map` and `slot_state`
in your [package](../core/design/packages.md), both of these procedures
infer the arguments to `map_init`.

```vive
type Counts = HashMap<word,word>

fn room(n:word) -> count:word
  using counts:Counts = map_init(n)?
  return map_capacity_ref(&counts)?

fn install(edit state:slots<Counts>)
  state_install(edit state, map_init(0)?)?
```

In `install`, the slot type supplies `Counts`. A place later in the
argument list or a typed result can supply the type too. Calls still
evaluate their inputs from left to right. If a later expression refuses,
the caller disposes of a fresh owner that has yet to transfer.

When you specify type arguments, give the complete list in declaration
order. For example, `map_init<word,word>(n)?` supplies both `K` and `V`.
If the count is wrong, the diagnostic shows the expected parameter list.

A consuming parameter can take a literal, an arithmetic result or
an indexed read directly. Passing `rows[i]` reads a copy and transfers
it. Use `move row` to transfer an existing local.

### Return one value

Write `-> word` or `-> Point` to return one unnamed value.

```vive
record Point repr C x y:word derive copy forget
fn point x y:word -> Point = .(..)
fn origin(): Point = point(0, 0)?
```

A single builtin type, capitalized name or compound type such as
`&Point@src` works after `->`. A declared place wins if it has the
same name. Use `-> :T` to force a type, including a lowercase alias.
With parenthesized inputs, `): T` also works. Use `=>` for the default
place type. A framed call supplies an unnamed destination by position.

Use `-> count:word` to name a result that callers can forward. Under
`places: word`, `-> count` is enough. If an older procedure used
`-> bytes` to name a word count, write `-> bytes:word` to keep its
name and type.

`vive signature` leaves the result unnamed. In its call examples
it chooses a fresh destination, even when an input is named `result`.

An expression beginning with `=>` belongs to the function that
computes it. To share the result type, write `signature Read(x): word`
and `fn peek: Read = x` under `places: word`.

After a result written in the header, use `=` or `=>` for an inline
body. For example, `fn next n:word -> word => n +% 1` wraps at the
largest word. A named signature such as `fn next: Step` uses `=`.

An indented function with one anonymous result can end with a value
at the same indentation as its first statement. Word examples include
`clz(x)`, `lane.add(a,b,8)` and `maskof(Signal, Retry)`. For an `f32`
or `f64` result, you can write `sqrt(x)` or `static(sqrt(4))`.
Typed constructors and calls returning one value work here, including
`lookup(key)?`, `key.lookup()?` and `lookup(..)?`. The anonymous result
exists only on success. If the callee also produces a partial value on
refusal, Vive drops it before propagating the refusal. Bind it to a
named place to use it in a handler. Explicit invocation
policies, outcome edges, and complete frame destinations select
statements. Use `return` for early exits.

```vive
places: word
private fn half x => x >> 1

private fn quarter x =>
  y = half(x)?
  half(y)?

private fn first samples:view<u32> -> u32
  samples[0]

fn half_first samples:view<u32> =>
  if try first(.., value) return half(value)?
  0
```

For an ordered choice, put each condition and its result on one line.
End with the value to use if all conditions are false.

```vive
fn cell_bytes(x:word) -> :word
  x <= u8.max => 1
  x <= u16.max => 2
  x <= u32.max => 4
  8
```

A rule `condition => result` returns the result when the condition is true.
It can appear before another statement or inside a block. A false condition
continues to the next statement. The result can be a tuple and can omit
defaulted outputs.

```vive
fn find_offset(data:bytes, key:word) -> at:word, found:word=0
  key > u8.max => data.len
  for i, byte in data
    byte == key => i, 1
  return data.len
```

Both the condition and the chosen result may call a fallible expression
with `?`. A refusal takes the same path as in an explicit conditional return.
Inside a `match`, each outer row selects a pattern. A statement within an
arm can use a return rule. See the [example with effects](../core/tests/integration/source_forms/ordered_value.vive).

### Continue after a call in a match

A single expression after `=>` returns from the procedure. Write `invoke`
before a call to continue after the match on success. You can also put
the call on its own indented line.

```vive
places: word
private fn tick(edit count)
  count++

private fn visit(edit count, op)
  match op
    0 => tick(edit count)?
    1 => invoke tick(edit count)?
    2 => guard count
  count += 10
```

Starting at 1, `op = 0` leaves the count at 2. `op = 1` also runs the
addition and leaves it at 12. The guard in arm 2 refuses a zero count.
[Complete example](../core/tests/integration/source_forms/match_calls.vive).

### Assign the first matching value

An assignment or update can take a guarded value on the same line.
`flags |= active => mask` checks `active` before updating `flags`.
For several alternatives, indent the rules under the same destination.
The first true condition selects a value and ends the group.

```vive
places: word
fn schedule high ready -> priority dispatch
  priority = 1
  priority =
    high => 3
    ready => 2
  dispatch = priority > 1
```

If both inputs are set, `high` wins. With both inputs zero, `priority`
keeps its initial value of 1. To initialize a fresh place on all paths,
remove the initial assignment and add `_ => 1` as the last row. A
destination such as `ready[i]` checks its index on the selected branch.
A tuple such as `rank time =` assigns both places from the same row.
[Effects and refusals](../core/tests/integration/source_forms/ordered_assignment.vive)

### Bind and return several results

For a single local, use `x := expression` to infer its type or
`x:T := expression` to supply it. For example, `weight:f64 := 16`
initializes a floating-point local. `let weight:f64 = 16` does the
same thing. Put a jump label on its own line before a fresh binding.

To start several locals with the same value, group their names before
the type. `left right:u8 := sample(edit pos)?` calls `sample` once and
copies its result. You can also write `let left right:u8 = sample(edit pos)?`.
In a physical `proc`, end a local declaration with `;`.
To update both later, write `left = right = sample(edit pos)?`. If the
call refuses, both places keep their old values. Edits to `pos` still
take effect. A value shared this way must permit copying.

An integer can widen to the declared type. To narrow a `word` named
`n`, write `x:u32 := u32(n)?`. For a call, write
`x y:u32 := u32(read(n)?)?`. The call runs once. The conversion
refuses if the value exceeds `u32.max`.
[Typed call example](../core/tests/integration/source_forms/logical_calls/declarations.py)

An explicit `word(n)` keeps its unsigned domain. For `n:i16`, write
`x:i32 := n` to preserve the sign. Write `x := i32(word(n)?)?` if
negative inputs must refuse.
[Signed conversion example](../core/tests/integration/source_forms/logical_calls/scalars.py)

Use `:=` to introduce several locals with different types in one scope.
A single call can supply all the results. Initializers can still use the
surrounding names. For example, `x := step(x)?` inside a nested block
passes the outer `x` and binds the result to the inner `x`.

An indented function with several named results can end with a
comma-separated tuple at the same indentation as its first statement.
The values fill the declared results in order. In `dimensions`, the
last line supplies `h` for `rows` and `w` for `pixels`.

```vive
private fn dimensions(x y:word) -> rows:u16, pixels:u32
  h w := u16(y), u32(x)
  h, w

fn area(x y:word) -> size:word
  h w := dimensions(x y)?
  return word(h) * word(w)
```

The result names can also come from the declaration. In the example
above, both `dimensions(x y ..)?` and `x.dimensions(y ..)?` bind
`rows` and `pixels` like
`rows pixels = dimensions(x y)?`. The final `..` supplies any
remaining inputs by name. A computed argument works too, as in
`dimensions(x + 1, y, ..)?`. Use an explicit assignment when the
caller needs different names.

With `=`, different branches can fill the same procedure-local places.
With `:=`, the names belong to the current block. Spaces can separate
simple destination names in both braced and indented functions. In a
braced body, write `a b := pair(x 3)?;` to bind two fresh results.
On the right, and after `return` or `fail`,
use the same positional groups as in calls. For example, `a b = b a`
reads both values before swapping them. This works for [records with
`copy` and `forget`](../core/tests/integration/objects/storage.vive) too.
A comma separates a group
from an expression, as in `return found index, count + 1`. Use commas
between destinations that include field paths. For example,
`row.low, row.high = row.high, row.low` swaps the fields. With an
input declared `edit ..row:Pair` you can write `low high = high low`.
To swap fields in a collection, [open an indexed edit](#update-a-stored-record)
and assign to the resident's fields. A `set row(…)` update writes
each field immediately, so the next expression sees the new value.

When only a few inputs vary, write the calculation once with
`each [a b c]`. For example, read three binary32 samples at
independent positions.

```vive
fn read_rgb(src:bytes, r g b:word) -> red green blue:f32
  red green blue = f32.from_bits(src.u32le[4 * each [r g b]])?
```

This reads positions `r`, `g` and `b` in order. In the
[dot product](../core/std/dot_product.vive), `each [a b].u16(big)[at]`
reads two buffers at one position in the selected byte order. With two columns,
`each [x y] + each [dx dy]` means `x + dx, y + dy`. Give each
destination one cell in every column. A cell can be a name, a field
like `point.x`, or an unsigned integer literal.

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
an existing destination keeps its type. A fresh destination is a
`word`, so adding one to 255 gives 256. [Worked example](../core/tests/integration/tooling/forward.vive)

### Construct records from named inputs

When building a record, use `..` for fields with matching local
names. Append a scalar literal to supply the same literal to those
fields. Positional operands follow declaration order. A field count
error shows the constructor as written, including any import qualifier.
If you supply too few fields, it names the first missing field.

```vive
record Sample<T> tag:word low high:T scale:u8 derive copy forget

fn sample(low high:word) -> row:Sample<word>
  return Sample(17, .., 2)

fn empty_sample(tag:word) -> row:Sample<word>
  return Sample(tag, ..0, 2)

fn capped(src:ref<Sample<word>>, limit:word) -> row:Sample<word>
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
`record Sample repr C values:u16[2] derive copy forget`, write `let sample:Sample = .([7 9])`.
To replace the pair together, write `sample.values = [left right]?`.
If either conversion refuses, the previous pair stays in the field.
Use commas between expressions, as in `[x + 1, y - 1]`.
The contextual constructor `.(left right)?` works for the same array.
See [arrays of records](../core/examples/compare_windows.vive).

When the elements follow a pattern, write the pattern once.

```vive
let offsets:word[4] = [static for i in ..4 => base + i]
let chunks:bytes[] = [static for n in [2 0 1] => data[4*n,4]]
```

The selection expands at compile time. The expressions run in the
order shown, stopping on refusal. The second line borrows four bytes
at offsets 8, 0 and 4. Use one selection for the entire initializer
and keep it on one line.

You can also supply a call's positional arguments this way.
`plot(static for name in Axes => read(name)?)?` reads one value for
each name in `Axes`. Each parameter of `plot` supplies the expected
type for its own `read`. See the [Python binding](../core/packages/cpython/README.md).

For a live `row:Sample<u16>`, use `set row(low, high)?` to update just
these two fields. If only `high` is too large, `row.low` already holds
the new value. When callers need both changes to succeed together,
construct a complete replacement before assigning it to `row`.

Logical input calls can use the same place forms. For example,
`sample(..point, high: limit)?` supplies `point.low` and `limit`. An
argument that needs a mode keeps it, as in `clock: edit timer`.
A projected range can use a nested path such as `..point.bounds`.
Keep any constructor `move` explicit. The compiler checks each
field just as it would if you wrote the operands out. `..0` also fills
nested numeric records and fixed arrays. For example, if
`record Batch<T> start:word rows:T[4] count:word derive copy forget`,
then `let batch:Batch<Sample<word>> = Batch(2, ..0, 4)` initializes
all four rows. When the destination already has a type, write
`let rows:array<Sample<word>,4> = ..0` or assign `rows = ..0`.
For a buffer or slot store, the same fill creates a fresh empty store.
This works through visible record fields. Each nested buffer or slot
store starts empty. A custom allocator needs an explicit constructor. A private
record with a disposer can publish its empty value as shown below. If a later field refuses, earlier fresh
owners are released in reverse order.

```vive
record Stream cursor:word pending:buffer<u8> rows:slots<word>
fn new_stream(start:word) -> stream:Stream = Stream(start, ..0)
```

This constructs two independent stores. It allocates no payload and
does not construct any of their elements. If a later expression refuses,
the constructor drops fresh owned fields in reverse order. A named
`move` still transfers its input only when the whole record is ready.
An opaque record can define what empty means for callers.

```vive
pub opaque mobile record Index<T> rows:slots<T> mask:word derive zero(mask: word.max)
fn new_index() -> index:Index<word> = ..0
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
`let cursor:Cursor = ..0` to `Closed`. Put the empty case first.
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
In a braced module, write `Branch(left right:Box<Node>)`. A comma
ends a group, so `Shift(first last:word, word)` has two named fields
and a third, anonymous word.

A variant gives each case a zero-based ordinal. In the
[queue example](../core/tests/integration/packages/queue/jobs.vive),
`Payload::Mark` is zero and `Payload.len` is two.
`jobs[i].payload.tag` reads the active case without copying the job.
`array<word,Bin.len*Payload.len>` reserves one counter per bin and case.
Reordering cases changes their ordinals. Use a `codes` family with
explicit values when numbers must stay fixed across revisions.

Use the case name when the destination selects the variant. To infer a
fresh local's type, name the family too, as in `t := Token.Letter(n)?`.
Append `?` to check each integer field before evaluating the next one.
For `variant Maybe<T> = Empty | Some value:T`, `m := Maybe.Some(n)`
infers `T` from `n`. For an empty case, write `m:Maybe<u16> := Empty()`
or `m := Maybe.Empty<u16>()`. A declared destination also supplies
unused type arguments when the qualifier names the same alias.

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
In a match, `Letter(..)` binds `byte` by its declared name for this arm.
For a larger case, `Data(first, .., last)` renames the two ends and
keeps the declared names in between.

### Borrow or copy record fields

To use all the fields of a record throughout a procedure, put `..` before
the input name and give its type. The caller still passes the whole record.

```vive
record Span repr C low high:word derive copy forget
fn width(..span:&Span) -> n:word = high - low
fn trim(edit ..span:Span, start:word) -> n:word
  low = start
  return width(&span)?
```

Here `low` and `high` name live fields of `span`. The edit to `low` remains
visible even if `width` refuses. To bring just `low` into scope, write
`edit span(low):Span`. You can still read `span.high` or pass the
whole record. List several names as `span(low high):&Span`.
Use `place ..span` inside a block to limit the scope, or
`place first = span.low` if another place already uses `low`.

The same selection works when you create a local record. For example,
`span(low) := next_span()?` names just `low`. Write `..span := next_span()?`
to name every direct field. The names come into scope after the
initializer succeeds. Assigning to `low` then writes to `span.low`.
If `span` is a shared borrow, its fields stay read-only.
[Worked example with both exits](../core/tests/integration/source_forms/logical_calls/members.py)

When a loop should use the same small configuration throughout, pass
the record by value to the procedure containing the loop.

```vive
record Mask repr C keep high:u8 derive copy forget

fn filter(edit dst:mutbytes, src:bytes, val ..mask:Mask)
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
imported type, write `-> :module.Type` to select the type. In the body,
`let value:m.Row = m.Row(m.Row)` selects the type, its constructor,
and the input in that order.

### Update a stored record

Use an indexed edit when the caller has a sequence of updates for one
resident. The body names the item and captures the outer places it uses.

```vive
defaults word wrapping
record Score repr C points derive copy forget

fn add(edit rows:slots<Score>, at, edit attempts, amount) -> total
  edit rows[at] as row(points) -> total?
    attempts += 1
    points += amount
    guard points < 100
    return points
```

The index is evaluated once. An unoccupied slot refuses before either
increment. If the guard refuses, both increments are visible. On success,
`return points` finishes the edit body and binds `total` in `add`. A caller
can continue below the block. Use `else label` in place of `?` to handle
a refusal at a local label. Omit the output group for edits that return
only a status. [Example with a sibling counter](../core/tests/integration/source_forms/logical_calls/places.py)

Inside a fragment, the resident name can be local to each expansion.
For example, `fragment Add rows i amount local row` can use
`edit rows[i] as row?` and update `row.points` in the block. The caller
keeps its own `row`. For a stored array, open `edit row[..]` inside
the block to keep the window within the resident edit.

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
If both inputs accept windows, use `[..]` to pass one whole field
alongside a window of its sibling. Keep dynamic cuts together so
Vive can prove the two windows disjoint. With a logical call like
`stamp(i, edit rows[i][step(edit i)?..])?`, the first argument
captures the old value of `i`. With `invoke stamp`, the first
argument names a place. Its value at dispatch includes the edit.
Both forms select the row before evaluating the cut.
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
if try pair(edit a[0].left, edit b[index].right, ..)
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
upper bound. The loop evaluates `limit` once. With an empty interval,
execution continues after the loop.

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
| `for i, job in &jobs over first..limit` | The original index and a shared reference |
| `for value in data.u24be over ..count` | The first `count` packed words |

For a word allocation, `for value in src` works with `src:owner`
or `src:&owner`, including type aliases. It copies each word in
index order and leaves the allocation in place.

If each job has fields `start` and `limit`, write
`for i, job(start limit) in &jobs` to read them by name.
Use `for ..job in jobs` to name all the fields of a copy.
These names refer to the current item for the duration of the body.
An outer name becomes visible again when the loop ends.

To update the element in a collection, use `for place job in jobs`.
The indexed form below works like a count loop with `place job = jobs[i]`
at the start of its body. The place captures the index for that iteration.
Each access uses the collection’s usual permissions and bounds check.

```vive
record Job repr C ticks:word derive copy forget
fn charge edit jobs:mutview<Job>, start:word
  for i, place job in jobs over start..jobs.len
    job.ticks += i
```

An iteration that skips the access can keep going, even when the given
range runs past the end of the collection. To access fields by name,
write `for place job(ticks) in jobs` or `for place ..job in jobs`.

The place has the same type as a read of `jobs[i]`. For example, a
`mutbytes<u16le>` view gives you a `word` for each complete two-byte
cell. Writing back checks that the new value fits in 16 bits.

To update an outer `job` each time, write `for set job in jobs` or
`for i, set job in jobs`. This assigns `job = jobs[i]` before the body.
If you previously opened `job(start limit)`, those names follow each new
value. An empty loop leaves `job` unchanged.

To read corresponding items from several collections, give the item names
and the collection paths in the same order. The first source sets the
default extent. Put `where` after the inputs and any bounds to run the
body only when a condition holds.

```vive
fn apply samples factors:word[] edit dst:mutview<word>
  for sample factor place output in samples factors dst where sample
    output = sample *% factor
```

Both inputs are read before the condition. A zero sample skips the
output access, even when `dst` ends before `samples`. If a zero should
also skip the factor read, use `for sample place factor output` instead.
The filter can use any condition you would put in an `if`, including
`where try find key value` to bind a result for the body.

Use `for i, sample factor in samples factors` to name the absolute index.
Each reached read or write checks its own bounds. When a later item is
missing, previous writes survive. Use `set` to assign existing locals or
`place` to select elements lazily. A mode applies to the items that
follow it, so `for set x y in left right` assigns `x` then `y`.
[Paired traversal](../core/tests/integration/source_forms/logical_calls/traversal.py)

With byte storage, choose a layout for each collection. For example,
`for delta place balance in changes.u16le totals.u32be` reads each
two-byte change. A body of `if delta then balance += delta` reads and
writes the corresponding four-byte total only for nonzero changes.
The [product loop](../core/tests/integration/packages/ambient/client.vive)
uses this form with three layouts.

Use the borrowed form for a large record, an owner or a
[list of callable objects](../core/tests/integration/open_interface/README.md#call-a-list-of-workers).
By default, the loop reads the length once. Use `over` to set the
start and exclusive limit yourself. The start defaults to zero.
Both bounds are evaluated once, in order. The index is absolute and
counts elements, including when those elements are packed words.

Each read checks only the element it reaches. An early exit skips the
unchecked tail. If a later read refuses, earlier edits remain visible.
To require a whole byte window up front, open it before the loop.
In sparse storage a vacant index refuses. For records decoded from a
byte view, use the copy form because there is no typed object to borrow.

Import `std/byte_ranges.vive` to select corresponding rows from pitched
byte views. Give `ByteWindows` the row count and index. Each indented
entry supplies the child type, child name, parent, first byte, width
in bytes and signed byte pitch.

```vive
for i in ..rows
  ByteWindows rows i
    bytes src inputs start width pitch,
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
type. Likewise, `buffer.take jobs job ?` infers the element type,
`dup item source` copies a copyable referent, and
`if try case(item, Some, value)` infers the selected payload.
For a single access, you can often skip the intermediate binding.
The [image example](../core/tests/integration/packages/queue/image.vive)
reads and updates `store[0].pixels[i]` in place.
For deeper edits, such as `pages[i].items[j].count += 1`, each
owning collection lends its selected item. Other fields can keep
move-only resources. A missing inner item refuses the assignment.
The [nested sheet](../core/tests/integration/objects/storage.vive)
uses two slot stores and a buffer.

For `box:cell<Row>`, use `box.count` to read or edit the visible field
`box[0].count`. If the field has an `increment` method, call
`box.count.increment()?`. A parameter `box.count:&cell<Row>` binds that field as
`count`. Open all the fields with `..box:cell<Row>`. In
`fn reset(edit ..box:cell<Row>, count:word)`, the assignment
`box.count = count` writes the argument into the resident. Use
`box[0].len`, `box[0].capacity` or `box[0].tag` for resident fields
with those descriptor names.

When the cell holds an array or buffer, `box[start..]` lends
`box[0][start..]`. Pass `edit box[start..]` to write through that window.
A single index `box[i]` selects the cell's resident and requires `i == 0`.
For `box:cell<u8[6]>`, `let rows:bytes[] = [box]` lends all six bytes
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

```vive
record Pair repr C lo hi:word derive copy forget

private fn change(edit item(lo hi):Pair)
  lo += hi

fn caller(i:word) -> code a b:word
  let rows:Pair[2] = ..0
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
    choice(item) => return item.field
```

Each row supplies a case and a field. Commas separate the rows.
Write exceptional cases alongside the loop. The checker names missing
alternatives and rejects duplicates.

### Share a signature across procedures

Use `: Name` for the whole local signature, including the exits.
Declare type parameters on the signature or on the procedure.
For example, `signature Echo<T> x:T -> T` lets you write
`fn echo cold: Echo = x`. The procedure inherits `<T>` and keeps
its placement hint.

If `private fn echo<T>(x:T) -> payload = x` reports a missing type
for `payload`, write `-> payload:T` to name the result or `-> T`
to leave it unnamed.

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
After `imports queues`, a worker can take `..Queues` directly.
The declaring file supplies the types, modes, field selections and
argument defaults. Use `pub imports queues` to re-export the group.
For a [packed library](../core/design/packages.md#publish-source-templates),
list the exporting file under `templates`.

If a splice repeats a place already in the header, the diagnostic names
that place. Omit the extra declaration or give each splice a qualifier
when a procedure needs two sets of the same inputs.

```vive
places: word
signature Cell values:view<word> index
private fn read_at ..Cell => values[index]
fn difference ..left:Cell ..right:Cell =>
  a = read_at(..left)?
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
`if try combine(..left, total: n, code: why)`. The group supplies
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
`difference`, write `let read = fn(..right:Cell) => right.values[right.index]`.
Its own `right` hides the outer group. The enclosing `left` stays available
for capture. Here `=>` uses the default result type, `word`.
You can name both in a returned loan, such as `@left.data|right.data`.
If the body never uses an enclosing lender, pass that lender as a local input.

The [page log](../core/examples/page_log.vive) uses the same
qualified inputs in two functions. In its `edit` block, `pages(..)?`
passes those inputs and writes the two returned counts to the open
record fields `before` and `after`.

In a braced module, end each named signature or `signature:` declaration
with `;`. For example, [the bfloat16 module](../core/std/bfloat16.vive)
uses `signature Row(edit dst:mutbytes, src:bytes);` for all row conversions.
Each exported function keeps its own name and body.

An open dynamic receiver can declare its method contract inline.
The following declares the interface `Reader` and binds
`dynamic Reader = Reader`.

```vive
dynamic Reader cursor
  begin start:word -> input:u8[]
  finish
```

Both methods take `cursor:&Self` first. In an inline open contract,
the first input defaults to `&Self` unless you give it a type in
the header or a named declaration. A fresh shared reference or slice
result borrows from that input, so `input:u8[]` means `input:u8[]@cursor`.
This holds even with type aliases or more borrowed inputs. A named
signature such as `..Session` can supply the shared inputs. Write each
implementation with the complete parameter list.
[Borrowed hash queries](../core/std/hash_buckets.vive)

Method rows in both `interface` and inline `dynamic` bodies can begin
with `fn` or the method name. Use `fn` before a method named
`fn` or `type`. The receiver is the first input.

If many methods borrow the same receiver, write `places self:&Self`
once above the interfaces. With `places: word`, the method
`fn visit self slot value` then takes a shared receiver and two words.
Use a comma before a group with an explicit type, as in
`fn visit self, value:u32`.

Use `signature: row:&Row items:slice<Row>` when just the
headers share those types. In `places` and `signature:`, each type
ends a group of names. A comma between groups is optional. Words
such as `edit` and `take` name places in these declarations. For instance, `fn count(items) -> n:word`
can still declare a word named `row` inside its body.

With the same signature, `fn area(row(width height)) -> size:word`
opens two fields of the shared row. Write `..row` to open every field.
If `row` also names an input signature, use `row(..)` to select the record.
Each opening keeps `row` available, so you can pass it to another
reader. The named input supplies the type. A general default like
`places: word` alone cannot supply it.

To share an edited input, write `signature edit: state:Counter`.
The bare `state` in `fn increment state` then means `edit state:Counter`.
An opening such as `..state` also inherits that mode. In a private
word helper, the mode still applies when a caller determines the type
of another input. Writing a type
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

In `fn reset(edit ..p:Point, x:word)`, writing `y = x` copies the
argument into `p.y`. Use `p.x` for the stored coordinate. Named parameters,
results and selected fields take precedence over a wildcard in either
order. If two wildcard inputs have an available name in common, select
the fields of one input explicitly. [Checked assignments](../core/tests/integration/source_forms/logical_calls/members.py)

Use a [place selection](#name-a-place-and-choose-its-lifetime) in a
header when the procedure works with one row of a larger collection.
If several procedures need the same selection, put it in the role.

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

If `pair` has no type-specific `advance` method, `pair.advance(n)?`
can call a function named `advance` in scope. Use the ordinary function
call if the receiver name also names a module or protocol. A storage
name such as `buffer` can act as a receiver in `buffer.advance(n)?`.
The exact instruction `buffer.init(data, n)?` keeps its meaning even
with a free `init` in scope. The function's first parameter determines how
it uses `pair`. A parameter `edit pair:Pair` requests exclusive access.
The call has the same effect and loan checks as
`advance(edit pair, n)?`. Write `pairs[i].advance(n)?` to edit one
indexed pair. The caller evaluates `i` once before `n`. A caller holding only `pair:&Pair`
cannot make that edit. If the function takes ownership of the receiver,
name the function and pass `move pair` explicitly.

Use `if try` or `if !try` to handle a method's refusal. Name any vacant
result places after the inputs. In the [inbox example](../core/tests/integration/source_forms/logical_calls/places.py),
`if !try lanes[i].inbox.receive(move msg, first)` keeps `msg` live
if the index is invalid or the inbox refuses it. On success the inbox
takes `msg` and returns its first byte in `first`. A refusal while
computing an operand still propagates to the enclosing handler.

A library can offer a shorter spelling for a qualified function.
For example, the [vector library](../core/std/owned_vector.vive)
uses `namespace vector for Vector`. If no type-specific method or
free `push` is in scope, `rows.items.push(move item)?` calls
`vector_push(edit rows.items, move item)?`. A transparent alias of
`Vector<T>` works too. If two libraries offer that method for the
same type, call the function by its full name. Importing the same
function as both `left.score` and `right.score` leaves one candidate.
A private function in another module stays private.

This also works through a packed library. If two dependencies import the
same function and only one publishes the method, the shorter spelling
is available through that dependency. Hiding it leaves the other
dependency’s full name usable. Both imports must still agree on the
function’s signature, permissions and definition.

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
private adjust open in edit-row.vive x:word -> y:word = x +% 1
```

In `edit-row.vive`, import the storage module.

```vive
pub imports row
fn advance(edit item:Row)
  with edit item as v
    v = adjust(v)?
```

The grant loads neither file. With `pub imports`, callers get both
modules’ public operations. They cannot open `Row` or call `adjust`
directly. A sibling that uses `imports` keeps the public operations of
`row.vive` out of its own exports.

[Hash map storage](../core/std/owned_map_storage.vive) uses the same
grants for its bucket, entry and lookup. Importing
[the larger module](../core/std/owned_map_core.vive) also gives
callers cursors and disjoint edits. [Access checks](../core/tests/integration/packages/scoped_imports.py)

### Declare a record layout

You can use a record or variant before its declaration. A transparent alias shares its target’s constructor and field permissions. Use `pub` to publish a type name. For example, `pub opaque record Meter read stamp:word secret:word` lets a client read the stamp on a meter it receives. It cannot create a meter, change its stamp or read its secret. A `pub sealed variant` lets a client match cases that only the defining file can construct. Use `pub opaque variant` when clients must go through your operations to inspect a case. To allow transfer to another worker, write `pub opaque mobile variant` or `pub sealed mobile variant`. The checker follows every payload in every alternative.

Declare one case per indented line. End with any permissions you want to request.

```vive
pub variant State
  Down
  Up low high:word
  derive copy forget
```

`State.len` is 2 and `State::Up` is 1. The one-line form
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
If you also have a local `limit`, choose `resize(..page .., limit: page.limit)`
or `resize(..page .., limit: limit)`.
A package that imports `Page` sees the same field names. Removing
a selection requires updating callers that use its short name.

Write `bounds(*):Span` if every field stored in `Span` should also
have a name on `Page`. The selection stops after one level and preserves
each field's access permissions. When `Span` gains a field, its name
must be free on `Page`. Use a list to keep the selection fixed.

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
record or resource line when the annotation is omitted. Here `start` and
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
type. Each label must be a field name unique within the record or resource.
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

Use `all` when every input must pass the same test and `any`
when one is enough. Here all three peers must be ready and none
can be waiting.

```vive
codes Link = Down Ready
record Peer repr C state:word waiting:word derive copy forget

fn ready(a b c:Peer) -> :word
  all [a b c].state == Link::Ready && !any [a b c].waiting
```

The test runs from left to right and stops once the answer is known.
For example, `guard all [rows width] else empty` branches to `empty`
as soon as either [row dimension](../core/std/strided_disjoint.vive) is zero.
Write at least two cells on one line. Each cell is a name, a field
or an unsigned integer literal. A field path after the brackets applies
to each cell. A final `()` calls a method on each receiver, with `?`
to propagate refusal. Compare the result with an integer literal,
a code, a named place or a field.

```vive
record Run repr C start:word stop:word derive copy forget
fn Run_size(r:Run) -> :word = r.stop - r.start
fn fits(a b:Run, needed:word) -> :word
  all [a b].size()? >= needed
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
An interval with reversed bounds is empty.

For [named integer codes](spec/SPEC.md#share-named-integer-codes), use
`tag in Event::[Start, Stop]` to select members or `columns event:u8<Event>`
to name the family once for a column of bare member names.
With `event:u8<Event>=..`, an omitted cell selects the member of `Event`
that shares its row name. A grouped row resolves each name separately.
In a match, name the family once for all labels. A bit mask uses
the assigned codes as bit positions. With `columns flags:u16<Event.mask>=0`,
a member name selects its bit and `0` supplies the empty mask.

```vive
codes Event = Start=1 Resume=2 Stop=7
fn allowed tag:word -> mask:word
  match tag as Event
    Start | Resume => maskof(Event, Resume, Stop)
    _ => 0
```

This returns 132 for either starting event. Only labels use the new
scope, so a bare name inside an arm still refers to a local.

An integer or byte-string statement match can list just the cases it handles.
When none matches, execution continues after the match. A result used there
needs a value on this path, just as it does after an `if`.

To test a single bit, write `flags & Event::Stop.mask`. Here `Stop`
has code 7, so its mask is 128. Within a selection of `Event`,
`::Stop.mask` means the same thing. Codes 0 through 63 have masks.

`maskof(Event, Resume, Stop: finished)` always sets the Resume bit.
It also sets the Stop bit if `finished` is nonzero. Conditions run once,
from left to right, even when a member repeats. In `Stop: Stop`,
the label selects the code and the condition reads a local or field
called `Stop`.

Use the same masks during expansion. With the `Event` declaration
above, `static bits := maskof(Event Resume Stop)` binds 132.
Conditions must be static too. After `static Stop := 1`,
`maskof(Event, Stop: Stop)` uses the name before the colon and
the number after it. To keep bare `Stop` elsewhere, as in
`maskof(Event Stop)`, bind `static {Stop} := 1` and use
`{Stop}` where you want the number.

Use a conditional mask when a flag comes from a narrow field.

```vive
codes Notice = Changed=12
fn observe changed:u8 -> :word
  return maskof(Notice, Changed: changed)
```

Any nonzero byte sets bit 12 of the result, giving 4096.
In `changed << 12`, the left operand fixes the shift width at eight
bits. Checked arithmetic refuses that shift. Wrapping arithmetic
shifts by four, so an input of 1 gives 16. To shift a multibit value
as a word, widen it first with `word(changed) << 12`.

### Choose a code family for one procedure

When a procedure repeatedly tests and returns the same codes, name
their family once on the first line of the body.

```vive
fn advance(event:word) -> next:word
  codes: Event
  if event == ::Start return ::Resume
  if event in ::[Resume, Stop] return ::Stop
  fail
```

With the `Event` declaration above, 1 becomes 2, and 2 or 7 becomes
7. Any other input refuses. Write `::Start` for `Event::Start` and
`::*` for the whole family. A bare `Start` can still name your local.
Use `Other::Start` to select a different family.

### Share code names across procedures

Put `codes:` at the left margin to choose the families for later procedures in the same file.
Separate the families with spaces or commas.
Here both families have a member named `Unknown`.

```vive
codes Event
  Unknown Start Stop
end
codes Outcome
  Unknown Accepted Rejected
end
codes: Event Outcome

fn handle(event:word) -> reply:word
  if event == ::Start return ::Accepted
  if event == ::Stop return ::Rejected
  return Outcome::Unknown

fn known(event:word) -> ok:word = event in Event::[Start, Stop]
```

A short name must belong to exactly one selected family. Write
`Outcome::Unknown` even if both unknown values happen to be zero.
Name the family on a `::[...]` set or `::*` wildcard when several are in scope.
A procedure can replace the file selection with its own `codes:` line.
Write `codes: * Event Outcome` to use unique members such as `Start`
without `::`. This opens just the named families.
A single `*` opens all the families that follow it. Write
`codes: Fault * Event Outcome` to use `::` for `Fault` and bare
members from `Event` and `Outcome`.
The selection stays in this file when other modules import it.

Append `::*` to a family when you want to use its members as bare values.

```vive
fn handle(event:word) -> reply:word
  codes: Event::* Outcome
  if event == Start return ::Accepted
  if event == Stop return ::Rejected
  return Outcome::Unknown

fn active(event:word) -> result:word
  codes: Event::*
  return event in [Start, Stop]
```

In this procedure, `Start` means `Event::Start`. In a `match event` arm,
`Start | Stop | 9 => active = 1` uses the same member names.
Adding a member to
`Event` leaves existing fields, parameter names and calls alone.
A local in scope takes precedence. If a later declaration could change
an earlier read, or two open families supply the same name, qualify
that read. Qualify a member before a dot, as in `Event::Stop.mask`
or `Event::Stop.bits[0]`. This keeps `row.bits` a field of `row`
even if someone adds a code named `row`.

Each name in `[Start, Stop]` uses the same lookup as a comparison with
that name. You can mix members of several opened families and integer
literals. If a local shadows `Start`, write `Event::Start` to select
the constant, or use `Event::[Start, Stop]` to select the whole list
from `Event`.

Write `event in [Start Stop]` to group plain names on one line.
Numbers work too. For example, `x in [-128 0 127]` compares an `i8`
against three values. Negative members require a signed subject.
A call such as `next(edit cursor)? in [-1 1]` runs once and compares
its result at the declared integer width.

The family prefix applies to every name in `event in Event::[Start Stop]`.
Use commas if you qualify individual values, as in
`event in [Start, Event::Stop]`.

### Share column types across tables

An explicit code can use a nonnegative built-in scalar member.
For example, `codes Edge = Prefix=u8.max Next Last=word.max` assigns
255, 256 and the largest unsigned word. A member assignment can have
spaces around `=`, as in `Prefix = u8.max`.

Write `codes Mode =` to put member names on indented rows. For a
catalog with metadata, put `columns` after its C and lookup options.
Both forms end at dedent or at the end of the file. They work with
`static codes` too. A member named `end` or `columns` occupies an
ordinary indented row. The block form with a separate `columns`
line uses a closing `end`.

Put shared types on a `columns:` line. You can write
`columns: start stop:u16` to give both names the same type.
Each table lists its own columns, in order, and can set a default
for any of them. In `columns start low high:u32`, `start` keeps
its declared type. The new names `low` and `high` share `u32`.
Use `word` or `u64` for a full-width unsigned column. For example,
`flags:word<Mode.mask>` can store bit 63 for a member numbered 63.

```vive
codes Mode =
  Fast Slow
columns: mode:u8<Mode> cost:u16
codes IOAction c lookup io_action columns mode=Fast cost
  (Poll Check) 4
  Scan mode: Slow 12
codes Timer columns cost mode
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

Use a named row to read one of its columns. For example,
`IOAction::Scan.cost` reads 12. Within `codes: IOAction`, write
`::Scan.cost`. Opening the members with `codes: IOAction::*` also
allows `Scan.cost`. For a computed row, write `IOAction.cost[index]`.
The index is evaluated once. A local place called `IOAction` takes
precedence. The qualified member `IOAction::Scan.cost` always reads
the declared cost. To index a local place called `IOAction_cost`, write
`IOAction_cost[IOAction::Scan]`.

`Poll` and `Check` take the default mode and have distinct row
numbers 0 and 1. `Scan` overrides `mode` in its declared position.
You can also write `Scan Slow 12` to supply both columns in order.
After the last required column, a positional row may end or give
remaining overrides as `name: value` in declaration order.
`io_action("Check")` returns 1. The `c` option exports every row
through `VIVE_CODES_IO_ACTION`. To choose another macro name, write
it after `c`. See [how to use the same rows in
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
Read a byte column directly with `Task.label[i].len` or
`Task::Finish.label[0]`. The latter yields 100, the byte for `d`.
`Task.label[i][1..]` borrows the suffix after the first byte.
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

Use a plain list of codes if you only need the member spellings.
`nameof(Task i)` reads the name at index `i`.

If each ordinal has a computed value, write the procedure for one
ordinal and put `tabulate Task.len` before its first instruction.
The [point example](../core/design/packages.md#tabulate-an-indexed-value)
returns a record and generates its lookup table at build time.

### Derive a catalog

Choose members by their attributes at compile time. This example uses
the `IOAction` and `Mode` tables above.

```vive
static codes Quick =
  static for action in IOAction
    static if IOAction::{action}.mode == Mode::Fast
      action
```

`Quick` contains `Poll` and `Check`. If you change `Scan` to `Fast`,
the compiler includes it too. Numbering starts at zero in the new
family. To keep the original numbers, bind
`static let wire = IOAction::{action}` and write `action=wire`.

Use `static else` at the same indentation to emit a different row.
The choice introduces no runtime branch or storage.

To reuse a row pattern, invoke a fragment with `expand` and indent
its inputs underneath. The fragment receives the rows at its `..body`
splice after the enclosing selector binds its names. [Generate rows with a shared prefix and suffix](../core/design/packages.md#derive-a-lookup-from-several-code-families)

### Use local names for related types

When several types in a file share a prefix, list the suffixes once.
Use each shorter name in a signature, record field or constructor.

```vive
types Lane: Packet Header

record LanePacket payload:word derive copy forget
record LaneHeader packet:Packet derive copy forget

fn wrap(x:word) -> result:Header
  packet := Packet(x)
  return Header(packet)
```

A caller of `wrap` receives a `LaneHeader` containing a `LanePacket`.
The short names belong to the file that declares them. Another file can
choose its own `Packet`. To choose a name independently of the prefix,
write `private type Row = LanePacket`. A binding covers the whole file,
including declarations above it. [Run the two-module example](../core/tests/integration/source_forms/logical_calls/declarations.py).

You can also write `types Lane: *`. Each short name selects the
corresponding visible type, so `Packet` in the example above still
refers to `LanePacket`. A declared `Packet` or a generic parameter
named `Packet` has priority. If two families provide a `Packet`,
choose one with `types Lane: Packet` or use the full name.

The same prefix selects code families in a logical body and in
declaration templates that follow the selection. With
`codes LanePhase = Queued=4 Done=9` and `types Lane: *`,
write `Phase::Done`, `match value as Phase` or `codes: Phase::*`.
A later `static codes` block can use `Phase.len` and `Phase::Done`.
A type such as `u8[Phase.len]` reserves one byte per member.
If two opened prefixes supply `Phase`, use `LanePhase` or select
`types Lane: Phase` explicitly. [Package example](../core/tests/integration/packages/scoped_imports.py)

### Declare types under one public prefix

Write `namespace types Sensor` before the first declaration in a family.
It opens `types Sensor: *` and publishes the following types and code
families under `Sensor`.

```vive
namespace types Sensor
codes Field c columns width:u8
  reading 4
  flags 1
record Sample repr C ..Field:word derive copy forget
fn sensor_sample(x:word) -> :Sample
  Sample(x, Field::flags.width)
```

`Sample` contains the fields `reading` and `flags` from `Field`. A caller
imports `SensorSample` and `SensorField`. A second provider can use the
same short names under its own prefix. The generated C header gives
the caller `vv_obj_SensorSample` and `VIVE_CODES_SENSOR_FIELD`. [Source and packed providers](../core/tests/integration/packages/scoped_imports.py)

### Select calls from a procedure family

List the short names you use in this file. Each name selects one
visible procedure through its full prefix and suffix.

```vive
calls lane: advance
fn lane_advance(x:word) -> n:word = x +% 1
fn next(x:word) -> n:word = advance(x)?
```

`advance(x)?` calls `lane_advance(x)?`. A caller importing this file
uses `lane_advance` or selects its own short name. The selected
procedure can also come from an import. Add suffixes on the same
line, as in `calls lane: advance observe`. Every explicit selection
must resolve, even one you have yet to use. If a dependency removes
`lane_observe` or introduces its own `observe`, a cached build
reports the conflict just as a fresh build would.

`calls lane: *` lets a short call name select a visible procedure
in the `lane_` family. For example, `advance(x)?` selects `lane_advance`
when the current scope has no `advance`. Existing bindings, parameters
and primitive operations take priority. If two opened families supply
`advance`, choose one with `calls lane: advance` or call `lane_advance`.

To split a namespace across files, put `pub imports steps` in
`lane.vive`. A file with `imports lane` and `namespace lane` can
then call `advance(x)?` when `steps.vive` declares `lane_advance`.
With ordinary `imports steps`, callers through `lane.vive` can still use
the full name `lane_advance`. Private declarations stay private.

Groups also accept relative paths, as in `pub imports detail/steps shapes`.
The `.vive` suffix is optional on each file. The standalone
[job scan](../core/examples/collect_once.vive) uses `imports std/bitmap`.

For a named Surface module, use an alias to select its public procedures
and value functions. If two modules publish `value`, import one with
`import alpha as left` and the other with `import beta as right`. Call
`left.value(x)?` or `right.value(x)?` from a line-based body.
[Example with both calls](../core/tests/integration/typed_modules/check.py)

You can publish families and fragments the same way. A local or directly
imported template takes precedence. If two public paths lead to the same
definition, you can use it once by name. If they lead to different definitions
with the same name, import the one you want directly. The template expands
in the caller's scope.

### Visit and copy record fields

Inside a procedure, `static for field in Cursor` expands its body once
for each declared field. Use `(field, index)` for the zero-based position.
Each copy is checked against the actual field type.

For numbered names, `static for i in ..4` binds `i` to 0, 1, 2 and
3. Write `w{i}` to select `w0` through `w3` in order. Use `1..4`
to start at `w1`. The upper bound is always exclusive. A code or property
can supply either bound, as in `Span::First..Span::Last` or `1..Color.len`.
Put calculations in parentheses, as in `static for j in ..(width / 2)`.
For the next word in a ring, use `w{(i + 1) % 4}`.
Without a name, `{(4 * i)}`
supplies a constant byte offset. Start the calculation with `{(` and
use literals, static bindings or a selected code family’s length.
The [SHA-2 schedule](../core/std/sha2_rounds.vive)
uses this pattern to name the earlier words for each round.
Use a parenthesized argument list for calls that contain a computation,
as in `read_word(src, {(4 * i)})?`.

To step back in a ring, write `w{(i - 1 + 4) % 4}`. The temporary
value of `i - 1` may be negative. A final negative value such as
`{(0 - 1)}` is an error.

#### Share rows in static loops

A declaration family can accept rows and generate one procedure per row.
Here `step_left(10)` returns 12 and `step_right(10)` returns 15.

```vive
family Steps(rows)
  static for side delta in rows
    fn step_{side}(n:word) -> result:word = n + delta
instantiate Steps([(left, 2), (right, 5)])
```

Pass a visible table name to use the same rows at several instances.

A row can pair a comparison with an arithmetic operation. Write the
operator on its own in the table. Use its name between operands or
before `=` in a numeric update. Braces mark the comparison here.

```vive
static table Rules
  > +% 1
  == *% 2

fn score n:word -> points:word
  points = 5
  static for {test} update amount in Rules
    if n {test} 4
      points update= amount
  return points
```

`score(3)` returns 5, `score(4)` returns 10 and `score(5)` returns 6.
Write `points update= amount` without a comma. A comma starts another
destination, where an operator cannot serve as a place name.

Give a common choice a trailing default. Here `step_one` adds 1.
The loop supplies its own amounts and skips the zero row.

```vive
family Step(name, amount=1)
  fn step_{name}(n:word) -> result:word = n + amount

instantiate Step(one)
static for name amount in [small 1, same 0, large 2]
  static if amount
    instantiate Step(name, amount)
```

Defaults can use earlier parameters. The [slot pool](../core/std/linked-list.md#reuse-stable-row-ids)
uses `Fresh=(Entry(..0))` so most callers can omit the initializer.
If a field needs a constructor, pass an expression such as `(new_row()?)`.
Each use of `Fresh` in the generated code evaluates that expression.

Statement fragments also accept trailing text defaults. A default can
use earlier parameters. For a captured parameter such as `n:expr`,
it uses the value saved when the fragment started.

Import [`std/catalog_rows.vive`](../core/std/catalog_rows.vive) to use
`Cases` inside a procedure. With one column, give its name and the
value to match. With several columns, name the key last.

```vive
Cases [8 16 32] bits width
  bytes = bits / 8

Cases [1 7, 3 7] (weight, tag) code tag
  total += weight
```

For `code == 7` the second example adds both weights. Each row tests
the current operands, including changes made by a preceding row.

You can also use `static else` and `static let` in the loop or at the
declaration margin inside a family. Bindings and arithmetic mode changes
inside an arm end at its dedent. Every declaration loop restores the
incoming arithmetic mode. If later declarations relied on a directive
inside a literal loop, write the directive again after the loop.

Put the position before a comma to number the values in a table.
For `static for lane, field in [lo, hi]`, the first body uses `lane`
0 with `field` set to `lo`, and the second uses 1 with `hi`.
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
static table Utf8Splits
  split 0, rsplit 1
```

In `static for name backward in Utf8Splits`, the first copy binds
`name` to `split` and `backward` to `0`. The next binds them to
`rsplit` and `1`. The table can come from an imported module.
The names in its cells resolve where the loop uses them. Put each
row on its own line or separate rows with commas.
For a cell named `value`, an enclosing `static value := 3` supplies 3
whether you visit the table in a block or use it for call arguments.
If a fragment takes `value` as a parameter, the same cell uses
the argument supplied to that invocation. A cell such as `item.x`
can read a field of a record passed as `item`. Use `Span::Last.stop`
as a cell or template argument to read the `stop` column of `Last`.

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

```vive
import std/byte_layouts.vive

fn read_wide(data:bytes, width:word) -> value:word
  static for cell n _ in LECells
    static if n > 1
      if width == n return data.cell[0]
  fail
```

`static if` selects its body when the constant expression is nonzero.
For the zero case, follow that body with `static else` at the same
indentation as `static if`. A plain `else` still pairs with a run-time
`if` in the selected statements.
You can also write `static let wide = n > 1` followed by `static if wide`.
The ordinary `if` above selects the read at run time.

Write `static name := expression` or `static let name = expression`
to calculate a word during expansion. Both forms work in a procedure,
a declaration template, a generated table or an assembly fragment.
Use the result in names, loop limits and expressions.
A quoted initializer names a byte literal without opening a loan.
For example, after `static marker := "A\0é"`, `marker.len` is 4.
Each use acts as if you wrote the literal there. Use `static n := marker.len`
to make the byte count available as a static loop bound. For a visible
code family, `static n := Color.len` counts members in declaration order.

```vive
fn dot_pairs x0 x1 x2 x3:word -> :word
  sum = 0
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
example, to request wrapping addition explicitly.

When several variants share an algorithm, choose its parameters first.
The [row conversions](../core/std/float16_rows_api.vive) bind
`static let read = if mode & 2 then 16 else 32` once for each policy.
The row and cell procedures both use that width. A wrapper with a known
policy uses `static let id = mode` to call `float16_cells_{id}` directly.
Only callers with a runtime policy expand a choice among the procedures.
This saves checking a copy of every alternative for every policy.
An ordinary `if` still requires both branches to be well-typed.

In `static for name in Opcode`, use
`static if Opcode::{name}.kind == Op::Copy` to select rows by an
unsigned column. A `static let` can also read a qualified member,
its `.mask` or its unsigned columns. The compiler resolves these
names before evaluating the expression. To use the spelling of a
member in a template, write `static let op = nameof(Op, tag)`. If
the tag belongs to `Op::Copy`, then `{op}` expands to `Copy`.
A number bound to `len` leaves the property in `Opcode.len` unchanged.

Test several values with `static if tag in Op::[Copy Add]`. The same
condition accepts a whole family (`tag in Op::*`), a literal set or an
interval (`tag in 1..=4`).

Both `static let` and `static if` can use the integer-valued properties
of built-in numeric types. Inside `static for F in [f32, f64]`,
`static let integral = F.exponent_bias + F.fraction_bits` computes the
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

#### Use the field visitors

For the common cases, select `std = { modules = ["record_fields"] }` in
your package dependencies or import [record_fields.vive](../core/std/record_fields.vive)
by file. Given `emit(name:bytes, value:word)` and the `Cursor` above,
these statements report all fields, choose two external labels and
update just two fields of another cursor.

```vive
expand VisitFields emit cursor Cursor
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
  if !bitmap_exchange(edit hits, i, 1)? then total += job.cost
```

The mark precedes the checked addition. If the total overflows,
the mark stays set. The example's `! total` returns the last
representable total to a Vive caller. Run it from the repository root.

<!-- vive:run -->
```sh
cd core
lake exe vive run examples/collect_once.vive demo
```

```json
{"status":"ok","result":42}
```

To name a comparison or select a subset of fields, instantiate a
function at module scope.

```vive
instantiate EqualFields same_cursor Cursor Cursor
```

Call `same_cursor(&a, &b)?` to compare each field until the first
difference. For just two fields, use the list form
`instantiate EqualFields(same_cursor, Cursor, [start, count])`.
Each selected field must support `!=`.
Integer arrays and slices compare by length and contents. Comparing
two inline array fields borrows their storage and skips record padding.
See the [signed samples and byte flags](../core/tests/integration/packages/record-client.vive).

Use `==` or `!=` on two byte ranges, including quoted byte literals.
For example, `guard data[..4] == "RIFF"` checks a four-byte prefix.
It refuses if the window is too short or any byte differs.
To measure a literal or take its suffix, count decoded bytes.
`"é.\0".len` is 4, and `"é.\0"[2..]` selects the dot and the zero byte.
Pass that range directly to a reader with `read("é.\0"[2..])?`.

You can also compare typed integer windows. For example,
use one function for different element widths.

```vive
fn same<T>(left right:view<T>) -> matches:word = left == right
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

```vive
record Selection<T> indices:buffer<word> rows:slots<T>

fn select_rows<T>(mask limit:word) -> result:Selection<T>
  let ..result
  expand Acquire buffer.init indices limit
  expand Acquire slots.init rows limit
  expand EachBit i mask
    buffer.put indices i ?
  pack result ..
```

Select `std = { modules = ["acquire", "bit_indices"] }` or import
[acquire.vive](../core/std/acquire.vive) and
[bit_indices.vive](../core/std/bit_indices.vive). `Acquire` calls the
named initializer, then installs `on fail drop` for its destination.
If a later operation refuses, the handlers release the owners in
reverse order. Transfer them at the end of the scope so they remain
available to those handlers.

Use `EachBit` to visit set bits from lowest to highest. The fragment
starts with a private word, even if the mask is a byte. An input like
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

To transfer a pin on success, write `using on fail pin := claim(page)?`.
This installs `on fail drop(pin)` after the claim succeeds. A later `?`
that reaches this handler releases the pin. On success, move it into
the result or consume it in the block. Use `using on fail pin` to
mark a place that already holds the pin.

A successful call can return a nonzero diagnostic. For an editable
word `issue`, write `issue = read_status(input)?` followed by
`guard !issue`. The handlers run if the call refuses or returns a
nonzero code. With `if issue then fail` the nonzero case exits the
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
`tags, values := byte_views_mut<u32,word>(edit data, n, offset, m)?`.
This lends `n` tags starting at byte zero and `m` values starting at
byte `offset`. To keep both parts as bytes, use
`left, right := byte_split_mut(edit data, offset)?`. You can split either
part again. [Bounds, alignment and gaps](../core/tests/integration/object_views/README.md#borrow-two-writable-regions)

If a private owner holds native storage, declare an
[`extern region`](../core/design/packages.md#borrow-a-native-allocation)
in its module. Callers borrow `mutbytes` from the owner and can use
`byte_view_mut<T>` to edit the rows in place. For read-only storage,
borrow `slice<T>` through a reference to the owner. Its extent counts
rows, so `slice<u8>` reads bytes and `slice<bytes>` reads byte descriptors.

To construct directly in vacant storage, declare
`extern region fill(address:word, seed:&Seed) -> dispose:word = initialize via make`.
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
Keep each integer together. Counts can use hexadecimal or digit separators,
as in `u8[0x10]` or `u8[1_024]`.
`&u8[4]` borrows one complete row. A return type such as `u8[]@row`
names the input that keeps the slice alive. Use the same notation in
calls. For example, `sizeof<u8[4]>()` returns 4, and
`keep<u8[4]>(row)?` passes a four-byte row to a generic procedure.
With a receiver, `row.first<u8[4],word>(n)?` supplies the same
arguments as `first<u8[4],word>(row,n)?`.
In aliases and fields, counts can use parentheses and members of an
imported code family. Write `type Row = u8[(Width.len + 1) * 2]` or,
in a braced module, `pub type Row = u8[(Width.len + 1) * 2];`.
Use `sizeof<Row>()` in a call.

For a borrowed host schema, write `host Group rows:Row[]` or indent the
typed fields below `host Group`. In a braced module, use
`pub host Group { rows:Row[]; }`. Each `group.rows[i]` borrows a `Row`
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
into scope. Use `static bytes palette as colors` to choose a local name.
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

Both bounds in `samples[first, count]` count fields. With this layout,
`samples[1, 2]` spans six bytes starting at byte three. The
[`sourceFramed` check](../core/tests/integration/source_forms/logical_calls/windows.py)
tracks both element bounds and the checked conversion to bytes, even when a
later argument changes a bound.

Give a byte sequence a named layout when the same storage has several
interpretations. Put the declaration in a module shared by its readers
and writers.

```vive
# wire.vive
packed Packet words:u32le halves:u16be marker:u16be[3]
```

```vive
# update.vive
import wire.vive
fn update(edit data:mutbytes<Packet>, payload:word)
  data.words[0] = payload
  data.marker ^= 0x0101
```

`data.words[i]` reads or writes the four bytes starting at byte `4 * i`.
`data.marker` selects the two bytes starting at byte 3, so its high
byte shares storage with the last byte of `data.words[0]`. Given four
bytes and a fitting payload, `update` writes the payload and then refuses
at the marker. Each access checks the complete field in order.

Use `src:bytes<Packet>` for a reader. `src.len` counts bytes and
`src.words.len` counts complete words. A caller with a raw byte view
can pass `src.Packet` or `edit dst.Packet` to a typed procedure. A
single field can be selected directly as `src.Packet.marker`. The
usual shared and exclusive loans apply to the backing sequence.

The order of a window and a field matters. `src[4,12].words` opens
12 bytes at byte 4 and interprets them as three words.
`src.words[4,12]` opens 12 words starting at word 4.
Both forms can be passed or returned directly. Continue with
`src[4,12].words[1,2]` to select the last two words of the first window.

In `inspect(src[4,12].words[i,n], tick(edit i)?)?`, the first window
must fit before `tick` runs. Vive reads `i` and `n` and checks their
conversion to bytes before `tick`. The call checks whether that saved
interval fits after `tick` runs. With a word `span`, bind the range
first and pass the local directly.

Use `for i, value in src[start,size].words` to visit complete words
from index zero. The byte window opens once, before the loop. Use
`src[start,size].bytes` to visit every byte, including the tail.
[Executable example](../core/tests/integration/source_forms/logical_calls/windows.py)

For a sequence of `u8`, write `data.u32le[at]` to read four bytes at
byte offset `at` as one little-endian word. Use it on an array, a
buffer, a borrowed slice or a view. An editable array, buffer or view
also accepts `data.u32le[at] = value`. No copy of the sequence is needed.
If `value` is a `u32`, write it directly. The store can also use a
fresh result such as `data[at] = encode(pixel)?`. Arithmetic keeps its
original width, and a value too large for the field still refuses.

If your index counts whole cells, import
[byte_layouts.vive](../core/std/byte_layouts.vive) and use `data.LE32[i]`.
Cell 1 starts at byte 4. If the starting position is measured in bytes,
use `src.LE32[@pos + stride]`. The entire sum is a byte offset. With a
parameter `row:LE32`, write `row[pos]` for a cell or `row[@pos]` for a
byte offset. On `01 02 03 04 05`, `row[@1]` reads `0x05040302`.
`row[1]` and `row[@2]` both refuse because fewer than four bytes remain.
The extent check also applies inside a wrapping function.

You can name a layout for the values your program works with.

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

An indexed row can hold a fixed byte array, as in
`rows[i].data.Samples[j] += delta`. Vive evaluates each coordinate
once and reads the old cell before evaluating `delta`. A simple
read selects the array before evaluating `j`. If computing `j`
could replace the array, Vive may have to save it. Compute the index
first if you want to read the updated array.

If `next` edits only a separate scalar cursor, you can write
`rows[i].data.Samples[next(edit cursor)?]` without copying the
array. This also works for typed elements in nested storage, as in
`rows[i][next(edit cursor)?]` where each row owns a buffer.

Use `f32le`, `f32be`, `f64le` or `f64be` for encoded floating-point
fields. For example, `dst.f32le[j] = src.f32be[i]` swaps byte order
while preserving signed zero and every NaN payload. To work with
the encoding directly, use `f32.from_bits(raw)` and `sample.bits`.

Write `f32.inf`, `-f32.inf` or `f32.nan` for a typed infinity or quiet
NaN. The same names work on `f64` and transparent aliases. Use
`f32.nan.bits` to get its exact encoding or `f32.from_bits(raw)` to
choose a different payload.

For integers, choose `u8(x)` to check that the value fits or
`u8.from_bits(x)` to keep the low eight bits. A signed value's
`.bits` extends the sign to a full word. `word.from_bits(x)`
keeps all 64 bits. In a family, `T.bit_width` and `T.is_signed`
let one algorithm handle different integer representations. See
[bit conversions](spec/SPEC.md#floating-values-in-logical-frames).

A signed integer in a condition tests whether its value differs from zero.
In `if enabled && advance_step(edit step)?`, a negative `enabled` runs
the call once and zero skips it. Write `!enabled` to test for zero.
[Integer conditions](../core/tests/integration/integers/kernels.vive)

### Choose arithmetic defaults

To set both the type of unannotated places and the arithmetic mode, write
`defaults word wrapping`. This is equivalent to `places: word` followed by
`arithmetic wrapping`. For example, `previous(0)` returns the maximum word.

```vive
defaults word wrapping
fn previous n => n - 1
```

A family can define the place types and signatures shared by several files.
Use `defaults ..Counters word wrapping` to instantiate `Counters` with the
argument `word` and select wrapping arithmetic for subsequent declarations.
If `family Counters T` begins with `defaults T wrapping`, write
`defaults ..Counters word` for the same effect. An explicit mode overrides
the family's choice for the caller. Use `instantiate Counters word` to
keep the caller's current arithmetic mode. Procedures inside `Counters`
use the mode where they were defined.
[Example with checked and wrapping subtraction](../core/tests/integration/source_forms/logical_calls/families.py)

### Use the caller’s floating-point environment

For a module of native floating formulas, add `ambient` to the word
arithmetic policy. For example, the quotient in `duration` rounds
according to the calling thread's floating-point controls.

```vive
arithmetic wrapping ambient
fn duration cycles rate:f64 -> :f64 = cycles / rate
fn average [checked] x y:f64 -> :f64 = (x + y) / 2
```

The `[checked]` pin gives `average` ordinary floating operations and
checked word arithmetic. A `[checked ambient]` pin keeps the word checks
and selects native floating operators. For a single region of a formula,
use `with ambient` and indent the statements it covers. Grant native
authority to the file that emits the operators.
[Package example](../core/design/packages.md#use-the-callers-floating-point-rounding-mode)

When a C provider sets the rounding mode for a synchronous callback,
declare it with `extern c noescape ambient … via handler`. The callback
and its callees must preserve that mode. Vive checks the implementation
selected for each generic call. A strict caller gets its own controls
back when the provider returns, even if the callback refuses.
[Callback and rounding example](../core/tests/integration/foreign_callback/rounding.vive)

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

For unsigned inputs, `min` and `max` yield a word by default. A typed
destination can receive the selected value when it admits both input
ranges. For instance, a loop with `best:u32` and `key:u16` can update
`best = max(best key)`. An inner sum keeps its own arithmetic domain.
For a `u8` field, `set level(value: min(x y))?` checks the **selected**
word. It can succeed even when only one operand fits.

In an ambient scope, `max(a,b)` selects the second floating value when
`a < b`. For `min(a,b)`, the test is `b < a`. Both preserve the first
operand's bits on a tie or unordered comparison. For example, `min(-0.0,0.0)`
yields negative zero. If either operand is NaN, the result is the first
operand, including its sign and payload. The comparison observes the native
floating environment and requires the module's ambient grant.

### Widen a value and keep the original arithmetic

A declared integer destination can accept a narrower integer when
every value of its type fits. Here both the comparison and the assignment
widen `floor` to `i16`. Neither can refuse.

```vive
fn raise_floor(floor:i8, score:i16) -> result:i16
  result = score
  if floor > score
    result = floor
```

Two typed operands can also share an integer domain for arithmetic
and bitwise operations. In `(raw + 1) + base`, if `raw` is a `u8`
and `base` an `i16`, the inner addition still refuses at 255.
Its result then widens to `i16` for the outer addition. A literal,
a shift count or a wider assignment target leaves the operand’s
domain unchanged. A call with a literal argument still supplies its
result type. For `v:u8` equal to 255, `1 +% v` yields 0 and `word(1) +% v`
yields 256. For equal bounds with different representations,
arithmetic keeps the left operand’s type. Wrapping and bitwise
operations still require an unrestricted result.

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
`i64`. A negative integer literal also makes a comparison such as
`-1 < 0` signed. For an all-ones word mask, use `word.max`.

Vive evaluates inputs in order. In `digits(state, word(x))`, the
conversion cannot change `state`. In `digits(state, word(Tick(edit state)))`,
the first input keeps its original value because `Tick` can change it.
If a visible procedure uses a type’s name, the procedure takes precedence
in a call. Both logical `fn` and physical `proc` expressions support
`word(x)` and `Word(x)`. Use the unbound spelling for the conversion.

You can widen both the arguments and the result of a call.

```vive
places: word
record Quote repr C base:u16 fee:u8 fallback derive copy forget

private fn total(base fee:u16) -> due:u16 = base + fee

fn receipt(q:Quote) -> amount
  amount = q.fallback
  on fail
    return amount
  amount = total(..q)?
```

`..q` selects `base` and `fee` by name. The fee widens to `u16`.
The sum is still checked at 16 bits. On success it widens to a
`word`. On overflow, `amount` still holds the fallback.

In `if try total(q.base, q.fee, due)`, the fee also widens to `u16`.
A frame call reads a named input after evaluating its computed operands.
If one of them edits `q.fee`, `total` receives the updated fee. The
output `due` uses the declared type `u16`.

When `enabled(x)` returns a boolean on success, write
`let count:word = enabled(x)?` to receive zero or one. Aliases of
either type work the same way.

### Compute with a type's bit layout

Use a type’s properties to write a single operation for both float formats.

```vive
static for read F in [exponent32 f32, exponent64 f64]
  fn read(x:F) -> e:word
    return x.bits[F.fraction_bits,F.exponent_bits]
```

This extracts the encoded exponent. For a normal finite value, subtract
`F.exponent_bias` in a signed domain to get the power of two.
`F.bit_width` counts the stored bits. `F.bit_mask` selects all of
them and `F.msb_mask` selects the top bit. These properties also work
on integer types. For a signed endpoint, `i8.min.bits` gives the
sign-extended word and `i8.min.bits & i8.bit_mask` gives 128.
Each copy of the loop body uses the literals for its own format.

Use `flags & ~mask` to clear the bits selected by `mask`.
The complement keeps the operand’s width. With a `u8` called `b`,
`word(~b)` flips eight bits and then widens. `~word(b)` flips all
64 bits. With a signed integer, `~x` equals `-1 - x`.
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
word. Use a constant width from 0 through 64.
You can read the bits of a numeric limit directly.
For example, `i64.min.bits` is `0x8000000000000000`.
[Bit positions and shift checks](spec/SPEC.md#select-bits-of-a-scalar)

Select a range first when the **whole record** must fit.

```vive
fn increment(edit data:buffer<u8>, start:word)
  data[start,12].u16be[2] += 1
```

This checks all 12 bytes before reading the two-byte field at offset 2.
It leaves the record unchanged on a short input or a value above 65,535.
A direct store such as `data.u32le[0] = data.u32le[4]` reads its value
before taking an exclusive loan for the write.

For consecutive fields, use `read data[at] u16be(a, b)` or
`write data[at] u16be(a, b)`. If the second field is short, the first
is already committed. To visit only complete fields, use
`for value in data.u32le`. Shared storage always stays read-only.

### Forward template arguments

Use `..` where several arguments already have their parameter names.
Here `expand Add(result, .., 1)` expands to `expand Add(result, x, y, 1)`.
The declaration loop supplies `name` and `T` to `instantiate Sum ..`.

```vive
places: word
fragment Add(dst, x, y, extra)
  dst = x + y + extra

family Sum(name, T)
  fn name(x y:T) =>
    expand Add(result, .., 1)
    return result

static for name T in [(add_offset, word)]
  instantiate Sum ..
```

Forwarding uses the formal’s spelling. In a fragment that declares
`local {value}`, a forwarded `{value}` names the private place.
A forwarded `value` reads the caller’s plain `value`.
[Binding rules](spec/SPEC.md#expand-declarations-at-compile-time)

### Pass a mixed input list through a template

Parentheses keep the comma between `base:word` and `delta:u8` inside
one argument. The indented addition completes the declaration opened
by `Named`. The fragment passes two values to that procedure.

```vive
places: word
family Named name inputs
  fn name inputs =>

instantiate Named offset (base:word, delta:u8)
  base + word(delta)

fragment Apply worker inputs
  return worker inputs?

fn shifted base =>
  expand Apply offset (base, u8(7))
```

### Capture a value in a fragment

To have a fragment guard an expression, leave the parameter unmarked
and put the expression in parentheses. For example, `expand Set dst
(next(edit counter)?)` evaluates the call each time the body reaches a
use of the parameter. If the body skips every use, the counter is unchanged.

Mark a parameter with `:expr` to evaluate its argument once. Each
invocation gets a private place for the value. In `Head`, `using`
holds the supplied owner until the caller leaves the scope.

```vive
fragment Head(dst, block:expr)
  using block
  dst = block[0]

fn parcel(x:word) -> item:owner
  owner.from item x ?

fn first(x:word) -> result:word
  expand Head(result, parcel(x)?)
```

To transfer an existing owner, write `expand Head(result, move item)`.
Several marked parameters initialize in argument order before the
first body statement. If an initializer refuses, the caller takes
its refusal path immediately.

Give the parameter a type when it determines how the body should
compute. For example, `value:word` widens a byte into a private
word. A type parameter lets the caller choose the width.

```vive
fragment Twice T dst value:T
  dst = value + value

fn twice_byte(x:u8) -> n:word
  expand Twice(word, n, x)
```

For `x = 255`, this returns 510. With `expand Twice(word, n, x + 1)`,
the addition in the argument uses bytes and refuses at 255. Write
`word(x) + 1` to widen before adding.

### Share an update between a record and a borrowed row

Use a [statement fragment](spec/SPEC.md#expand-declarations-at-compile-time)
when the same operations apply to places with different storage.

```vive
record Tally repr C count bytes_seen:word derive copy forget

fragment Count(row, size)
  row.count += 1
  row.bytes_seen += size

fn observe(edit total:Tally, edit rows:mutview<Tally>, i size:word)
  Count(total, size)
  Count(rows[i], size)
```

In a logical function, write `Count(total, size)` or `Count total size`
on its own row. Use `Name()` for a fragment without arguments. Omit
the trailing `?`. The inserted statements use the caller’s refusal path.
A procedure, local function or bare static binding of the same name
takes precedence. Use `expand` for shared or computed names and in
reusable templates.

In the second expansion each statement reads the current `i` and
updates one field of the borrowed row. Earlier writes survive a later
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

The same worker accepts an `array<Tally,4>`, a `buffer<Tally>` or
a `mutview<Tally>`. Arrays lend all rows and buffers lend the
initialized rows. The worker edits them in place. If a
`slots<buffer<Tally>>` holds the buffer, write
`count_rows(edit pool[index], size)?`. A vacant slot refuses before
the loop starts.

If only this module calls the worker, declare it `private fn`.
The [package compiler](../core/design/packages.md#compile-a-host-export-with-its-callees)
can then specialize a single call site for a known array length.

You can pass one view to several readers in the same call. For
example, `matching_row(rows, rows, i)?` shares `rows` with both
parameters. After evaluating the arguments, the caller opens a
full shared window for each extra reader. A returned loan keeps
the parent borrowed. If the callee takes an owner on both exits,
you can open a named window before creating the owner so the
window's refusal happens first.

For a generic `view<T>` or `mutview<T>` parameter, an array supplies
its elements by default. To work on the entire four-row array as
one object, pass `array<Tally,4>` as the type argument. The
[typed-view guide](../core/tests/integration/object_views/README.md)
shows how to project an element or field from that object.

`sizeof<T>()` and `alignof<T>()` return the inline size and alignment
in bytes without constructing a value. In a generic function, size,
alignment and the stride of a typed view can depend on `T`. Each takes
its value from the concrete type used at the call. A record with a word
and a byte, for instance, has size 16 and alignment 8.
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
precision at compile time in either mode. For `f32(7 / 2)` the integer division
yields 3 before the conversion. A transparent alias such as `type Sample = f32`
also works as `Sample(x)`. A visible procedure of the same name takes precedence.

In a logical procedure, use `sqrt(x)` for a square root. Use `fma(a, b, c)`
to round the product plus the addend once. For example,
`fn magnitude(x y:f32) -> value:f32 = sqrt(fma(x, x, y * y))` rounds
`y * y` first. Both calls follow the enclosing floating-point policy.
A visible procedure or constructor of the same name takes precedence.

A floating parameter can take a computed constant such as
`static(7 / 2)`. A generic parameter can take its precision from
another input or the declared result. Each whole or fractional decimal
literal takes the parameter’s floating precision. The compiler rounds each step and passes
the result, here 3.5, as a literal. Use `sqrt` and `fma` inside `static`
to compute constants such as `static(sqrt(2))` in either policy. See the [rounding
examples](../core/design/ieee/README.md).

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
private fn visit(edit cursor:Cursor, query:ref<Pair>)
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
When you know the endpoint, use `row[first..stop]` to exclude `stop`
or `row[first..]` to continue to the end. For example,
`for sample in data[4..].u24be` skips four bytes and visits each
complete three-byte cell. In `data.u24be[4..]`, the cut skips four cells.

Return several shared windows together. Here both borrow `src`.

```vive
fn split(src:bytes, cut:word) -> front back:bytes
  return src[..cut], src[cut..]
```

If a later return operand refuses, implicit propagation releases the
earlier loans opened by that return unless the failure exit keeps them.
An explicit `on fail` handler owns the cleanup. You can also name the
windows first and `return before, after` to reborrow them.

Use `let rows:bytes[] = [header payload[..n]]` to select among borrowed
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

Given `data:&buffer<u8>`, write `let part:view<u8> = data[first,count]`
to read a window in place. The bounds use the initialized length.
Finish using `part` before editing the buffer.

A local window can select a shared input or borrow stored bytes through
a field or a slot. To read from an owner that you need to edit later,
bind a shared reference first.

```vive
places: word
record Pool values:slots<buffer<u8>>
fn read(edit rows:Pool, input:bytes, use start id n index) -> :word
  pool := &rows
  view := if use then input[start,n] else pool.values[id][..n]
  view[index]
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
A `slice<T>` can also supply a shared `view<T>` input when `T` is a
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
each write to the window survives a later refusal or fault. Omit
`[..]` in the call to edit a checked copy of the row. Vive writes
the copy back on success or refusal and discards it on a fault.

For a single field update in a nested inline array, write
`rows[i].data[j] = value`. Vive evaluates both indices and the
right-hand side before opening the row for the write. It edits the
selected element in place, even when the row is a private record.
Earlier edits to its other fields survive. See
[`write_entry`](../core/tests/integration/objects/storage.vive).

Assigning to a scalar value parameter changes the helper's copy. The scalar bridge also snapshots each word passed to a Core provider, including repeated uses of one local. The provider can write these copies on either exit. The caller sees the declared payload through the result. The [writeback cases](tests/libraries/writeback/README.md) exercise both exits.

Use `pair:&WordPair` to lend a record for reading. The type `&T` spells `ref<T>`, including when `T` has arguments such as `PairStorage<word,word>`. Use `edit pair:WordPair` to let the callee change the record. A result `value:&word@pair` names the input that backs the returned reference. In the same [source file](../core/tests/integration/source_forms/logical_calls.vive), `bump` edits the first field. `first_field` then lends that field to `recover_owned`, which copies the word before dropping the references and the record.

To copy a shared scalar, give the destination its value type.
For `src:&i16`, write `let value:i16 = src` or return the value directly
with `fn read(src:&i16): i16 = src`. The reference stays live.
An ordinary input can lend its value to that helper.
For example, `fn copy(n:i16): i16 = read(&n)?` keeps `n` read-only.
An integer local, result or read-only argument can also receive a wider
value. For example, `fn widen(src:&i16): i32 = src` preserves the sign.
To narrow a value, write `fn narrow(src:&u16): u8 = u8(src)?`.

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
cd core
.lake/build/bin/nativeC reference tests/integration/source_forms/logical_calls.vive recover_owned 3
```

```json
{"status":"ok","result":71}
```

With input 3, `bump` increments the field to 4. Its guard `pair.a < 4` fails, so `on fail return 7` returns marker 7. The caller sees the edited field and combines it with the marker as `(4 << 4) | 7`. The [loan rules](spec/SPEC.md#vc-005) describe how long a field reference can live. The [cleanup example](spec/SPEC.md#framed-refusal-cleanup) follows a refusal through several handlers.

### Edit an optional boxed child

Use `cell<T>` when moving the owner must leave its item at the same address.
Index zero names the item. For example, a recursive tree can store a child
only on branches that have one.

```vive
opaque variant Branch = End | Next child:cell<Node>
opaque record Node visits:word child:Branch

private fn visit(edit node:Node)
  node.visits += 1
  visit_child(edit node.child)?

private fn visit_child(edit child:Branch)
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

```vive
variant Payload = Empty | Data items:buffer<u8>
record Frame body:Payload

fn patch(edit frame:Frame, at:word, value:u8)
  with edit frame.body as Data(items)?
    items[at] = value

fn length(frame:ref<Frame>) -> n:word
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

```vive
fragment OpenBuffer(name, elem, capacity)
  let name:buffer<elem>
  buffer.init name capacity ?
  on fail drop(name)

record Frame samples:buffer<u8> offsets:buffer<word>

fn make_frame(count rows:word) -> frame:Frame
  expand OpenBuffer(samples, u8, count)
  expand OpenBuffer(offsets, word, rows)
  pack frame samples offsets
```

If opening `offsets` refuses, the first handler drops `samples`.
On success, `pack` moves both buffers into `frame`. Each iteration
of a `static for` has its own scope, so a handler installed there
ends before the next iteration.

A fragment can put the caller’s statements between setup and
cleanup. Mark that position with `..body` on its own line.
The [slot helper](../core/std/acquire.vive) does this so other
operations can use the store while an item is away.

```vive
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

Use `local ..` to keep simple bindings private. List the places a
caller can read or write as parameters. Each expansion gets fresh
scratch names, even inside another expansion.

```vive
fragment Swap a b local ..
  saved := a
  a = b
  b = saved
```

`expand Swap(row.saved, old)` exchanges two values. The name
`saved` in the caller's argument still denotes the field. Names in
a caller's `..body` block also keep their original meaning. Inside
`instructions`, a supplied block can use `static if`, `static for` and
`static let`. An assembly fragment can select its `..body` at most once.

The wildcard picks up bare `=` and `:=` targets, every name in a
typed binding such as `a b:T := value`, all groups in a `let`, initialized
`using` names, explicit `place name = root` aliases, loop binders and
`static let` names. To keep an output available by its usual name, add
a parameter such as `out=out`. A place only written by a call needs an
explicit name, as in `local .. high` for `mulhi high a b`.
For example, `let a b:word = src, saved = a +% b` makes `a`, `b`
and `saved` private. To publish `saved`, assign it to an output parameter.

You can also list every private name, as in `local hi mid`.
Each call inside `static expand` gets its own locals and typed inputs,
even when two rows have the same value. Pass an enclosing accumulator
by name to update the same place on every row.
Inside the fragment, `saved = row.saved` reads the field into a
private place. `Code::saved` also keeps its member name. In
`value(saved: saved)?`, the first `saved` names the callee's input and
the second reads the private place. The same rule applies in
`maskof(Code saved: saved)`. A template parameter or an enclosing
static binding still supplies its value in a selector. To keep bare
`saved` literal everywhere, list `local .. {saved}` and use `{saved}`
for the private name.
Inside `static expand {i} in ..count`, use `{saved}{i}` to name one
private place per index. Read the first with `{saved}0`. If you
prefer `{saved}_{i}`, read it with `{saved}_0`. These names stay private
when passed to another fragment.
You can make a local function private too. Declare `local read` and
define `read := fn => value` in the fragment. Call `read()?` there
or from another local function. To handle refusal, use `if try read(result)`.
The caller's own `read` stays in scope in the caller's block.
`isolated` and `permit` check the same local function and its captured inputs.
A stored closure can capture a private local even if the caller has a
place with the same name. Write `using task:Read := fn` for automatic
cleanup. Indent the function body, then resume at the declaration's
indentation to call `task.get()?`. Use `using on fail` when success
transfers the callable and refusal leaves it live for cleanup.
[Stored closure in a fragment](../core/tests/integration/callable/private.vive)
For one expression, use `using task:Read := fn => saved`. The method
supplies the input names and result type. A single fresh result stays
anonymous, so a method result named `saved` cannot hide the capture.
To rename the inputs of a method with one fresh result, write
`fn(x, y) => expression`. Their types follow the method's input order.
Write `edit` or `take` on inputs that need those modes.
The [loan example](../core/tests/integration/source_forms/logical_calls/declarations.py)
uses `fn(x, y) => &x` to borrow the first input.
You can also splice a signature in the list. If `Pair` supplies
`left.data` and `right.data`, write `fn(..Pair) => &left.data`.
If the method already takes `..Pair`, you can omit the input list
and use `left.data` in either an expression or a block.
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

Use these fragments in an `fn` or a `surface frame` block. In a
physical `proc`, put the call inside `surface frame { … }` and declare
its private scratch place with `let {at}:word` in the fragment.

Use `static expand` when each generated statement should stay in the
enclosing scope. It accepts the same names, tuples and record fields
as `static for`. For example, these differently sized buffers need
cleanup through the final `pack`.

```vive
fn make_frame(count rows:word) -> frame:Frame
  let ..frame
  static expand (field, size) in [(samples, count), (offsets, rows)]
    expand Acquire buffer.init field size
  pack frame ..
```

If every field uses the same initializer and size, write
`expand AcquireAll buffer.init Frame count` instead of the two-line
expansion. An explicit list such as `[samples, offsets]` selects a
subset in the order you give.

To mix buffers and slot stores with zero initial capacity, use
`expand AcquireEmpty([indices, rows])`. Each vacant local receives
its typed `..0` initializer and a cleanup handler. After `let ..result`
in the [selection example](#build-a-record-that-owns-several-collections),
`expand AcquireEmpty Selection` initializes both stores in declaration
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
