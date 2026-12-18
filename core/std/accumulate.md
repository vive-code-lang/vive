# Interfaces and dynamic values

An interface lets a library call an operation supplied by its caller. For example, [Accumulate](accumulate.vive) lets one loop compute a sum or a maximum. The receiver owns the running state and chooses the item type. `push` edits the state, and `current` lends a reference to its result.

| Who chooses the implementation? | How to express it |
| --- | --- |
| The caller supplies a concrete type. | Implement the interface for that type. A generic function specializes to the implementation. |
| The program selects one of a known set of types at runtime. | Use a [closed variant](#select-a-receiver-at-runtime). |
| A host loads a separately compiled provider. | [Borrow an open interface](#borrowing-an-open-interface) with shared, C-compatible methods. |
| A callback needs state from its enclosing scope. | Use a [lexical closure](#lexical-closures) for local calls or [pass an implementing closure](#passing-a-closure-to-a-library) to another procedure. |

## Try a sum and a maximum

From the repository root, after [building Core](../README.md#try-it), run the [reduction example](../tests/integration/callable/reduce.vive). The first argument to `dynamic_fold` selects the receiver. The two remaining arguments are the items.

```sh
./vive run core/tests/integration/callable/reduce.vive dynamic_fold 0 17 25
./vive run core/tests/integration/callable/reduce.vive dynamic_fold 1 17 25
```

With choice 0, the total advances from 0 to 17 to 42 and the JSON reports `"result":42`. With choice 1, the largest value advances from 0 to 17 to 25 and the result is 25. Try choice 0 with `18446744073709551615 1`. The second checked addition overflows, so the caller takes its failure path, drops the state and returns `{"status":"err","result":null}`.

## Implement the receiver

The reduction example defines `Total` and binds its two procedures to `Accumulate`. These declarations are excerpts from the linked file.

```vive
record Total total:word

fn plus(edit state:Total, item:word)
  with edit state
    state.total = state.total + item

fn get_total(state:&Total) -> value:&word@state => &state.total

impl Accumulate<word> for Total
  current = get_total
  push = plus
```

The library declares `pub interface Accumulate<Item>` with one indented `fn` per method. The first input is the receiver, spelled `Self` or `&Self`. Each receiver fixes one tuple of associated types in the interface’s declaration order. Here `Accumulate<word>` makes `push` accept a word and `current` return a reference to a word. List the method bindings in any order. The procedure can rename its places, provided the types, access modes, places live on each exit and origins of returned references satisfy the interface. The module defining a nominal receiver owns its implementation. Core checks implementations for primitive receivers in the interface's module.

If a slot differs, the checker gives its name in the implementation and its position, counting from 1. It compares loan sources by position too. Here `@state` on `get_total` matches `@self` on `current` because both receivers occupy slot 1.

When a method declares `[deadlock_free]`, its implementations and their explicit specializations inherit the obligation. In the [worked example](../tests/integration/callable/promises.vive), the promise on `Read.version` reaches `current<U>` and its specialization `locked`. A call on `Cell<word>` selects `current<word>` and enters `locked`. Run `./vive inspect core/tests/integration/callable/promises.vive read_version 0` to see the implementation and the call’s `effects.deadlockFree`. Omitting the release in `helper` makes the checker reject `locked`. The [inheritance proof](../../proofs/lean/ViveProofs/CoreSyntax/Policy/Inheritance.lean) identifies the linked procedures that receive the obligation. [Wait-state coverage](../design/checked-declarations.md#check-proof-coverage) checks the concrete worker assuming the providers honor their declared lock effects.

The generic `fold_pair` calls `Accumulate.push(edit state,left)` and then pushes `right`. The compiler infers a requirement on the receiver and item types. For a concrete receiver, specialization selects the matching procedures. The library's `accumulate_bytes(edit state,input)` similarly pushes each byte as a word. Refusal stops the loop and preserves earlier updates. The [package client](../tests/integration/callable/client.vive) reads the finished state with `state.current()`. The file selects `methods lib.Accumulate.current`. Its qualified equivalent is `lib.Accumulate.current(&state)`. Adding another implementation cannot change this selection. Its `@state` result keeps the backing state borrowed. In the example the caller copies the word with `ref.word`, drops the reference, then drops the state.

## Select a receiver at runtime

The example declares both alternatives of `Operation` in one module.

```vive
variant Operation
  Sum value:Total
  Max value:Largest
impl Accumulate<word> for Operation
```

A bodyless implementation delegates to the active case’s sole payload. Both payloads implement `Accumulate<word>`. Construct `Sum(Total(0))` or `Max(Largest(0))` and pass the resulting `Operation` to the same generic routine. Each method lowers to a checked exhaustive match. A shared receiver borrows the active payload. An owned receiver restores the selected alternative on each exit that retains it. Storage holds a tag and the largest payload. Dispatch needs no function pointer or heap allocation. A signature with a second, independently varying `Self` input cannot forward through the selected payload.

## Borrowing an open interface

For shared receivers with scoped C-compatible methods, a declaration such as `pub dynamic Decoder = Decode<word>` leaves provider selection to the host. Each `&Decoder` borrows state and a shared table of typed functions. The host can load that table from a separately compiled plugin and must keep both table and state alive for the borrow. See the [plugin and its C client](../tests/integration/open_interface/README.md) for the export command, lifetimes and trust obligations. A method can [lend a reference or slice](../tests/integration/open_interface/README.md#borrow-from-the-receiver) from its shared receiver. A consuming receiver needs static dispatch or a closed variant.

## Lexical closures

A local function binds places in its declaration scope. In this excerpt from the [closure example](../tests/integration/callable/closure.vive), successive calls to `add` edit the same `count`.

```vive
count:word := seed
add := fn(x:word) -> value:word
  count = count +% x
  return count
```

Lexical calls pass the captured places directly. A read sees the current value. Shadowing `count` at a call site leaves `add` bound to the original place. A move, consuming call or drop in the body transfers the affected capture at declaration and makes the function single-use. `move fn` transfers all used places at declaration.

A local function can capture a reference or return one with its origin, for example `-> value:&word@view`. Core checks the returned loan against the original backing and the caller's authority to edit or consume each capture. The function name belongs to its block. The example's `borrowed` entry reads a field through a captured reference, drops the returned loan and then consumes the owner.

## Passing a closure to a library

Annotate the closure with a single-method interface so it can travel as a value. In the [mask example](../tests/integration/callable/implement.vive), [Transform](transform.vive) supplies the parameter `item`, the result type and an editable receiver. The function body uses a captured key and a visit count.

```vive
n:word := 0
using rotate:Transform<word> := fn
  n = n +% 1
  return (item ^ (key +% n)) & 255
transform_bytes(edit rotate, data)
count = rotate.n
```

An implementing closure owns a private record of captures. Reading a duplicable value copies it into the record. Editing or consuming a value transfers its original place. Here `key` is copied and `n` moves into `rotate`. Each call sees the previous count, which the caller reads from `rotate.n` before dropping the record. `move fn` transfers read captures too. Borrowed views must be passed as method inputs or captured by a lexical closure while their sources are live.

A shared receiver permits reads, a writable receiver permits edits and a `take` receiver permits consumption. The environment follows the usual movement and cleanup rules for an owned record. The fixture also demonstrates a shared reader and a resource consumed through a generic library call.

## Parameterized implementations

The [generic example](../tests/integration/callable/generic.vive) implements `Read` for every `Cell<T>` and lends a reference to its payload.

```vive
impl<T> Read<T> for Cell<T>
  item = payload

variant Choice<T>
  Data box:Cell<T>
  Backup spare:Cell<T>

type Selected<T> = Choice<T>
impl<T> Read<T> for Selected<T>
```

The receiver constructor takes the implementation parameters in order. `Selected<T>` shares the identity of `Choice<T>`. In `via_choice`, the same variant delegates both `Read.item` and `Version.item`. Each qualified call selects a different contract. Associated types can use those parameters, and each target can rename them. An implementation for every `Cell<T>` precludes a second one for a particular cell type. All methods must agree on the receivers and associated types, including in a physical module with separate `bind` declarations. A generated closure implementation inherits its enclosing procedure's type parameters. In `round_trip<T>`, a single-use closure transfers a resource through a generic call.

## Check a change

With a C compiler on `PATH`, run `./dev check source --match callable/check.py` from the repository root. The [check](../tests/integration/callable/check.py) compares interpreted and native results, checks overflow refusal and exercises invalid implementations and loans. The [client](../tests/integration/callable/client.vive) imports `accum.accumulate as lib` and declares `impl lib.Accumulate<word> for Total`. Both `state.current()` and `lib.Accumulate.current(&state)` select that interface in standalone and package builds. Its [package check](../tests/integration/callable/packages.py) packs the provider, builds a shared library against the archive and calls the exported client.
