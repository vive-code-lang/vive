# Interfaces and dynamic values

[Accumulate](accumulate.vive) lets an algorithm update a caller's state and
borrow its current value. The state determines the element type. For example,
a running total uses a word.

```vive
module sums;
import "accumulate.vive";

record Total { value:word; }

fn add(edit state:Total, item:word) {
    with edit state {
        state.value = state.value + item;
    }
}

fn current(state:ref<Total>) -> value:ref<word>@state {
    return &state.value;
}

impl Accumulate for Total {
    type Item = word;
    push = add;
    current = current;
}
```

An interface lists the associated types and logical signatures. Its first
input is the receiver, spelled `Self` or `ref<Self>`. Each implementation
provides every member exactly once. Its procedures can use different place
names. Their types, modes, live places on each exit and origins of returned
loans must satisfy the declared contract. The module defining the nominal
receiver owns its implementation. Core checks primitive receivers in the
interface's module.

Call `Accumulate.push(edit state, x)?` to update the state. In generic code
the call infers a requirement on the pair of types of `state` and `x`.
A concrete call selects the implementation during specialization.
`accumulate_bytes(edit state, input)?` sends every byte as a word and stops
on the first refusal. Earlier updates remain visible. The result of
`Accumulate.current(&state)?` borrows the state. Finish using it before
editing or destroying the state.

When the choice belongs to the running program, declare a nominal variant.

```vive
dynamic Operation = Accumulate<word> { Sum:Total, Max:Largest }
```

`Largest` must also implement `Accumulate` with `Item = word`. Construct
an `Operation` with either payload and use the same generic API. The
compiler emits a checked exhaustive match for each method. Shared receivers
borrow the active payload. Owned receivers restore the selected alternative
on every exit that retains it. The set of alternatives is closed, and the
value needs storage for a tag and the largest payload. This introduces no
function pointer or heap allocation. Signatures that cannot forward through
the selected payload, such as a second independently varying `Self` input,
do not support this form of dispatch.

[The executable example](../tests/integration/callable/reduce.vive) uses
indented declarations, two implementations, overflow refusal and a borrowed
result. From the repository root run `python3 core/tests/integration/callable/check.py`
after building `vive` and `nativeC` under `core/`.

## Borrowing an open interface

For shared receivers with scoped C-compatible methods, a declaration
such as `pub dynamic Decoder = Decode<word>;` leaves the choice of
implementation to the host. Each `ref<Decoder>` borrows state and a
shared table of typed functions. The host can load the table from a
separately compiled plugin. See the [Vive plugin and its C
client](../tests/integration/open_interface/README.md) for the export
command, lifetime and trust obligations. To return a borrowed value
or consume the receiver, use static dispatch or a closed variant.

## Lexical closures

```vive
pub fn total(seed:word, delta:word) -> result:word {
    let count:word = seed;
    let add = fn(x:word) -> value:word {
        count = count +% x;
        return count;
    };
    add(delta)?;
    return add(delta)?;
}
```

A local function binds places from its enclosing scope. In this example each
call edits the same `count`. A read sees the current value. Names bind where
the function is declared, so shadowing `count` at a call site does not
redirect the edit. A move, a consuming call or a drop in the body transfers
that capture at declaration. Such a function consumes the captured place
and can run once. `move fn` transfers all the used places at declaration.

Lexical calls pass the captured places directly. A reference can be captured
or returned with its origin, such as `-> value:ref<word>@view`. Core checks
the returned loan against the original backing and checks the caller's
authority to edit or consume every capture. A lexical function name is local
to its block. See [nested calls, moves and loans](../tests/integration/callable/closure.vive).

[The package client](../tests/integration/callable/client.vive) implements
the library's imported interface under an alias. The
[package test](../tests/integration/callable/packages.py) packs the provider,
builds a shared library against the archive and calls the exported client.

## Passing a closure to a library

Use a single-method interface as the annotation when the closure needs to
travel as a value. Here [Transform](transform.vive) declares the parameter
`item`, the result type and an editable receiver.

```vive
let visits:word = 0;
let mask:Transform<word> = fn {
    visits = visits +% 1;
    return item ^ 127;
};
on fail { drop(mask); fail; }
transform_bytes(edit mask, edit data)?;
count = mask.visits;
drop(mask);
```

An implementing closure owns a private record of captures. A read copies
a duplicable value. An edit or consuming use transfers the original place
into the record. `move fn` transfers read captures too. Repeated calls see
the updated fields. Borrowed views cannot be stored in this record. Pass
them as ordinary method inputs or use a lexical closure while their sources
are live.

A shared receiver permits reads. Editing a capture requires a writable
receiver. Consuming a capture requires a `take` receiver. The environment
follows the same cleanup and movement rules as any owned record. The
[example](../tests/integration/callable/implement.vive) exercises a mutable
byte transform, a shared reader and a resource consumed through a generic
library call. The generated implementation inherits the enclosing
procedure's type parameters.

## Parameterized implementations

```vive
impl<T> Read for Cell<T> {
    type Item = T;
    item = payload;
}
```

[The generic example](../tests/integration/callable/generic.vive) lends a
reference to a cell's payload. It also moves a resource through a
single-use closure inside `round_trip<T>`.

The receiver constructor takes the implementation parameters in order.
Associated types can use those parameters. Each target declares the
corresponding parameters and can rename them. An implementation for
every `Cell<T>` excludes a second implementation for a specific cell.
All methods must agree on the receivers and associated types, even if a
physical module uses separate `bind` declarations. Package clients
specialize the same generic bodies from an archive.
