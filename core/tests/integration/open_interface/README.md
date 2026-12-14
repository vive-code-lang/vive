# Borrowing an implementation from a plugin

The [host](host.vive) runs `measure` on a borrowed `Decoder`. The descriptor pairs a pointer to plugin state with a typed method table. The [interface declaration](decoder.vive) fixes the associated `Value` type to `word` and leaves the choice of implementation to the host.

```vive
pub dynamic Decoder = Decode<word>
```

The [plugin](plugin.vive) declares `impl Decode<word> for Scale`. On a three-byte input, `weight` returns 3, `active` checks that the length fits the scale factor, and `scale` multiplies the length by that factor. Passing a borrowed `Scale` specializes `measure` for the concrete type. Passing a borrowed `Decoder` dispatches through the table.

The host imports `Decoder` and `measure`. The descriptor carries its binding to `Decode`. The host’s `verify` calls `reader.weight(input)?` and compares the result with an expected value. It uses the same table slot as `Decode.weight(reader, input)?`, including when the interface comes from a compiled package. The C client exercises both an unequal result and a refusal by the plugin.

The [catalog](rows.vive) borrows `bytes[]` from the receiver. In the [C client](rows.c) a method counts labels starting with `X` and a direct `noescape` provider totals the bytes across all labels. Both receive a `const vv_bytes *` and a row count. They borrow the table and each read-only byte range for the duration of the call. `vive_abi.h` defines `vv_bytes`. The generated provider header includes it here.

## Run the plugin and host

From the repository root, use the [Core toolchain](../../../README.md#try-it), Python 3.11+, a C11 compiler (`CC`), `ar` and a platform with `dlopen` and `dlsym`.

```sh
./dev build vive nativeC packageCore
python3 core/tests/integration/open_interface/check.py
```

The [C client](host.c) loads the `vive_scale` table once. Two states with factors 14 and 7 use that table to return 42 and 21 for the same three bytes. Direct dispatch for the first state also returns 42. Empty input, a factor too small for the input and multiplication overflow each preserve the caller's previous result.

The [runner](check.py) repeats the client with a host built from a packaged interface. It also swaps two methods in the declaration and checks that compiling the mismatched headers together fails. Success prints `Loaded plugin, archived interface, shared table, static dispatch, refusal and loan checks passed`. Run `./dev check source` for the surrounding source-form suite.

## Inspect the generated headers

After the build, run the following from the repository root. The first export checks the concrete implementation and emits a typed adapter for each method. The second exports the caller with a foreign-code grant for the **declaring module**, `decoder.vive`.

```sh
(
  set -e
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
  fixture=core/tests/integration/open_interface
  native=core/.lake/build/bin/nativeC
  "$native" export-vtable "$fixture/plugin.vive" Decoder Scale vive_scale "$out"
  "$native" export-many --interface "$out/host.json" "$fixture/host.vive" "$out" run vive_run \
    --trust-foreign-module "$fixture/decoder.vive"
  cat "$out/vive_scale.abi.h" "$out/vive_run.abi.h"
)
```

For a plugin linked into the caller, `vive_scale_bind` pairs the supplied state with the constant table. Inside a C function that includes the generated declarations, the call takes this form.

```c
const vive_scale_state scale = {.field_factor = 14};
vive_scale_view reader = vive_scale_bind(&scale);
uint64_t result;
bool ok = vive_run(&reader, (const uint8_t *)"abc", 3, &result);
```

The table and its methods share one C translation unit. A foreign provider
cannot reuse the table symbol, its `_view`, `_state` or `_type` aliases, its
`_bind` function or a generated method or bridge name. The C header guards
`VV_HOST_TYPES` and `VV_PLUGIN_` followed by the table symbol are reserved
too. Choose a provider name outside this set.

Include `vive_run.abi.h` and `vive_scale.abi.h` at file scope. For a dynamically loaded plugin, the [client](host.c) constructs the view with the table returned by `dlsym`.

## Bind methods by name

With `VIVE_CPP_SPANS` in C++20, use the public method names from the
Vive interface. The generated table determines their order.

```cpp
namespace v = vive::borrowed;
auto source = v::callback<vv_obj_Source>(state);
```

The [queue client](../packages/queue/client.cc) supplies
`Source::lookup` and `Source::label`. The methods must be `noexcept`
and callable on a const receiver. For an interface with one method,
a unique `operator()` wins over lookup by name. To bind other names,
private members, or overloads, pass member pointers from a scope where
each is visible. Supply them in table order. Use this explicit form if
a method name is a keyword or a macro when the header is read.
For example, GNU C++ callers bind a Vive method named `typeof`
explicitly. Strict C++20 callers can also bind `typeof` by name.

To keep the names private and let one interface bind them, declare
`friend struct vive::methods<vv_obj_Catalog>;` in the host class.
The [queue client's catalog](../packages/queue/client.cc) does this
for its `count` and `cover` methods.

The [C plugin client](host.c) uses `VV_METHODS_<descriptor>(visitor, context)`
to expand the same list. Each visit receives the context and a method
name. For a custom C++ table, the visitor can return `&Host::name`.

## Name the result of a host method

When a C++ class binds its own methods, the compiler may need their
return types before it can deduce `auto`. With C++20 and
`VIVE_CPP_SPANS`, use the result type from the Vive interface. This
also keeps the element types and order of a long tuple in one place.

```cpp
using Reply = vive::returns<vv_obj_Group>;
Reply::call_actions actions() const noexcept { return jobs; }
std::optional<Reply::call_child> child(uint64_t id) const noexcept {
    if (id || !next) return {};
    return next;
}
```

In the [group client](../packages/queue/client.cc), `actions` returns a
span and `child` returns a pointer. The aliases name the success payload.
A method with no outputs has type `void`, one output uses its own type,
two use `std::pair` and more use `std::tuple`. For a refusal, return a
Boolean status or wrap a value result in `std::optional`.

A shared slice uses `std::span<const T>`. A loan of a public object or
store uses a pointer to the original object or store handle. A loan of
a private record uses a const reference to its C++ owner. Keep the
owner alive through the last access. C++20 cannot store a reference
directly in an optional. For a method that may refuse a private loan,
wrap the reference in a one-element tuple before using `std::optional`,
or return a status and fill the output pointer. A fresh owner moves by value.
The aliases generate no conversion code and leave the C table unchanged.
Existing method forms, including `std::string_view` for byte slices and
explicit output pointers, still work.

## Keep a known host method visible to the optimizer

If a C++ host implements a reader with no changing state, make its
method table and receiver `static constexpr`. Pass the current input
as a separate shared argument. With an [inline export](../../../design/packages.md#compile-a-host-export-with-its-callees),
the native compiler can see the method pointer inside the loop and
replace the indirect call. Check the optimized caller to see whether it did.

With the C++ span adapter, `std::as_bytes(items)` lends the object
representations of a span. A getter that casts back to the original
type must receive the bytes of live, aligned objects of that type and
check the index. Use a decoder for data read from a file or network.

## Lifetime and trust

The host owns the descriptor. Vive borrows it through a shared
reference. Each method takes the opaque state pointer (`const void *`)
first and returns a boolean status. Table slots follow declaration
order. The exporter requires C-representable state. A refusal or fault
returns `false` and leaves fresh outputs untouched.

Arguments passed by value are input-only. An editable byte view lends
writable storage for the call. A method can [lend from its
receiver](#borrow-from-the-receiver) on success. To keep storage made
inside Vive, use a [taking parameter](../../../design/packages.md#transfer-a-store-to-a-host-method)
on a host-supplied table. The host owns the storage on both exits.

In [`Decode.accumulate`](decoder.vive), `edit total:Counter` lends a
record and `edit rows:mutview<Counter>` lends an array. The method
receives a mutable pointer for each and an element count for the array.
An empty array passes a null pointer. The [implementation](plugin.vive)
edits the counter first. If the array is empty, the call refuses and
the edit to the counter remains visible. Return a fresh value instead
if publication should be conditional on success.

Each scalar in an editable record or typed view must admit every bit
pattern. A C or C++ method that accesses the elements as typed objects
needs live objects of that type. For other backing storage, use byte
copies and respect alignment. `[native].inline` can place a call
through the table in a header under the same grant.

The loader must supply a matching state and table and keep the library, table, state and descriptor alive through the final call and any outstanding result loans. Calls are synchronous, preserve the shared loan and must return without unwinding or retaining a borrowed pointer. A package records the declaring module's grant under `[native].trust`. Dispatch through host function pointers requires native execution. See the [Core specification](../../../spec/SPEC.md#vc-013) for the host ABI.

## Borrow from the receiver

A method can lend immutable storage to its caller. In the example
below, `@self` names the receiver as the lender. The reference
returned by `factor` stays tied to that receiver even if it passes
through another procedure.

```vive
dynamic Reader(self)
  fn factor() -> n:&word@self
  fn samples(id:word) -> row:u8[]@self
```

| Result on success | Output arguments to the C callback |
| --- | --- |
| `&T@self` | `const T **value` |
| `T[]@self` | `const T **data, size_t *count` |
| `bytes[]@self` | `const vv_bytes **data, size_t *count` |
| `&slots<T>@self` | `const vv_slot_state **handle` |
| `&buffer<T>@self` | `const vv_buffer_state **handle` |

For the first two rows, use the generated C name of an unrestricted
object or an open interface. Use `u8[]` for UTF-8 bytes. The sample [plugin](plugin.vive)
lends a scalar and an array together. The [C client](host.c) checks their
addresses against the original fields. Read [the queue example](../packages/queue/lib.vive)
for a handle loan that spans a second callback.

**The provider owns the lifetime.** Return true only after writing
every result. Keep the referenced storage valid, aligned and unchanged
until the caller finishes with the last derived loan. This includes
every referenced row of a byte table. Reentrant calls must not release
or mutate any of that storage. The checker tracks the receiver inside
Vive. It cannot verify what native code does behind the state pointer.
To retain copyable elements past the borrow, [copy them into a vector](../../../std/owned-vector.md#copy-a-typed-slice).

A store or buffer loan returns the address of the original handle in
the same linked package. A faulted, null or wrongly bound handle
refuses the call without publishing results. Keep mutable arguments
disjoint from this storage. `export-vtable` can adapt Vive methods
returning ordinary references and slices. Use a host table for opaque
handles and byte tables.

## Call a list of workers

The [queue example](../packages/queue/lib.vive) runs any number of
workers in order. Each worker can have its own implementation.

```vive
dynamic Action(self)
  fn run()

fn run_actions(jobs:Action[])
  for job in &jobs
    job.run()?
```

In C++20 with `VIVE_CPP_SPANS`, borrow a named callable for an
interface with one method. A [bound Vive call](../../../design/packages.md#bind-stable-storage-once)
works just like a lambda. Its remaining arguments supply the method
inputs. To reborrow one object from a range, pass a
[one-element window](../../../design/packages.md#pass-a-fresh-loan-to-a-bound-worker).
The call operator must be `const noexcept`. For this interface
it returns a `bool` status.

```cpp
namespace v = vive::borrowed;
const vv_obj_Action jobs[] = {
    v::callback<vv_obj_Action>(copy),
    v::callback<vv_obj_Action>(increment)
};
bool ok = v::vive_run_actions(jobs);
```

The [client](../packages/queue/client.cc) binds `copy` to a source and
destination. `increment` edits the resulting byte. If `copy` refuses,
`run_actions` returns immediately and skips `increment`. The table
needs no allocation and neither callable moves. Keep both callables
and their captures alive at the same addresses for the whole call.

A method can also lend another receiver or a list of them. In the
same example, `root.child(id)?` returns `&Self@self`. Calling
`group.actions()?` then lends a `Action[]@self` to the loop.
Each loan ends by the time its parent loan ends. Descriptors, tables
and contexts must remain valid during reentry. Declare any edits to
Vive's live places as method arguments. A capture must never bypass a
loan, even if it happens to contain the same address. Use
[`native.reborrow`](../../../design/packages.md#pass-a-fresh-loan-to-a-bound-worker)
to pass such a method argument directly to a bound worker. The queue
example's `Sink` lends the current destination and source at each call.

### Borrow several workers through one receiver

A receiver can have both C++ methods and bound worker fields. In the
[queue example](../packages/queue/lib.vive), `Editor` chooses an index,
edits one request and copies a row. Its [C++ client](../packages/queue/client.cc)
binds both workers once.

```cpp
namespace v = vive::borrowed;
struct Editor {
    uint64_t choose() const noexcept { return 1; }
    vive::bound_call<&vive_put> put;
    vive::bound_call<&vive_copy_row> copy_row;
} edit;
if (!v::bind(edit.put, &dst, src, &key) ||
    !v::bind(edit.copy_row, &targets[1], &src[1])) return false;
const auto port = v::callback<vv_obj_Editor>(edit);
return v::vive_update_with(&port, &dst, targets, src);
```

The receiver points to `edit` and a shared method table. Keep the host
and bound storage at their original addresses. A field supplies a method
with no fresh results. Its remaining inputs must match the method, with
the same one-element projection allowed for a single bound worker.
Resetting `copy_row` makes that step refuse. The earlier edit to `dst`
remains visible.

To use different C++ names, list the pointers in interface order.
For example, if you rename `put` to `write`, use
`v::callback<vv_obj_Editor, &Editor::choose, &Editor::write, &Editor::copy_row>(edit)`.

## Use typed C++ methods

To select explicit methods, pass member pointers in declaration order. The
[queue client](../packages/queue/client.cc) binds a group this way.

```cpp
const auto port = vive::borrowed::callback<vv_obj_Group, &Group::child, &Group::actions>(group);
```

Each binding borrows a named receiver and shares a constant method table.
With a receiver in static storage, you can declare the port `constexpr`.
The methods still run when Vive calls them.

The adapter passes a `T&` through a `T*`. An input `std::span<T>`
uses the original pointer and element count. For byte strings use
`std::string_view`, which preserves embedded zeroes. A returned
`std::span<const T>`, `std::string_view` or `const T&` lends storage
that must remain valid for the declared lifetime. Never return a view
of a local string or vector.

Return a scalar or record for a single output. For several outputs
return a `std::pair` or `std::tuple` in declaration order. An empty
`std::optional` refuses without publishing any result. With no
trailing outputs, `void` means success and `bool` is the status.
Earlier edits remain visible on refusal. Exact ABI types matter.
Use `uint64_t` for a Vive word and `size_t` for a span length.

A returned [move-only owner](../../../design/packages.md#return-an-owner-from-a-host-method)
transfers the value and its disposer together. Use a reference result
to lend the value from the receiver instead.

## Preserve host exceptions

When the first input is an interface, pass its host to `invoke`.
The [painter](../packages/queue/client.cc) implements `paint` and
borrows the original buffer during each call.

```cpp
namespace v = vive::borrowed;
bool ok = v::invoke<v::vive_retry_paint>(host, rows, n, retry, &added);
```

If `paint` throws, Vive sees an ordinary refusal. It can release its
loans, retry, and run cleanup. Successful recovery returns true.
If the entry returns false, `invoke` rethrows the first exception it
captured, even if cleanup also threw. Without an exception it returns
false. Use `invoke<Request, Port, &Host::method>` to specify the binding.

To bind several interfaces or reuse a port across synchronous calls,
keep one `host_calls` object and start a scope for each invocation.

```cpp
v::host_calls calls{submit};
auto printer = calls.bind<vv_obj_Printer>();
auto print = [&](uint64_t page) {
    auto invocation = calls.scope();
    if (vive_print_page(&printer, page)) return true;
    calls.rethrow();
    return false;
};
```

`calls.rethrow()` consumes the first exception captured in the current
scope and does nothing if there is none. Each scope starts empty. On
exit, even during unwinding, it discards any unreported exception and
restores the enclosing scope’s exception. Keep the guard alive through
the call and any rethrow. Ports and guards borrow `calls`, which borrows
`submit`. Use a separate `host_calls` for concurrent calls.

Even if a method throws, an owner it already took remains its
responsibility and edits made before refusal remain visible.

A custom table can point at `host_calls<Host>::call<&Host::method>`
with `&calls` as its context. To handle exceptions yourself, call
`vive::borrowed::dispatch<&Host::method>(host, args...)` with the raw
C arguments and catch before returning to Vive. Only `host_calls`
and `invoke` require C++ exception support.

## Reenter a package with a store

The [queue driver](../packages/queue/lib.vive) lends two stores to a
host method. For each `edit state:slots<Queue>` argument, the
[C++ caller](../packages/queue/client.cc) receives a `vv_slot_loan *`.
Bind it to the original `vv_slot_state *` with `vv_slot_loan_bind`.
A different handle, even one holding the same type, returns null.

Use the returned pointer to call the package. The queue can grow
without copying a descriptor or exposing the residents' layout.
Keep the owner in place. Don't reset it, access it through a second
pointer or keep the loan after the method returns. If a method can
replace a buffer, borrow its bytes again after the call.

The same client also passes a growable buffer. Its
`edit pixels:buffer<u32>` argument becomes a `vv_buffer_loan *`.
Use `vv_buffer_loan_bind` for a C handle. With `vive::buffer<T>`,
[use `vive::borrowed::with_loan`](../../../design/packages.md#reenter-a-store-from-a-host-method)
to pass a typed handle to nested calls. Get a fresh span from the
owner when the outer call returns.

Returning false preserves completed edits. If a fault disables a
bound handle, the outer worker settles its other editable stores
and propagates the fault even if the method returns true.
A nested call that only reads the store can fail without disabling
it. The host decides whether to propagate that refusal.
