# CPython object ownership

A native extension can use the `cpython` package to hold Python objects across
callbacks and build lists or tuples from its own data. Use a 64-bit CPython
3.10+ host with the GIL and development headers. Hold the GIL from entry through
each disposal, including cleanup after an error.

Add the dependency and the native grant to the host's `vive.toml`.

```toml
[dependencies]
cpython = { sdk = true }

[native]
trust = ["cpython@1/objects.vive"]
headers = { "cpython@1/objects.vive" = "packages/cpython/objects.h" }
```

The emitted C implementation uses `Python.h`. Supply its include directory
when compiling the implementation, for example with the CMake target
`Python::Module`. Package emission copies the helper header into the staged
runtime. The ordinary declaration header uses word handles. Inlining a
procedure with a Python provider brings its include into that caller.

## Keep an object through a callback

```vive
places: word

fn lookup source key callback =>
  using on fail item := py_item(source key)?
  using result := py_call(callback item.handle)?
  return py_detach(move item)?
```

The input words represent pointers to live objects. The host keeps those
arguments alive during the call. The lookup returns an owned `PyRef`, so the
item survives a callback that removes it from `source`. If the call
fails, `using on fail` releases the item and the caller handles the
Python exception. On success, `py_detach` transfers that reference
to the caller. `using` releases the result of the callback.

| Operation | Reference ownership |
| --- | --- |
| `py_adopt(raw)` | Takes ownership of an existing new reference. |
| `py_adopt()` | Creates a vacant owner with handle `0` and no Python reference to release. |
| `py_retain(raw)?` | Acquires a reference to a live borrowed object. |
| `ref.handle` | Borrows the pointer while the owner is alive. |
| `py_detach(move ref)?` | Transfers the reference to the host, which takes responsibility for releasing it. |
| `py_text(bytes)?` | Constructs a Unicode object from UTF-8. |
| `py_item(object key)?`, `py_attr(object key)?` | Use a Python key and return an owned result. |
| `py_field(object name)?` | Looks up an attribute by its UTF-8 name. |
| `py_call(function argument)?` | Calls a Python function with one object and owns its result. |
| `py_replace(list index, move item)?` | Transfers the item to `PyList_SetItem`, which consumes it on both success and refusal. |

If an input is borrowed from a mutable container, retain it before an
operation that can remove its last reference. A property lookup, item lookup,
function call or finalizer can run Python. Keep an owner in a named scope
while using its handle.

### Use a handle for one block

`expand Hold name expression` evaluates an expression returning a
`PyRef` once. It keeps the owner alive until the current block exits
and binds `name` to its handle. Use `expand Adopt` when the expression
itself supplies a new raw reference. For a borrowed pointer, use
`expand Hold name py_retain(pointer)?`.

`expand HoldField name object key` looks up the attribute with UTF-8 name
`key` on `object`. It binds `name` to the handle and keeps the result
alive through the current block.

In this example the host transfers one reference to `raw`. The
callback must return the same object. Both references are released
whether the identity check succeeds or refuses. If the callback
raises, the input is still released.

```vive
places: word

fn echo raw callback
  expand Adopt item raw
  expand Hold reply py_call(callback item)?
  guard reply == item
```

These handles are words. Keep them within the owner's lifetime.
When a caller needs to keep the result, use a named `PyRef` and
transfer it with `py_detach` as in [lookup](#keep-an-object-through-a-callback).

## Read a byte range across callbacks

```vive
fn count source callback arg =>
  using held := py_view_utf8(source)?
  data := held.bytes()?
  using result := py_call(callback arg)?
  return data.len
```

`PyBytesView` owns an immutable Python object. Its `bytes()` method
lends a read-only slice for the lifetime of the view. Add
`"region:cpython@1/objects.vive"` to the existing native `trust`
list when a procedure uses that method. Lengths include embedded NUL
bytes and exclude the terminator. Exact `bytes` objects and compact ASCII
strings lend their existing storage directly. For other strings CPython
provides the UTF-8 bytes and reports any encoding error.

| Operation | Storage |
| --- | --- |
| `py_view_utf8(source)?` | Retains a Unicode object and reads its UTF-8 representation. |
| `py_view_bytes(source)?` | Retains a bytes object and reads its payload. |
| `py_adopt_bytes(raw)?` | Takes a new reference, releasing it on conversion failure. `0` creates an empty view. |
| `py_copy_bytearray(source)?` | Snapshots the current payload into immutable bytes before the caller can resize the array. |
| `py_copy_bytes(data)?` | Copies a native byte slice, including a slice borrowed from another view, into an immutable Python bytes object. |
| `held.owner.handle` | Borrows the object pointer. Compare it with the input handle to tell whether a view kept the source itself. |
| `held.take_owner()?` | Transfers the object to a `PyRef` and empties the view, ending its byte range. |
| `py_detach_view(move held)?` | Transfers the object pointer, payload address and size to a native host. Keep the object alive through the last read, then release the reference under the GIL. |

The two retaining operations accept subclasses and preserve CPython's
conversion errors. To let a subclass finalize at the end of a conversion,
copy the slice before returning and let the view go out of scope.
Hold the GIL during acquisition, copying and disposal.

## Publish a complete sequence

```vive
fn duplicates source =>
  expand HoldField entry source "entry"
  using row := py_begin(2 1)?
  row.retain(entry)?
  row.repeat(0)?
  return py_detach(row.finish()?)?
```

`py_begin(count tuple)?` allocates a private builder. Pass `1` for a tuple
or `0` for a list. Each insertion fills the next empty slot.

- `row.put(move value)?` consumes a `PyRef` on either exit.
- `row.adopt(raw)?` takes an existing new reference on either exit.
- `row.retain(raw)?` acquires the borrowed item for the sequence.
- `row.repeat(index)?` shares an earlier item at the current position.
- `row.extend(values)?` appends a slice of signed or unsigned integers.
  Within a call, equal adjacent values share one Python integer.
- `row.extend_bools(flags)?` appends a slice of bytes as Python booleans.
  Zero is false. Use `row.extend(flags)?` for integer bytes instead.

Both operations keep the populated prefix on refusal. An empty slice
adds nothing. As with `row.adopt`, integer conversion takes place before
a full row refuses the next item. A failed conversion retains its Python
exception. The slice is borrowed only for the call.

```vive
fn signed_tuple values:i64[] -> :PyRef
  using row := py_begin(values.len 1)?
  row.extend(values)?
  row.finish()?
```

`row.finish()?` transfers the completed sequence to a `PyRef` and empties
the builder. An early finish leaves the partial builder in its caller's
scope. Dropping it releases the populated prefix. During construction the
collector cannot discover a row with empty slots through GC inspection.
Allocation and provider failures preserve the Python exception. An invalid
builder operation returns Vive refusal.

Run the [sample client](../../../python/examples/cpython/lib.vive) with the
[installed SDK](../../../python/README.md) and its matching CPython headers.

```sh
python -I python/cpython_smoke.py
```

## Reuse the names of a code family

The generated initializer returns a `PyRef` owning a tuple of Python strings
in declaration order. A binding can create its tuple once and hold it for its
lifetime. The accessor accepts a tag from the same family, even if tag values
are sparse or out of order. It returns a new `PyRef` to the declared spelling.

```vive
codes Side = Right=32 Left=8
instantiate PyFieldNames Side make_names side_name

fn labels tags:bytes -> :PyRef
  using names := make_names()?
  using row := py_begin(tags.len 1)?
  for tag in tags
    row.put(side_name(names.handle tag)?)?
  return row.finish()?
```

Here the bytes `[32, 8, 32]` produce `("Right", "Left", "Right")`.
Both occurrences of `"Right"` use the same string object. To reuse
names across calls, keep the result of `make_names()?` with the
binding and pass its handle to `side_name`.
A missing tag refuses with no Python exception. A failed tuple read preserves
the Python exception. Keep the tuple alive through the call and release it
under the GIL in its creating interpreter.
