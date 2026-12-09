# CPython object ownership

A native extension can use the `cpython` package to hold Python objects across
callbacks and build lists or tuples from its own data. Use a 64-bit CPython
3.10+ host with the GIL and development headers. Keep the GIL for each call and
disposal of a Python reference, including cleanup after an error.

For typed ndarrays and views over native storage, see the optional
[NumPy package](../numpy/README.md).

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

## Define an importable extension

Class registration requires CPython 3.12 or later.
The [extension example](../../../python/examples/cpython/extension.vive)
defines the module, a callable box and a label in Surface.
The [manifest](../../../python/examples/cpython/vive.toml) exports their
workers with the usual `vive_` symbol prefix. Each `codes … c` row gives
an export key followed by byte columns in the order below.

| Family | Key | Byte columns |
| --- | --- | --- |
| `PyModule` | Short import name, such as `objects` | Qualified module name, module docstring |
| `PyFunctions` | Procedure | Python name, docstring |
| `PyTypes` | Uppercase class key, such as `BOX` | Python name, class docstring, initializer docstring |
| `BoxMethods` | Procedure | Python name, docstring |

Give `PyModule` one row. Omit `PyTypes` or `PyFunctions` if unused.
Each class has its own method family. For `BOX`, the
[generated row macro](../../design/packages.md)
is `VIVE_CODES_BOX_METHODS`. Use `__call__` to make instances callable.
An empty module or class docstring gives Python `None`.

In this example, `objects_exec(module)` runs once the module has its
types and functions. A module function receives `module args kw`.
Each registered class contributes an initially empty `slots<T>` store.
`BOX_init` and instance methods receive `edit store:slots<T>` followed
by `self args kw`. The word handles are borrowed through the call.
`args` is a tuple and `kw` is a dictionary or zero. The Surface procedure
checks and converts its own arguments. Functions and methods transfer
one new Python reference on success, for example with `py_detach`.
Refusal preserves a pending Python exception or raises `RuntimeError`.

`BOX_clear(edit store:slots<T>)` runs on disposal or after an initializer
refuses. It must accept partial construction. The adapter always
disposes the remaining residents. A worker fault can invalidate the
store, in which case disposal skips the hook. Reinitializing a live
instance leaves its state unchanged. Instances support weak references
and subclasses. When a Python subclass combines several native classes
from the same extension, call each native initializer. Their methods
see independent stores even if the initializers run in a different order.

```python
class LabeledBox(objects.Box, objects.Label):
    def __init__(self, item, label):
        objects.Label.__init__(self, label)
        objects.Box.__init__(self, item)
```

The instance stores the first base inline. Only combined classes need
additional storage. Class layouts are cached. Keep the native bases
fixed after first use. At final release, all live stores are disposed
before weak reference callbacks run. Python's cycle collector cannot see references in
the store. Avoid ownership cycles. Keep the store stable across
callbacks and end conflicting loans before allowing reentry.

Stage the example with `python -m vive.stage python/examples/cpython staged`.
Compile `module.h` once as C alongside the workers. This CMake project
can build the extension offline from the staged files.

```cmake
cmake_minimum_required(VERSION 3.20)
project(objects LANGUAGES C)
find_package(Python3 3.12 REQUIRED COMPONENTS Development.Module)
include(staged/sources.cmake)
set(entry "${CMAKE_CURRENT_SOURCE_DIR}/staged/runtime/packages/cpython/module.h")
set_source_files_properties("${entry}" PROPERTIES LANGUAGE C)
Python3_add_library(objects MODULE WITH_SOABI "${entry}" ${VIVE_SOURCES} ${VIVE_RUNTIME_SOURCES})
target_include_directories(objects PRIVATE ${VIVE_INCLUDE_DIRS})
target_compile_features(objects PRIVATE c_std_11)
```

## Bind arguments before conversion

Add `cpython@1/arguments.vive` to the host's native trust list and set
its header to `Python.h`, as in the [example manifest](../../../python/examples/cpython/vive.toml).
For a fixed positional call use `py_positional(args kw count)?`.
`py_args_item(args i)?` borrows one tuple item after checking its index.

For named arguments, declare the parameter names in order. This call
accepts `callback` by position or name and `argument` only by name.

```vive
codes ApplyArgs = callback argument
fn apply edit box, self args kw =>
  PyArguments args kw ApplyArgs 1 1
  using replacement := py_call(callback, if argument then argument else self)?
  edit box[0] as item?
    swap(edit item replacement)?
  fetch(..)?
```

`PyArguments args kw Names` requires every parameter and accepts each by
position or name. Three optional counts give the number of required
leading names, the number accepting positional arguments, and the number
of positional-only names. The defaults are `Names.len`, `Names.len` and
zero. Omitted optional values get handle zero. An explicit `None` has a
nonzero handle.

Matching finishes before you evaluate defaults or convert values.
Duplicate, missing and unexpected arguments refuse. An exception from a
keyword comparison stays pending. Use an `on fail` handler to supply
your own error when Python has none. The argument tuple and any matched
keyword values must stay alive through conversion. The fragment retains
the keyword values until its enclosing scope ends. Call `py_retain` to
keep a bound handle beyond that scope.

## Release the GIL around native work

Functions and methods start with the GIL held. Keep it for argument
conversion, Python calls and disposal of Python references. To let
other Python threads run during native work, grant
`cpython@1/threads.vive` and map it to
`packages/cpython/threads.h` under `native.headers`.

```vive
using detached := py_allow_threads()?
  run_native(..)?
```

The scope saves the calling thread state and restores it on normal
return, refusal and fault. Enter attached. Keep both guards on the
calling OS thread. The compiler checks ownership of the guards.
The host must ensure that every Python API call and Python finalizer
runs attached. Keep any input objects alive outside the scope. If the
native code uses a temporary FP environment, restore it before leaving
the detached scope.

For a synchronous callback on the same Python-created thread, use
`py_ensure_gil()`. It works on both attached and detached calls and
restores the prior state. Use it with the main interpreter while
Python is running. Release conflicting loans and locks before entering
Python. A callback or finalizer may reenter the same extension.
Detach for a blocking wait if its completion requires Python.

## Report a Python error before propagating it

In [the line reader](../../../python/examples/cpython/lib.vive), each
callback takes the GIL only for its own scope. Its refusal handler can
call Python again with the pending exception.

```vive
using gil := py_ensure_gil()?
  on fail
    PyReportError error
      using reply := py_call(report error)?
  using reply := py_call(visit item)?
```

`PyReportError` saves the current exception and clears the error
indicator. The body borrows its value. On fall-through the fragment
restores the original type, value and traceback and refuses. If the
body raises, its exception takes precedence. With no exception pending
the fragment refuses without running the body.

To span more than one call, use `using saved := py_save_error()?`,
pass `saved.value.handle` to Python and end with `saved.raise()?`.
You can move a saved error into a host frame. Keep it local to the
invocation that raised it. Disposal releases
the saved references, so it also requires the GIL. Restoration may
call Python if a callback changed the exception's class or traceback.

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
