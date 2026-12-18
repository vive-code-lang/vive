# Python extensions in Surface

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

Select the names each source file needs with an import such as
`import cpython (py_call, py_item)`. Make the workers and code tables
named by the extension public with `pub`.

The emitted C implementation uses `Python.h`. Supply its include directory
when compiling the implementation, for example with the CMake target
`Python::Module`. Package emission copies the helper header into the staged
runtime. The ordinary declaration header uses word handles. Inlining a
procedure with a Python provider brings its include into that caller.

## Define an importable extension

Class registration requires CPython 3.12 or later. With an installed
[Vive wheel](../../../python/README.md), a C compiler and matching Python
headers, run this from the repository root.

```python
import vive
vive.build_extension("python/examples/cpython", "objects.so")
import objects
assert objects.advance(-1, count=3) == 2
label = objects.Label(42)
assert objects.Box.from_label(label)() == 42
```

The import name must match the module key. `build_extension` builds a
native archive and links the selected module against it. It reuses the
package build cache. Use `cache=` to choose its location and `cc=`,
`cflags=` or `ldflags=` for the host toolchain. Build for the interpreter
that imports the result. The result needs neither a C++ compiler nor Vive
at import time.

Repeat the build with the same output path to skip compiling the Python
adapter and linking the extension when their inputs are unchanged.
Vive keeps the archive, generated header and link dependencies in
`.vive/` beside the extension. You can delete that directory between
builds or leave it behind when shipping the module. If the tools report
an incomplete list of inputs, Vive relinks on every build. This can happen
if you pass extra C sources or verbose linker flags in `ldflags`.

The [extension example](../../../python/examples/cpython/extension.vive)
defines the module, a callable box and a label in Surface.
The [manifest](../../../python/examples/cpython/vive.toml) exports their
workers with the usual `vive_` symbol prefix. Each `codes … c` row gives
an export key followed by byte columns in the order below.

| Family | Key | Byte columns |
| --- | --- | --- |
| `PyModule` | Short import name, such as `objects` | Qualified module name, module docstring |
| `PyFunctions` | Procedure | Python name, docstring |
| `PyCallbacks` | Procedure | Python name, docstring |
| `PyTypes` | Uppercase class key, such as `BOX` | Python name, class docstring, initializer docstring |
| `BoxMethods` | Procedure | Python name, docstring |

Give `PyModule` one row. Omit `PyTypes` or `PyFunctions` if unused.
Instance methods can use a class-specific method catalog. For `BOX`, the
[generated row macro](../../design/packages.md)
is `VIVE_CODES_BOX_METHODS`. Use `__call__` to make instances callable.
An empty module or class docstring gives Python `None`.

In this example, `objects_exec(module)` runs once the module has its
types and functions. A module function receives `module args kw`.
Each independent native base contributes an initially empty `slots<T>` store.
`BOX_init` and instance methods receive `edit store:slots<T>` followed
by `self args kw`. The word handles are borrowed through the call.
`args` is a tuple and `kw` is a dictionary or zero. The Surface procedure
checks and converts its own arguments. Functions and methods transfer
one new Python reference on success, for example with `py_detach`.
Refusal preserves a pending Python exception or raises `RuntimeError`.

`BOX_clear(edit store:slots<T>)` is optional. It runs on disposal or after an initializer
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

### Build with CMake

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
set_target_properties(objects PROPERTIES C_VISIBILITY_PRESET hidden)
target_compile_features(objects PRIVATE c_std_11)
```

### Migrate an existing module

To move just the example’s functions into an existing module, copy its
[manifest](../../../python/examples/cpython/vive.toml) to `functions.toml`
in the same directory. Replace the whole `[[exports]]` section with
the functions and callbacks.

```toml
[[exports]]
procedures = "PyFunctions::* PyCallbacks::*"
```

Run `python -m vive.stage python/examples/cpython/functions.toml staged`.
Add the staged workers and `module.h` to your host build as above and
compile `module.h` with `-DVIVE_PY_ATTACH`. The full example also exports
workers that require Vive’s class and global registries. Attachment omits
those registries, so linking all the original workers can leave
`vive_cpython_project` and `vive_cpython_global` undefined.

Call `int vive_cpython_register_objects(PyObject *module)` in the existing
initializer. Use C linkage in C++. A negative return propagates a Python
exception. This mode installs just `PyFunctions` using
[`PyModule_AddFunctions`](https://docs.python.org/3/c-api/module.html#c.PyModule_AddFunctions).
The host still owns initialization and type registration.

When Surface owns classes or globals, let it initialize the module. The
`objects_exec` worker can call a native provider to register the remaining
functions and types on that same module. Keep one registered type for
each public class, including when native and Surface functions use it.
Translate C++ exceptions before returning through the C calling convention.

A single package can define several extensions. For tables named
`ImageModule`, `ImageFunctions` and `ImageTypes`, pass `prefix="IMAGE"`
to `build_extension`, or compile the entry with `-DVIVE_PY_PREFIX=IMAGE`.
Each module selects its own tables and links only its reachable workers.
The C worker symbols still use the `vive_` prefix.

### Properties, peer arguments and factories

The optional catalogs in the [example](../../../python/examples/cpython/extension.vive)
use an `owner:u32<PyTypes>` column to select a class by its key.
Keep these keys unique in the package and export the named workers.
`PyGlobals` declares keys for Python objects shared by a module's workers.

| Catalog | Columns after the worker key | Worker |
| --- | --- | --- |
| `PyReadOnly` | owner, Python name, docstring | `pub fn text &box, self => …` |
| `PyProperties` | owner, Python name, docstring | Getter and `pub fn contents_set edit box, self raw` |
| `PyStatics` | owner, Python name, docstring | `pub fn from_label cls args kw => …` |
| `PyInstanceMethods` | owner, Python name, docstring | `pub fn as_box cls args kw => …` |
| `PyProjections` | owner | `pub fn label_value &box => box[0].handle` |
| `PyFactories` | owner | `pub fn make_box edit box, source` |

Getters and static methods return a new Python reference. A setter borrows
its input. A static method receives its declaring class as `cls`, including
when called through a subclass. An empty property docstring remains `""`.

`py_project(peer PyProjections::label_value)` checks the registered class
and lends its initialized store to the projection. The worker returns a word.
Keep the peer alive while using a borrowed value and retain the value before
a callback can replace it. Initializing a family already under construction
refuses. A failed initializer leaves that family available for a retry.

`py_make(cls PyFactories::make_box raw)` returns a `PyRef` owning a fresh
instance of the registered class. The builder borrows `raw` and fills its
own slot store. Failure during construction or wrapper allocation disposes
the partial store. The static method in the example can return the original
`Box` even after a caller reassigns the module's `Box` attribute.

Declare `codes PyGlobals c = DefaultText` and initialize the slot in
`objects_exec` with `py_set_global(module PyGlobals::DefaultText text)`.
The module retains the object. `py_global(cls PyGlobals::DefaultText)`
returns a new `PyRef`. These calls and `py_make` accept the module, one of
its registered classes or an instance. Every import instance owns its
[registry](https://docs.python.org/3/howto/isolating-extensions.html), which
participates in Python's cycle collector. A module can use globals without
defining classes.

Use `PyInstanceMethods` to bind the receiver as a Python argument.
The worker receives `cls args kw`, like a static method. A call through an
instance supplies it at the front of `args`. A call through the class supplies
the arguments as written. Include `self` in the `PyArguments` catalog to
support a keyword receiver, and project `arg_self` to read its store.
A subclass can save `Label.as_box` under a new name and call the alias
as a bound method.

A native subclass has one row in the optional `PyBases` catalog.

```vive
pub codes PyBases c columns parent:u32<PyTypes>
  DEFAULT BOX
```

Here `DEFAULT` names the child key in `PyTypes`. The resulting `DefaultBox`
inherits `Box` methods and properties. Use the same slot type throughout a
native chain. The most derived class owns its store, and projections declared
for a parent can borrow that store. The catalog may list classes in any
order. A class with no `KEY_init` export can only be created by a factory.
Omit `KEY_clear` when disposing the slot store releases all its resources.

### Bind a callable to a Python object

Declare an optional `PyCallbacks` catalog and export `PyCallbacks::*`.
`py_bind(item PyCallbacks::read_item)` returns a `PyRef` owning a
callable. It retains `item` as its Python `__self__`. The worker receives
`item args kw` and returns a new reference, just like a module function.
The catalog alone creates no module or class attributes.

The example’s `Box.reader` binds to the current item. The caller can keep
the reader after replacing the item or discarding the box.

```python
box = objects.Box({"count": 7})
read = box.reader
box.contents = None
assert read(key="count") == 7
```

## Expose a typed function

For a logical `fn` with one result, list the Python parameter names in the
worker's argument order. Add the generated entry to `PyFunctions`.
Here the signature supplies all three conversion types.

```vive
import cpython (PyFunction)

fn advance(start:i64, count:u16) -> position:i64 => start + i64(count)
codes AdvanceArgs = start count
instantiate PyFunction py_advance advance AdvanceArgs
```

The [example](../../../python/examples/cpython/extension.vive) registers
`py_advance` as `advance`. All names are required and can be passed by
position or keyword. The adapter checks the argument list before
running any conversion. Invalid calls raise `TypeError`. Conversions
run in parameter order and preserve exceptions from Python callbacks.

To review `objects.advance`, run
`vive package contract python/examples/cpython` from the repository
root. Save `PyFunctions.codes` for the registered names and docstrings,
`AdvanceArgs.codes` for the ordered keywords, and `advance.frame` for the
worker’s types. Also save `py_advance` for the adapter’s native permissions.
If the worker is private, [publish its signature](../../design/packages.md#publish-the-inputs-of-an-adapter).

| Vive type | Python input | Python result |
| --- | --- | --- |
| Signed or unsigned 8-, 16-, 32- or 64-bit integer, `word` | Integer or `__index__` value in range. Overflow raises `OverflowError`. | `int` |
| `bool` | Python truth value | `bool` |
| `f64` | Python double conversion | `float` |

Use the intended signed type in the worker's inputs and result.
Here both Python arguments must fit an `i16`.

```vive
import cpython (PyFunction)

fn lower(x y:i16):i16 => if x < y then x else y
codes CompareArgs = x y
instantiate PyFunction py_lower lower CompareArgs
```

Register `py_lower` as `lower` in `PyFunctions`. With this adapter
`lower(-1, 0)` returns `-1` and `lower(32768, 0)` raises `OverflowError`.

For a custom type `T`, declare conversions in the
[module that defines `T`](../../spec/SPEC.md#static-procedure-bindings).
Bind `py_read<T>` to a procedure that accepts a borrowed word handle
and returns `T`. Bind `py_box<T>` to a procedure that accepts `T` and
returns an owned `PyRef`. Only the directions used by the signature
need bindings.

To supply a new conversion for an imported input type, wrap it in a
local record such as `mobile record Grid pixels:PyNDArray<f32>` and
bind `py_read<Grid>`. A type alias keeps the original type’s identity.

You can also call `py_read<u16>(handle)` or `py_box(value)` in an
ordinary method. Worker refusal without a pending Python exception
raises `RuntimeError`.

## Bind arguments before conversion

Add `cpython@1/arguments.vive` to the host's native trust list and set
its header to `Python.h`, as in the [example manifest](../../../python/examples/cpython/vive.toml).
For a fixed positional call use `py_positional(args kw count)`.
`py_args_item(args i)` borrows one tuple item after checking its index.

For named arguments, declare the parameter names in order. This call
accepts `callback` by position or name and `argument` only by name.
The [extension](../../../python/examples/cpython/extension.vive) imports
`PyArguments`, `PyRef` and `py_call` from `cpython`, and `swap` from
`std.swap`. It also defines the box storage and the `fetch` worker.

```vive
codes ApplyArgs = callback argument
pub fn apply(edit box, self args kw):word
  expand PyArguments args kw ApplyArgs 1 1 0 bound
  using replacement := py_call(bound_callback, if bound_argument != 0 then bound_argument else self)
  edit box[0] as item?
    swap(edit item replacement)
  return fetch(..)
```

`PyArguments args kw Names` requires every parameter and accepts each by
position or name. Three optional counts give the number of required
leading names, the number accepting positional arguments, and the number
of positional-only names. The matcher reads these word inputs once in
argument order. They default to `Names::*.len`, `Names::*.len` and zero.
Omitted optional values get handle zero. An explicit `None` has a nonzero
handle.

Each match binds a handle named `arg_` followed by the Python name.
The fourth optional argument changes the prefix. Above, `bound`
gives the handles `bound_callback` and `bound_argument`. The Python
keyword names stay `callback` and `argument`.

Matching finishes before you evaluate defaults or convert values.
Duplicate, missing and unexpected arguments refuse. An exception from a
keyword comparison stays pending. Ordinary string keys can be matched
in place. If a key can run Python during comparison, matching uses
a private dictionary. Use an `on fail` handler to supply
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
using detached := py_allow_threads()
  run_native(..)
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
When replacing a Python object in a pinned store, move the old reference
out and close the outermost overlapping edit. Drop the reference under
the GIL, then reopen the store through the pin. Check that the operation
is still pending before publishing its result. Reentry may have completed
it or replaced the slot.

Releasing the last `PyRef` can run a finalizer. An implicit drop and
`py_release(move item)` both have the floating-point effects of a host
call. When a record or collection is dropped, its references are released
in order. Their finalizers can observe each other's changes. If the
caller requires deterministic arithmetic, it recovers its controls
after the whole value is dropped.

Use [`expand WithSavedFP`](../../std/native-services.md#run-with-the-default-floating-point-environment)
around a sequence of Python calls and releases that need to share
control changes. The scope restores the incoming controls and leaves
exception flags observable. Keep deterministic arithmetic outside that
sequence if Python must see an earlier change in rounding.
Detach for a blocking wait if its completion requires Python.

## Report a Python error before propagating it

In [the line reader](../../../python/examples/cpython/lib.vive), each
callback takes the GIL only for its own scope. Its refusal handler can
call Python again with the pending exception.

```vive
using gil := py_ensure_gil()
  on fail
    expand PyReportError error
      using reply := py_call(report error)
  using reply := py_call(visit item)
```

`PyReportError` saves the current exception and clears the error
indicator. The body borrows its value. On fall-through the fragment
restores the original type, value and traceback and refuses. If the
body raises, its exception takes precedence. With no exception pending
the fragment refuses without running the body.

To span more than one call, use `using saved := py_save_error()`,
pass `saved.value.handle` to Python and end with `saved.raise()`.
You can move a saved error into a host frame. Keep it local to the
invocation that raised it. Disposal releases
the saved references, so it also requires the GIL. Restoration may
call Python if a callback changed the exception's class or traceback.

For a saved error that might be dropped while detached, grant both
`objects.vive` and `threads.vive`. Use `py_share_error(move saved)`
to move the same three references into a `PySharedError`. Its disposer
acquires the GIL. If an error is pending, it saves and restores that
triple using the same normalization as `PyError`. While attached, borrow
the handle `held.value`, call `held.raise()`, or recover the triple with
`py_recover_error(move held)`. Neither move copies a reference.
See [visit_once](../../../python/examples/cpython/lib.vive). Keep the
error in its invocation. As with `py_ensure_gil()`, the main interpreter
must still be running when the last owner drops.

### Preserve the error indicator during cleanup

On CPython 3.12+, `using pending := py_preserve_error()` clears the
calling thread's error indicator for the scope. Every exit restores
the same exception instance or the original empty indicator, discarding
any new exception from cleanup. Changes to the instance, including its
traceback, remain visible. See [lookup](../../../python/examples/cpython/extension.vive).
Keep the GIL and the same thread state through restoration.

On CPython 3.12+, if the last owner of a Python reference can be released
while detached, grant both `objects.vive` and `threads.vive`. The following
disposer acquires the GIL and drops one reference under this guard.
A zero handle does nothing.

```vive
import cpython (py_release_shared)

opaque mobile record Pin dispose via py_release_shared read handle:word derive zero
```

### Inspect a Python stack

Hold the GIL until the inspection and owner cleanup finish. `py_type_name(object)`
returns a Python string with its runtime type name. `py_exception_traceback(value)`
retains the current traceback of an exception. Use `py_traceback_innermost(trace)`
to retain its innermost recorded frame, then `py_caller_frame(frame)` for each
caller. An absent traceback or caller has an empty `PyRef` with handle zero.
This includes exceptions whose `__traceback__` was set to `None`.

`py_frame_location(frame)` retains the code object and captures the frame's
current `line`. Its `filename` and `function` are borrowed Python strings.
Keep the location alive while reading either handle. In
[`stack_site`](../../../python/examples/cpython/lib.vive), a callback
can clear the exception's traceback after the reader has retained it.

## Keep an object through a callback

```vive
import cpython (py_call, py_detach, py_item)

pub fn lookup(source key callback:word):word
  using on fail item := py_item(source key)
  using result := py_call(callback item.handle)
  return py_detach(move item)
```

These calls propagate refusal to the active handler.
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
| `py_retain(raw)` | Acquires a reference to a live borrowed object. |
| `ref.handle` | Borrows the pointer while the owner is alive. |
| `py_detach(move ref)` | Transfers the reference to the host, which takes responsibility for releasing it. |
| `py_text(bytes)` | Constructs a Unicode object from UTF-8. |
| `py_item(object key)`, `py_attr(object key)` | Use a Python key and return an owned result. |
| `py_field(object name)` | Looks up an attribute by its UTF-8 name. |
| `py_call(function argument)` | Calls a Python function with one object and owns its result. |
| `py_replace(list index, move item)` | Transfers the item to `PyList_SetItem`, which consumes it on both success and refusal. |

If an input is borrowed from a mutable container, retain it before an
operation that can remove its last reference. A property lookup, item lookup,
function call or finalizer can run Python. Keep an owner in a named scope
while using its handle.

### Traverse Python collections

Use `expand PyEntries key value source` with a dictionary and `expand PyIter item source`
with an iterable. Both evaluate the source once. Each body borrows handles
from references held until that iteration ends, even across callbacks.
Retain an item to use it after the iteration. Keep the dictionary's key set
unchanged throughout traversal. Callbacks may replace existing values. The
dictionary traversal uses the underlying entries, including on subclasses.

The [first-column example](../../../python/examples/cpython/lib.vive) builds
a dictionary of lists. It checks `py_is_dict(source)` before traversal.

```vive
  expand PyEntries key rows source
    expand Hold values py_list()
    expand PyIter entry rows
      expand Hold item py_at(entry 0)
      py_append(values item)
    py_dict_set(out.handle key values)
```

`py_list()` and `py_dict()` return new empty containers as `PyRef` owners.
Both insertion calls borrow the objects they store. `py_at(sequence index)`
owns the result of integer sequence indexing. Use `py_item` for mapping keys.
`py_iter(source)` owns an iterator. `py_next(iterator)` returns a vacant
owner at exhaustion and propagates a Python exception on failure.
The lower-level `py_dict_next` returns borrowed handles and refuses at the end.

### Use a handle for one block

`expand Hold name expression` evaluates an expression returning a
`PyRef` once. It keeps the owner alive until the current block exits
and binds `name` to its handle. Use `expand Adopt` when the expression
itself supplies a new raw reference. For a borrowed pointer, use
`expand Hold name py_retain(pointer)`.

`expand HoldField name object key` looks up the attribute with UTF-8 name
`key` on `object`. It binds `name` to the handle and keeps the result
alive through the current block.

In this example the host transfers one reference to `raw`. The
callback must return the same object. Both references are released
whether the identity check succeeds or refuses. If the callback
raises, the input is still released.

```vive
import cpython (Adopt, Hold, py_call)

pub fn echo(raw callback:word)
  expand Adopt item raw
  expand Hold reply py_call(callback item)
  guard reply == item
```

These handles are words. Keep them within the owner's lifetime.
When a caller needs to keep the result, use a named `PyRef` and
transfer it with `py_detach` as in [lookup](#keep-an-object-through-a-callback).

## Read a byte range across callbacks

```vive
import cpython (py_call, py_view_utf8)

pub fn count(source callback arg:word):word
  using held := py_view_utf8(source)
  data := held.bytes()
  using result := py_call(callback arg)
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
| `py_view_utf8(source)` | Retains a Unicode object and reads its UTF-8 representation. |
| `py_view_bytes(source)` | Retains a bytes object and reads its payload. |
| `py_adopt_bytes(raw)` | Takes a new reference, releasing it on conversion failure. `0` creates an empty view. |
| `py_copy_bytearray(source)` | Snapshots the current payload into immutable bytes before the caller can resize the array. |
| `py_copy_bytes(data)` | Copies a native byte slice, including a slice borrowed from another view, into an immutable Python bytes object. |
| `held.owner.handle` | Borrows the object pointer. Compare it with the input handle to tell whether a view kept the source itself. |
| `held.take_owner()` | Transfers the object to a `PyRef` and empties the view, ending its byte range. |
| `py_detach_view(move held)` | Transfers the object pointer, payload address and size to a native host. Keep the object alive through the last read, then release the reference under the GIL. |

The two retaining operations accept subclasses and preserve CPython's
conversion errors. To let a subclass finalize at the end of a conversion,
copy the slice before returning and let the view go out of scope.
Hold the GIL during acquisition, copying and disposal.

## Visit a buffer while it is exported

The [host example](../../../python/examples/cpython/lib.vive) calls
`vive_cpython_with_buffer` through a synchronous
[callback](../../design/packages.md). Its
[manifest](../../../python/examples/cpython/host.toml) grants the
declaring source and selects `packages/cpython/buffer.h`.

```vive
import cpython (py_box, py_call)
places: word

record Visitor callback:word
fn inspect_stride(v:&Visitor, shape strides:i64[], address itemsize length descriptor)
  guard shape.len == 1, strides.len == 1
  using step := py_box(strides[0])
  using reply := py_call(v.callback step.handle)
extern c noescape fn visit_buffer(v:&Visitor, object format) = vive_cpython_with_buffer via inspect_stride
```

The provider requests `PyBUF_STRIDES` and, if `format` is nonzero,
`PyBUF_FORMAT`. Each missing axis array is an empty slice. `length` is
the logical size in bytes. Negative strides and gaps can change which
addresses are valid. The visitor may pass `descriptor` to a CPython
buffer operation. All borrowed addresses expire when the visitor
returns. Successful acquisition always ends with `PyBuffer_Release`,
including when the visitor refuses.

Acquisition and release may run Python. Hold the GIL and resolve a
mutable destination inside the visitor after acquisition. End any
conflicting loan before release. A buffer export alone supplies
neither write permission nor evidence that two ranges are disjoint.

## Publish a complete sequence

```vive
import cpython (HoldField, py_begin, py_detach)

pub fn duplicates(source:word):word
  expand HoldField entry source "entry"
  using row := py_begin(2 1)
  row.retain(entry)
  row.repeat(0)
  return py_detach(row.finish())
```

`py_begin(count tuple)` allocates a private builder. Pass `1` for a tuple
or `0` for a list. Each insertion fills the next empty slot.

- `row.put(move value)` consumes a `PyRef` on either exit.
- `row.adopt(raw)` takes an existing new reference on either exit.
- `row.retain(raw)` acquires the borrowed item for the sequence.
- `row.repeat(index)` shares an earlier item at the current position.
- `row.extend(values)` borrows a slice. By default, it boxes each
  element with `py_box` and appends the result. Built-in integer
  specializations share one Python integer for each run of equal values.
- `row.extend_bools(flags)` appends a slice of bytes as Python booleans.
  Zero is false. Use `row.extend(flags)` for integer bytes.

Both operations keep the populated prefix on refusal. An empty slice
adds nothing. As with `row.adopt`, integer conversion takes place before
a full row refuses the next item. A failed conversion retains its Python
exception. The slice is borrowed only for the call.

```vive
import cpython (PyRef, py_begin)

pub fn signed_tuple(values:i64[]):PyRef
  using row := py_begin(values.len 1)
  row.extend(values)
  return row.finish()
```

For a local record `T` with `derive copy forget`, bind `py_box<T>` to
use the default loop. A `PyBuilder_extend<T>` binding can work directly
on elements that cannot be copied. Its worker takes
`edit row:PyBuilder, values:T[]`. Put either binding in the module that defines `T`.

`row.finish()` transfers the completed sequence to a `PyRef` and empties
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
import cpython (PyFieldNames, PyRef, py_begin)

codes Side = Right=32 Left=8
instantiate PyFieldNames Side make_names side_name

pub fn labels(tags:bytes):PyRef
  using names := make_names()
  using row := py_begin(tags.len 1)
  for tag in tags
    row.put(side_name(names.handle tag))
  return row.finish()
```

Here the bytes `[32, 8, 32]` produce `("Right", "Left", "Right")`.
Both occurrences of `"Right"` use the same string object. To reuse
names across calls, keep the result of `make_names()` with the
binding and pass its handle to `side_name`.
A missing tag refuses with no Python exception. A failed tuple read preserves
the Python exception. Keep the tuple alive through the call and release it
under the GIL in its creating interpreter.

## Own native storage in an anonymous capsule

Add `cpython@1/capsule.vive` to the grant for `objects.vive` and map the
capsule module to `Python.h` in `native.headers`. Hold the GIL for
construction, access and final release.
`py_storage(size)` returns a `PyRef` to a capsule owning `size` zeroed bytes.
`py_capsule_address(owner.handle)` borrows the pointer while the owner lives.
The getter expects an anonymous capsule. The storage destructor uses the
current name and releases the current pointer with `PyMem_Free`.

On CPython 3.12+, `py_capsule(pointer, release)` wraps an allocation
held by the caller. Supply a non-null data pointer and the address of a
native `void (*)(void *)` function. Success transfers ownership to the
capsule. On refusal the caller still owns the allocation.

The destructor uses the current name to look up the pointer. If the
context is non-null, it calls that function with the pointer. A consumer
that replaces the pointer or context must account for the displaced
allocation. Keep the callback code loaded until the last capsule is
released. A pending exception survives the call.

```vive
import cpython (py_capsule, py_detach, py_storage)

pub fn allocate_ticket(size:word):word => py_detach(py_storage(size))
pub fn adoption(pointer release:word):word => py_detach(py_capsule(pointer release))
```

## Store a mobile Surface value in a capsule

The [extension](../../../python/examples/cpython/extension.vive) keeps
the last argument in a typed capsule and releases each previous value.

On CPython 3.12+, also grant `region:cpython@1/capsule.vive`.
`py_move_capsule<T>` transfers its value on success and returns a
`PyCapsule<T>`. The allocation respects the value’s alignment. The
finalizer drops the value, then frees its backing storage. On refusal
the value stays live. Native allocation refusal leaves the current
error indicator intact. CPython reports errors from capsule creation.

```vive
import cpython (py_detach_capsule, py_move_capsule, py_retain)

pub fn own(item:word):word
  value := py_retain(item)
  if try invoke py_move_capsule value capsule
    return py_detach_capsule(move capsule)
  drop value
  fail
```

While the capsule still owns its original payload and the caller has
exclusive access, `capsule.replace(move incoming)` replaces it with
another value of the same type without allocating. The replacement
becomes visible before the old value is dropped. This call consumes
`incoming` on both exits. For a borrowed Python handle, use
`capsule.owner.handle`. `py_detach_capsule(move capsule)` returns a
new Python reference with the same lifetime as the native allocation.
