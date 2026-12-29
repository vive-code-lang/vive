# Use Vive from Python

Use the `vive-compiler` wheel to run a standalone program, build packages
that combine Surface and Core, or generate C for a host application. The distribution
installs the `vive` Python module, a compiler executable, the Core standard
library and the native runtime. Checking and C generation work offline with
the wheel alone. To compile a native library, install Clang and a linker.

For a host that passes live Python objects to native Vive code, see
[CPython object ownership](../core/packages/cpython/README.md).
To build and import a module written in Surface, run this from the repository
root with the wheel and CPython 3.12+ development headers installed.

```python
import vive
vive.build_extension("python/examples/cpython", "objects.so")
import objects
assert objects.Box(21).apply(lambda box: box() * 2) == 42
```

The [extension guide](../core/packages/cpython/README.md#define-an-importable-extension)
also covers incremental migration of an existing native module and
[optional NumPy support](../core/packages/numpy/README.md).

## Install the compiler

Choose a successful [wheel build](https://github.com/vive-code-lang/vive/actions/workflows/wheels.yml)
for the revision you need. Download the artifact for the **machine that runs
the compiler**. The choices are `linux_x86_64`, `linux_aarch64` and
`macosx_15_0_arm64` (Apple Silicon, macOS 15 or later). You can also
[build the wheel from source](#build-and-test-the-wheel).

In a fresh working directory, unpack the selected artifact into `wheels/`.
Use Python 3.11 or later. Run the examples below from this directory with
the environment active.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install --no-index --pre --find-links=wheels vive-compiler
python -m vive --version
```

A preview such as `1.0.0.dev523+g...` identifies the draft and Git
revision. It does not satisfy `vive-compiler==1.0.0`. Use a fresh
environment: a wheel from an earlier preview labelled `1.0.0+g...`
sorts above every development release. If you must replace one in place,
install the selected wheel path with `--no-index --force-reinstall`.

`min_compiler` compares the numeric compiler interface version, not the
Python package version. Keep `min_compiler = "1.0.0"` for that interface.
Review `vive deps DIR` before renewing an SDK pin with `vive lock DIR`.
Run `vive check DIR --locked`, `vive build DIR --locked` and
`vive test DIR --locked` against the same selection.

The installed
`vive` command and `python -m vive` accept the same arguments. Use
`python -m vive package --help` for the [package commands](../core/design/packages.md).
When scripting repeated commands, use `python -I -m vive`. Isolated mode
keeps project modules off Python's search path and lets the package and
editor drivers reuse that interpreter.

## Run a standalone program

Save this function in `choice.vive`.

```vive
pub type Count = range<0,100>
pub fn choose(first:bool, x y:Count):Count
  return if first then x else y
```

`x y:Count` accepts values from 0 through 100. The function
returns `x` when `first` is true and `y` otherwise. Use `--entry`
and pass the values in declaration order after `--inputs`.

```sh
vive check choice.vive
vive run choice.vive --entry choose --inputs false 34 52
```

The call returns `{"status":"ok","result":52}`. To compile an executable with
those inputs fixed, run the following commands. The executable reports `52`
in `rows[0].word`.

```sh
vive build choice.vive --entry choose --inputs false 34 52 -o choice
./choice
```

`vive run choice.vive choose false 34 52` is the short form. Omit the
procedure and arguments to run `main`. Use `vive ssa FILE PROCEDURE`
to inspect the checked graph.
[Surface build and export](../surface/BUILDING.md) covers call and input
forms. Run `vive --help` for commands available in the wheel.

## Compare native and Reference results

The [optimizer probe](../core/tools/optimizer.md#reproduce-a-wrong-result)
runs the checked procedure in Reference, compiles a C caller and compares
both results. For the example above, verify `match` and the expected
`reference.result` of 52.

```sh
vive opt probe choice.vive choose -- false 34 52
vive coverage choice.vive --typing
vive coverage choice.vive choose --waits
```

The compiled checks report `typing.status` for declared types and `status`
for interaction progress. Read the assumptions and any `firstUnsupported`
entry. These two file queries work without Lean. Project queries and full
[proof reports](../core/design/checked-declarations.md#check-proof-coverage)
use the checkout’s separate `viveCoverage` reader.

## Inspect, edit and export a function

Point your editor at `vive lsp` for diagnostics, navigation and completions.
For a package, use `vive lsp --project DIR`. The server uses the wheel's
Python environment to resolve the manifest. To try an expression at a
`??name` marker without saving an edit, run `vive holes FILE --fill name EXPRESSION`.
See [editor setup and typed holes](../editors/vive/README.md).

Use `vive context choice.vive --entry choose --format auto` to see the
checked function in context. For a [checked edit](../surface/EDITING.md),
run `vive edit inspect choice.vive --entry choose`. Supply its revision
and a new body in `vive edit apply choice.vive --entry choose --expect REV --body-file BODY`.

On Linux, build a [callable shared library](../surface/BUILDING.md#build-a-callable-linux-library)
in a new directory.

```sh
vive build-lib choice.vive --entry choose --export-name vive_choose -o choice-lib
```

Include `choice-lib/vive_choose.h` and link `choice-lib/libvive.so`.
To emit several Core files and source maps together, use `vive emit-core-exports`.
Use `vive core-api` to inspect their physical declarations. Install Git
for the source revisions used by `context`, `edit`, `emit-core-exports`
and `build-lib`. The external `--lake` and `--core-query` options
require a source checkout.

## Send several file requests

Use `vive serve` to keep the frontend open for newline-delimited JSON.
Read each reply before deciding whether a call succeeded. An invalid
request returns `error` and leaves the session open. Close stdin to finish.

```sh
printf '%s\n' \
  '{"operation":"run","path":"std.search","entry":"lower_bound","inputs":["span:1,3,6",3],"observationOnly":true}' \
  '{"operation":"run","path":"std.search","entry":"lower_bound","inputs":["span:1,3,6",4],"observationOnly":true}' \
  | vive serve
```

The two `result.observation.result` fields are 1 and 2. Use `vive request`
for one request. See the [frontend protocol](../surface/BUILDING.md#call-the-frontend-from-a-tool)
for generated text, maps and diagnostics.

## Look up a call

Query a standard module by its dotted name. Quoted file imports resolve
beside their caller. `build`, `emit-core` and `emit-core-export`
keep the same library selection when the output
directory changes. Keep the selected sources available to compile emitted Core.

```sh
vive signature std.byte_translate --entry byte_lookup_rows
vive signature std.fold --entry ViewFold
```

The first JSON report includes parameter modes, outcomes and the call
`byte_lookup_rows(src, table, width, rows, count, pitch, dst)`.
An ordinary call propagates refusal to the active handler.
The second lists `ViewFold` under `templates`. It shows the required
arguments for `instantiate ViewFold(name, Item, State, combine)` and the
default group width. [Try it on a row](../core/std/README.md#reduce-a-view-to-one-value).

Use the dotted name for a [standard module](../core/std/README.md).
`vive signature std.search --entry lower_bound` shows its span, key and
result. The command and `import std.search` both use the installed
library. An explicit path such as `./std/search.vive` selects a local
file. Try `vive run std.search lower_bound span:1,3,6 4`.

In [a package](../core/design/packages.md#select-standard-modules),
select `"search"` in `std.modules` and keep `import std.search`.
The installed wheel supplies the same declarations as the checkout.

Omit `--entry` to list visible signatures. Pass an unfinished framed file
to see the names it imports. For a package, pass its directory or `.vpkg`
archive. Use the qualified name of a public procedure or the plain name
of a published fragment, family or input group.

Once the file typechecks, ask the compiler to shorten a call.

```sh
cat > decode.vive <<'VIVE'
import std.byte_translate (byte_lookup_rows)
places: word
pub record Grid width:u8 rows count:u32 pitch
pub fn decode src table:bytes shape:&Grid dst:mutbytes
  byte_lookup_rows(src, table, shape.width, shape.rows, shape.count, shape.pitch, dst)
VIVE
vive inspect decode.vive decode line:5 --shorten
```

Look for `byte_lookup_rows(src, table, ..shape, dst)` under
`shorter.trial.line`. The range supplies four fields from `shape`.
The two byte inputs and the destination stay explicit.
Vive offers the edit only if the checked frame and
instructions stay the same. The [inspection command](../core/design/checked-declarations.md#inspect-a-call)
also accepts your own replacement with `--try LINE` and leaves the file alone.

## Build a library

Create a `packet/` directory. Save this function as `packet/reader.vive`.
It borrows the input bytes and tries to read a four-byte little-endian
integer at the given byte offset. The `?` on the read returns through the
error exit if the requested span extends past the input.

```vive
pub fn read(input:bytes, offset:word) -> value:word
  bytes.read value input offset u32le ?
```

Save this manifest as `packet/vive.toml`. Its export binds the procedure
`read` to the C symbol `vive_read`.

```toml
[package]
language = "1"
name = "packet"
version = "1"
sources = ["reader.vive"]

[exports]
read = "vive_read"

[native]
signatures = "packet_api"
```

Run `python -m vive check packet/reader.vive` to check the procedure. Run
the following in Python to compile the package and call it from the same
process.

```python
import ctypes as C
import vive
from vive.ffi import Bindings

report = vive.build("packet", "packet.so", header="packet.h", cc="clang")
api = Bindings(C.CDLL("./packet.so"), "packet_api")
read = api.bind("vive_read")

data = bytearray([1, 2, 0, 0])
span = (C.c_uint8 * len(data)).from_buffer(data)
value = C.c_uint64()
if read(span, len(span), 0, C.byref(value)):
    print(value.value)
print(read(span, len(span), 1, C.byref(value)))
```

```text
513
False
```

The native function borrows
the original `bytearray` for the duration of each call. Offset 0 yields
1 + 2 × 256. Offset 1 leaves only three bytes, so the call returns false.
Consume the output word only on success.

`Bindings` reads the [C signatures](../core/design/packages.md#read-function-signatures-from-a-library)
from the loaded library. `api.signatures["vive_read"]` lists the C return type
followed by the argument types in `packet.h`. Bind once and reuse the returned
`ctypes` function. By default, `CDLL` releases the GIL during the call and
`PyDLL` holds it. To choose per function, pass `release_gil=True` or
`release_gil=False` to `bind`.

The binding preserves integer widths, including floating-point bit patterns
carried as integers. Raw pointers use `c_void_p`. Supply correctly sized and
aligned storage, keep it alive and respect the borrow and ownership rules
in the header. For `edit pos:word`, pass `C.byref(pos)` with `pos = C.c_uint64(0)`.
Read `pos.value` on either exit. Use the exact C spelling to specify a stricter pointer
type or the layout of a by-value record.

```python
api = Bindings(C.CDLL("./packet.so"), "packet_api",
               types={"uint64_t *": C.POINTER(C.c_uint64)})
```

For a plain `repr C` product, use the layout from the same library. Add
these declarations to `packet/reader.vive` and `same = "vive_same"` under
`[exports]`.

```vive
pub record Pair repr C tag:u32 value:word derive copy forget
pub fn same(x:Pair) -> result:Pair => x
```

```python
vive.build("packet", "pairs.so", cc="clang")
api = Bindings(C.CDLL("./pairs.so"), "packet_api")
Pair = api.ctype("vv_obj_Pair")
out = Pair()
assert api.bind("vive_same")(Pair(3, 1 << 48), C.byref(out))
assert (out.field_tag, out.field_value) == (3, 1 << 48)
```

Member names match the header. A source member named `from_param` uses
`field_from_param` in Python so `ctypes` can still convert arguments.
Nested products share their generated
`ctypes.Structure` classes within `api`. A fixed array stores its elements
in `.data`. To use a custom layout, pass `types={"vv_obj_Pair": Pair}`
to `Bindings`. This also sets the type of a nested `Pair`. Products with
an explicit alignment greater than one need a matching custom layout.
Pointers have their own spellings. To override just one argument, set
the function's `argtypes` before the first call.

If the package re-exports `Pair as Reading`, use `vv_obj_Reading`.
For a type with several public names, `api.signatures` uses the first
one in alphabetical order. `api.ctype` returns the same class under
each public name for that type. A custom layout under any one name
applies to the others. You can also pass any public name of an owner
or snapshot to `api.owner`.

To return a struct, add `value_roots = ["vive_read"]` under `[native]`
and build again. In a fresh process, load the new library and call with
just the inputs. `Bindings` constructs the result type from the library.

```python
import ctypes as C
from vive.ffi import Bindings

read = Bindings(C.CDLL("./packet.so"), "packet_api").bind("vive_read")
reply = read((C.c_uint8 * 4)(1, 2, 0, 0), 4, 0)
assert reply.ok and reply.out_value == 513
```

If the declaration returns values on refusal, check `reply.refused` before
reading them. Faults and input rejection clear both flags. A product
inside the result uses the same layout as a by-value argument.

For a [snapshot result](../core/tools/native.md#borrow-a-result-on-either-exit-from-c),
the library supplies the carrier’s size, alignment and readiness offset.
On refusal, pass `C.byref(reply.out_reason)` to a typed consumer. A take can
clear `reply.out_reason.ready`. The payload stays opaque in Python.

For alignment above eight bytes or to inspect the payload directly, register
the whole carrier, for example `types={"vv_snapshot_Missing": Missing}`.
Match the header’s `value` field and trailing `uint8_t ready`. Only a ready
snapshot has a readable value.

To borrow a slice or window, add
[`packet` and its `BE16` alias](../surface/spec/examples/observations.vive)
to `packet/reader.vive`. Add `packet = "vive_packet"` under `[exports]`.
The default interface writes a descriptor on success.

```python
import ctypes as C
import vive
from vive.ffi import Bindings, View

vive.build("packet", "loans.so", cc="clang")
packet = Bindings(C.CDLL("./loans.so"), "packet_api").bind("vive_packet")
data = (C.c_uint8 * 5)(0, 3, 65, 0, 66)
pos = C.c_uint64(0)
body = View()
assert packet(data, len(data), C.byref(pos), C.byref(body))
assert body.data == C.addressof(data) + 2 and pos.value == 5
saved = C.string_at(body.data, body.len)
assert saved == b"A\0B"
```

If you include `vive_packet` in `value_roots`, call
`reply = packet(data, len(data), C.byref(pos))` and read
`reply.out_body` when `reply.ok` is true. Window and slice fields are
`View` objects. A reference field holds the address of the borrowed value.

`View` holds an address and a count. For `bytes` or `mutbytes`, the count
is in bytes. For `T[]`, `view<T>` or `mutview<T>`, it is in elements.
The descriptor keeps no Python object alive. Keep the lender alive and
unchanged while using a shared view. Access a mutable interval exclusively
through the view. Here `saved` owns a copy of the selected bytes.

The [binding module](vive/ffi.py) uses only the Python standard library.
To deploy without the compiler, copy the installed `vive.ffi.__file__`
to `vive_ffi.py` in your application at build time. Ship it with your
native library and the [distribution notices](../docs/licensing.md).
On the host, use `from vive_ffi import Bindings`. The library supplies
its own signatures and owner layouts.

Use `kind="static"` and an archive filename for a static library. Pass
`cflags=("-ffp-contract=off",)` to disable implicit FP contraction with
Clang or GCC. Each entry is one compiler argument, in order, just like
repeating `--cflag=...` on the CLI. The native object cache includes
these flags, even when seeded from another checkout. Pass
`cache=...` to choose where the package driver stores reusable work.
`report["objects"]` lists the objects compiled during this build. Repeating
the build with the same inputs and cache yields an empty list. For a larger
example, the [installed-wheel test](smoke.py) calls an export from a
[mixed Surface and Core package](../core/tests/integration/packages/mixed/vive.toml).

## Implement a dynamic interface

In the packet example, add the following declarations alongside `Pair`.
Add `measure = "vive_measure"` under `[exports]` and
`trust = ["packet@1/reader.vive"]` under `[native]` to allow the foreign call.

```vive
pub interface Scale
  fn scale(self:&Self, pair:Pair) -> amount:word
pub dynamic Port = Scale
pub fn measure(port:&Port, pair:Pair) -> amount:word
  return port.scale(pair)
```

```python
vive.build("packet", "scale.so", cc="clang")
api = Bindings(C.CDLL("./scale.so"), "packet_api")
Pair = api.ctype("vv_obj_Pair")
Port = api.ctype("vv_obj_Port")
Table = api.ctype("vv_table_vv_obj_Port")
Scale = dict(Table._fields_)["call_scale"]

@Scale
def scale(state, pair, out):
    out[0] = pair.field_tag * pair.field_value
    return True

table = Table(scale)
port = Port(None, C.addressof(table))
out = C.c_uint64()
assert api.bind("vive_measure")(C.byref(port), Pair(7, 23), C.byref(out))
assert out.value == 161
```

Keep the table, callbacks and state alive for every call. Follow the C
method's borrowing and ownership rules. Write the outputs required by the
chosen exit and return `True` for success or `False` for refusal. Handle
Python exceptions inside the callback. When the pointee has a known layout,
callbacks receive a typed `ctypes` pointer. Opaque pointers are addresses.
A method that takes an owner receives a record with `store` and `drop`
fields. Before returning, even on refusal, call `arg.drop(arg.store)`
unless you moved the value into another owner. The store address expires
when the callback returns. The disposer follows the library handle’s
GIL convention. Use a public typedef such as `vv_take_Ticket` with
`api.ctype` or `types` to look up or override its transfer layout.
Use `types` for missing by-value types.

## Keep a Vive value between calls

In `palette/lib.vive`, let a palette own its colors and lend them to a reader.

```vive
import std.owned_vector (vector_push)
pub record Colors data:buffer<u32>
pub record Palette colors:Colors
pub fn create() -> p:Palette => .(..0)
pub fn add(edit p:Palette, val color:u32)
  vector_push(edit p.colors.data, move color)
pub fn borrow(p:&Palette) -> c:&Colors@p => &p.colors
pub fn count(c:&Colors) -> n:word => c.data.len
```

In `palette/vive.toml`, select the vector library and export the operations.

```toml
[package]
language = "1"
name = "palette"
version = "1"
[dependencies]
std = { modules = ["owned_vector"] }
[exports]
create = "vive_create"
add = "vive_add"
borrow = "vive_borrow"
count = "vive_count"
[native]
signatures = "palette_api"
```

Pass the owner directly where Vive expects `&Palette`. To receive
`&Colors@p`, pass a `Reader` by reference. Then pass it by value to
any function that takes `&Colors`.

```python
import ctypes as C
import vive
from vive.ffi import Bindings, Reader

vive.build("palette", "palette.so")
api = Bindings(C.CDLL("./palette.so"), "palette_api")
create, add = map(api.bind, ("vive_create", "vive_add"))
borrow, count = map(api.bind, ("vive_borrow", "vive_count"))
n = C.c_uint64()
with api.owner("Palette") as p:
    if not (create(p) and add(p, 0xabcdef)):
        raise RuntimeError("palette operation failed")
    colors = Reader()
    if not (borrow(p, C.byref(colors)) and count(colors, C.byref(n))):
        raise RuntimeError("could not read colors")
    print(n.value)  # 1
```

`api.owner_types` lists the names you can allocate. Here only `Palette`
needs an owner. Each scope keeps the library loaded and the record at
a fixed address. Its layout comes from that build.
On exit, including an exception, the binding calls
the record’s disposer if it still owns a value. A `take` can transfer
that value to Vive. Check `p.live` after the call to see if the owner
still holds a value. A `False` status can mean a guard returned the
value or a fault released it. See [how each exit affects ownership](../core/design/packages.md#give-the-owner-back-to-vive).

Use the same scope for a [copyable opaque snapshot](../core/design/packages.md#keep-a-value-after-its-store-changes).
For example, `with api.owner("Summary") as info:` starts with a vacant
snapshot. Pass `info` as the result of a producer and then as the input
to a reader. `info.live` tracks whether the carrier holds a value.
The snapshot has no disposer and can outlive its source.
See the [palette example](smoke.py) for a snapshot that survives release
of the original palette.

A `Reader` holds [two pointers](../core/design/packages.md#read-a-field-without-creating-another-owner).
It does not keep the owner alive. Finish using all borrowed results
before editing, transferring or closing their owner. The Python binding
cannot track retained references or prevent concurrent calls on the same address.

## Inspect a loop

```sh
python -m vive loops packet/reader.vive read --json
python -m vive package loops packet --entry read
```

The first command shows how Vive would optimize a standalone export.
The second plans all exports, then reports the selected export's compilation
units, imported helpers, external calls and loop plans. Use this form if the
manifest supplies imports. A public helper may get its own unit even when
it has no entry in `[exports]`. An unmarked `fn` stays local to its file.
The native compiler still chooses which calls to inline and which loops
to vectorize.

## Generate C for an existing build

If your build already supplies the runtime, use `vive.export` to select
procedures from one Core file. Map each procedure to an ASCII C identifier
starting with `vive_`. For the packet reader, the call writes `vive_read.c`
and `vive_read.abi.h` to `raw/`.

```python
import vive

api = vive.export("packet/reader.vive", {"read": "vive_read"}, "raw")
print(api["exports"][0]["declaration"])
```

```c
bool vive_read(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);
```

For a package, `vive.export_package("packet", "raw-package")` writes the
units reachable from the manifest exports and `package.h`. Repeating
the call removes obsolete files marked as generated. Read the C
filenames from `units` and the required runtime filenames from `runtime`. Both
export APIs report the transitive inputs in `sources`. For packages,
this includes the paths used to reach each manifest and its resolved path.
If `packet/` or a dependency is a symlink, switching to another checkout
triggers a [live rebuild](#rebuild-on-edits-with-ninja). C generation needs
source for every reachable worker. A dependency available only as a
prebuilt object can participate in a native library build.

When several exports use the same public C type, the header declares it
once before the first use. A declaration inside a conditional only
applies within that condition. Split inline headers can each be included
on their own.

In C++17 or later, define `VIVE_CPP_NAMES` before including a package
header to use [nominal type aliases and scoped enums](../core/design/packages.md#use-source-names-in-c).
C++20 owner and snapshot aliases also require `VIVE_CPP_SPANS`.

Each field of a `repr C` product has one C member. For a field named
`width`, the default `"qualified"` spelling is `item.field_width`.
Set `members = "source"` under `[native]` to use `item.width` in C and
C++. Workers, importing packages and packed archives share the declaring
package's spelling.

C and C++ keywords, all-capital names such as `UINT64_MAX`, names ending
in `_t`, numbered names such as `f0` and the prefixes `field_`, `vv_`,
`VV_` and `VIVE_` keep the `field_` prefix. A product containing `signed` and `field_signed`
therefore has distinct members `field_signed` and `field_field_signed`.
Punctuation uses the existing C component escape. If the qualified name
contains a double underscore reserved by C++, the spelling is `field_0`
followed by each character's hexadecimal code point prefixed with `x`.
Source members occupy the ordinary host identifier namespace, where
object-like macros also expand inside member accesses.

For a package with inline exports, set `split_headers = true` under
`[native]` in `vive.toml` to get one inline header per declaring source file. This
applies to `vive.export_package`, `vive.stage` and `vive_generate`.

- Put `package-decls.h` in a precompiled header for all declarations and
  code macros. Changing an inline body alone leaves this file untouched.
- Include `inline/reader.h` in a C or C++ file that uses inline exports
  from `reader.vive`. It includes the declarations first. Subdirectories
  are preserved. Dependency sources live under `inline/@name@version/`.
  Special characters are percent-encoded. A basename shared with a
  runtime header gets an `@` prefix.
- Keep using `package.h` to include everything. Distribute the headers together.

The library header from `vive.build` remains self-contained.

`vive.runtime` is the directory for runtime headers and sources.
`vive.compiler` is the executable path. To write one C unit to stdout, run
`python -m vive export packet/reader.vive read vive_read`. See the
[native manual](../core/tools/native.md) for foreign providers and link options.

If a compiler command fails, `vive.build`, `vive.export_package` and
`vive.export` raise `subprocess.CalledProcessError`. The traceback includes
the compiler's diagnostic as an exception note. If you catch the exception,
read `error.stderr` for the full diagnostic and `error.returncode` for the
exit status.

## Stage sources for a C or C++ build

Staging collects the generated C, headers, required runtime files,
`LICENSE`, `NOTICE` and a relocatable `sources.cmake` in one directory.
The version and notices come from the wheel that supplies the imported
`vive` module. Keep the matching `vive_compiler-*.dist-info`
directory beside `vive/` when moving an installation.

By default, package staging keeps a separate SQLite database for each manifest
and compiler path under `$XDG_CACHE_HOME/vive/packages` (by default
`~/.cache/vive/packages`). Use the same wheel installation and cache
for checkouts that share work. With `python -I`, staging runs the package
driver in the same isolated interpreter and reads its report directly.
The CMake function `vive_generate` uses this mode.

```sh
python -I -m vive.stage packet generated --timings base.json
python -I -m vive.stage next/packet next/generated --seed-from packet --timings next.json
python -I -m vive.stage trial/packet trial/generated --reuse-from next/packet --timings trial.json
```

To build a library directly, call
`vive.build("next/packet", "packet.so", seed_from="packet")` or run
`vive package build next/packet --seed-from packet -o packet.so`.
For a disposable native build, use
`vive.build("trial/packet", "trial/packet.so", header="trial/packet.h", reuse_from="packet")`
or run `vive package build trial/packet --reuse-from packet -o trial/packet.so --header trial/packet.h`.
Object and library reuse depends on the native compiler, target, flags and
resolved inputs. Workers with package-local headers recompile after a move.

Use `seed_from="packet"` in `vive.build` or `vive.export_package` to initialize an empty
cache from a complete [baseline snapshot](../core/design/packages.md#what-the-compiler-reuses).
The checkout saves its own changes and can seed further work. A populated
checkout uses its local cache. For a disposable trial, pass
`reuse_from="next/packet"` to either API. The trial reads its own sources,
publishes the requested outputs and discards its cache updates. A missing
seed still allows a cold build. Choose only one option per invocation.

To retain the last successful build across successive checkouts, pass the
same `cache_key="worker"` to `vive.build` or `vive.export_package`. The stage
and package commands accept `--cache-key worker`. For example, each build
in this loop uses its own sources and output directory.

```python
for project in checkouts:
    vive.build(project, project / "packet.so", cache_key="worker")
```

A key selects one writable cache for a package name and version under the
same cache directory and compiler identity. Two installations of the same
released wheel can share the key. Release reuse assumes the installed
wheel is unmodified. Its version, revision and platform tag
identify the bundled compiler. The driver records file stamps per
installation and still checks the project and its dependencies. Use a
development wheel or source checkout for a custom compiler.

Native reuse also depends on the C compiler and its file stamp, target,
flags and provider inputs. Debug information and provider headers keep
native objects tied to the SDK path. With an explicit `-march=native`,
`-mcpu=native` or `-mtune=native`, Vive reuses native builds only within
the same boot session. It rebuilds them after a reboot or if the session
cannot be identified. Moving a cache to another machine can still save
admission and planning.

`seed_from` can initialize a key from a checkout's ordinary cache.
Omit `reuse_from` when using a key. Distinct keys keep independent histories.

When a seed is requested, `seed_status` reports `copied`, `local`, `read` or
`missing`. The time to open the store and copy any snapshot is
`seed_seconds`, included in `check_seconds`.
The timing report for a saved checkout gives its `cache_entry` subdirectory
under `vive/packages`. Once all builders and readers have stopped, delete
that subdirectory to free the copy or remove `vive/packages` to clear all
package caches. Leave the staged sources in place.

To compile unchanged sources with two
C compilers, stage once and build the same generated C with both.
[Ship that directory to another machine](#ship-the-staged-directory) or
[regenerate it during development](#rebuild-on-edits-with-ninja).

To measure staging, add `--timings stage.json` to `python -m vive.stage`
or `vive_generate`. The report gives wall time, CPU time across the driver
and its children, and the number of C units. For packages it also reports
how many procedures were checked and how many units were planned and
rendered. `plan_workers` counts the concrete workers examined across
all link plans, including any repeated visits. An edit that renders one
unit can still reach many callees. `wait_seconds` measures time spent
waiting for another process to generate C for the same project.
The three phase times are wall times
and exclude that wait. The remaining wall time
includes cache access and writing the staged files. C and C++ compilation
and linking happen later. Compare a cold run, an unchanged run and a run
after a source edit to see what work the cache avoids.

Save this client as `main.cc` beside `packet/`. It calls the same export
as the Python client.

```cpp
#include "package.h"
#include <iostream>

int main() {
    uint8_t data[] = {1, 2, 0, 0};
    uint64_t value;
    if (!vive_read(data, sizeof data, 0, &value)) return 1;
    std::cout << value << '\n';
}
```

Save this `CMakeLists.txt` beside `main.cc`. With `VIVE_MODULE` set, CMake
runs the wheel's generator during configuration. The default reads the
source list from a staged directory. Both paths compile the Vive units
as C11 and link them into the C++ client.

For repeated calls, the same header can [reuse range checks or bind
stable storage once](../core/design/packages.md#reuse-range-checks-across-c-calls).

```cmake
cmake_minimum_required(VERSION 3.19)
project(packet_client LANGUAGES C CXX)
if(VIVE_MODULE)
  include("${VIVE_MODULE}")
  vive_generate(packet generated)
else()
  include("${CMAKE_CURRENT_SOURCE_DIR}/generated/sources.cmake")
endif()
add_executable(client main.cc ${VIVE_SOURCES} ${VIVE_RUNTIME_SOURCES})
target_include_directories(client PRIVATE ${VIVE_INCLUDE_DIRS})
target_compile_features(client PRIVATE c_std_11)
target_compile_options(client PRIVATE -fno-fast-math -ffp-contract=off)
find_package(Threads REQUIRED)
target_link_libraries(client PRIVATE Threads::Threads m)
```

### Select CPU variants in a native build

On Linux x86-64 with Clang or GCC, add the following after loading the
source list to build an AVX2 variant alongside the baseline.

```cmake
set_source_files_properties(${VIVE_SOURCES} PROPERTIES
  COMPILE_DEFINITIONS [=[VIVE_TARGET_CLONES="avx2"]=])
```

Keep the compiler flags compatible with the oldest CPU you support.
The C compiler emits a resolver that selects a variant on the host.
A separately compiled package worker owns its variants, so callers keep
the same ABI. An optimized build inlines eligible root bodies into those
variants. A loop helper that stays out of line in the same C file can
use the requested targets too, even if several call sites share it.

Leave `VIVE_TARGET_CLONES` undefined for a single build. Defining
`VIVE_DISABLE_ASM` also disables cloning. Other targets and linkers may
lack resolver support. Compare executable size and runtime on representative
inputs before enabling variants for a group of workers.

To specialize only the workers defined by one package file, use the
source properties in the directory that included the fragment.

```cmake
foreach(unit IN LISTS VIVE_SOURCES)
  get_source_file_property(package "${unit}" VIVE_PACKAGE)
  get_source_file_property(origin "${unit}" VIVE_ORIGIN)
  if(package STREQUAL "packet@1" AND origin STREQUAL "reader.vive")
    set_property(SOURCE "${unit}" APPEND PROPERTY COMPILE_DEFINITIONS
                 [=[VIVE_TARGET_CLONES="avx2"]=])
  endif()
endforeach()
```

For packages, `VIVE_SOURCES` orders units by package, defining source file
and linkage symbol. This keeps workers from the same file together in the
link inputs. Each filename depends only on the unit's linkage symbol.

The package emission report maps each worker filename to its `package`,
relative `path` and source `procedure` in `origins`. Inlined helpers
share the worker's flags. Forwarding wrappers and runtime files have no
worker origin.

To select one procedure for a profiling build, use its source name.
This selects all units rooted at that declaration, including specializations.
For example, the [packet policy](../core/tests/integration/packages/mixed/policy.vive)
implements `packet.valid`.

```cmake
foreach(unit IN LISTS VIVE_SOURCES)
  get_source_file_property(package "${unit}" VIVE_PACKAGE)
  get_source_file_property(path "${unit}" VIVE_ORIGIN)
  get_source_file_property(proc "${unit}" VIVE_PROCEDURE)
  if(package STREQUAL "packets@1" AND "${path}#${proc}" STREQUAL "policy.vive#packet.valid")
    set_property(SOURCE "${unit}" APPEND PROPERTY COMPILE_OPTIONS ${profile_flags})
  endif()
endforeach()
```

Several exports that share a disposer can live in one C file. To find
that file regardless of which worker comes first, read `VIVE_EXPORTS`
and test `if("vive_packet_accept" IN_LIST exports)`. It lists the
public entry symbols in the unit. This works for forwarding wrappers
and standalone exports too. A private implementation of the same
procedure has no such entry. The package report calls this mapping
`unit_exports`.

Set `profile_flags` and any required link flags in the consuming project.
For profile-guided optimization, train on representative inputs, then
rebuild with the collected profile and check workloads outside that sample.
The source properties leave code generation and link order unchanged.

For aligned scratch buffers, set
`target_compile_definitions(client PRIVATE VIVE_PAYLOAD_ALIGNMENT=64)`
on the target compiling the generated C. See [fresh payload alignment](../core/tests/integration/allocators/README.md#align-a-fresh-payload)
for the allocation and resize rules.

### Ship the staged directory

On the machine with the wheel, stage the package.

```sh
python -m vive.stage packet generated
```

Copy `generated/`, `main.cc` and `CMakeLists.txt` together. On the receiving
machine, run these commands from the directory containing the copies. This
step uses CMake 3.19+ and the C and C++ toolchain. The client prints `513`.

```sh
cmake -S . -B build -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++
cmake --build build
./build/client
```

For a standalone file, use
`python -m vive.stage packet/reader.vive generated-file read=vive_read`
and include `vive_read.abi.h` in the caller. For either form, compile the
units listed by the fragment. Files from an earlier generation can remain
in the directory. Supply the foreign functions your program uses and
compile each runtime source once when combining groups from one compiler.
Keep C++ precompiled headers off the C units.

For the [C++20 adapters](../core/design/packages.md#read-a-field-without-creating-another-owner),
define `VIVE_CPP_SPANS` on your CMake target. This also applies it
when the compiler creates a precompiled header. A definition inside
a source file comes too late if the header already includes the
package declarations.

```cmake
target_compile_features(client PRIVATE cxx_std_20)
target_compile_definitions(client PRIVATE "$<$<COMPILE_LANGUAGE:CXX>:VIVE_CPP_SPANS>")
```

### Rebuild on edits with Ninja

Install Ninja on the development machine. It detects edits within the
same second, which some Make versions miss. With the wheel environment
active, configure the same client in a separate build directory.

```sh
cmake -S . -B live -G Ninja \
  -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ \
  -DVIVE_MODULE="$(python -I -c 'import vive; print(vive.cmake)')" \
  -DPython3_EXECUTABLE="$(python -I -c 'import sys; print(sys.executable)')"
cmake --build live
./live/client
```

Change `u32le` to `u16be` in `packet/reader.vive` and rerun
`cmake --build live`. The client now prints `258` because it reads the
first two bytes in big-endian order. The generator tracks the compiler
and transitive inputs. On a change CMake refreshes the source list before
scheduling compilation, so package edits can add or remove workers.
Staging preserves timestamps for unchanged files.

`vive_generate` resolves its input relative to the source directory and its
output relative to the build directory. A directory selects its manifest
even if its name ends in `.vive`. To select a single procedure, use
`vive_generate(packet/reader.vive generated read=vive_read)` and include
`vive_read.abi.h`. For a handwritten Ninja rule, add `--depfile packet.d`
to `python -m vive.stage`. The depfile targets `OUTPUT/sources.cmake` and
belongs on the generator machine. Declare the generated C and headers as
additional outputs and use `restat = 1`.

An explicit relative import can point to a symlink. CMake and Ninja
watch each destination and
the directory containing the link. Relative targets follow directory
links before resolving `..`. Switching to an older destination still
refreshes the generated code.

## Build and test the wheel

From the repository root in a clean checkout, install the
[pinned Core toolchain](../core/README.md#try-it) and use Python 3.11+.
Set `VIVE_BENCH_LAKE` to select a Lake executable. The smoke test needs
Clang, a C++20 compiler, CMake 3.19+ and Ninja.

```sh
scratch=$(mktemp -d)
python3 -m pip wheel --no-deps ./python -w "$scratch/wheels"
python3 -m venv "$scratch/test"
"$scratch/test/bin/python" -m pip install --no-index --pre --find-links="$scratch/wheels" vive-compiler
CC=clang "$scratch/test/bin/python" -I python/smoke.py
CC=clang CXX=clang++ "$scratch/test/bin/python" -I scripts/check_agent_guide.py --installed
```

The [smoke test](smoke.py) checks the preview identity, runs a locked
project and verifies that changing the selected SDK modules blocks
checking, building and testing until the lock is renewed.
It also builds a package twice and calls it with borrowed
bytes. It runs the [unchanged map caller](../core/tests/integration/compatibility/1.0/map.vive)
with the bundled standard library, then packs it with a byte-order client.
It removes the sources and replays the archive with a fresh cache, including
the map’s duplicate offers and missing-key refusal. It also rebuilds a C++ client
after a Surface edit and moves its staged sources for an offline build.
The [guide runner](../scripts/check_agent_guide.py) exercises the programs in
[Writing Vive](../docs/agent-guide.md) with the installed compiler and runtime.
Add `--native` alongside `--installed` to compare the guide’s positional
calls with compiled C.
[Wheel CI](../.github/workflows/wheels.yml)
runs the smoke test outside the checkout on each native host before uploading the
artifact. The three platform wheels share a Git version and include the
Vive and Lean license notices.

For local iteration, add `-Cdev=true` to `pip wheel`. Lake reuses the
checkout’s compiled modules in `core/.lake/build` and rebuilds those affected
by edits. The development wheel skips compression and gets a unique version
containing its base commit. Keep your edits to reproduce it.

Release wheels use a separate size-optimized build in `core/.lake/wheel`.
Both kinds of wheel compile programs with the package’s build profile and C
toolchain. Build releases from a clean, committed revision and distribute
binaries through the [artifact workflow](../docs/artifacts/README.md).
