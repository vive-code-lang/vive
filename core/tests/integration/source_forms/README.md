# Core source forms

Use this suite when changing how the compiler reads a procedure, passes values to a callee or handles a refusal. From the repository root, run `./dev check source` with the [Core toolchain](../../../README.md#try-it), C and C++ compilers, an archiver and Rust. The [suite runner](../../run.py) builds the required tools together, runs the clients and reports their individual exit codes. `make test-core-source-forms` selects the same group.

## Guard one statement

An inline `then` runs one statement in the ordinary branch scope. In this
example the test precedes both the indexed write and its bounds check.

```text
places: word
fn store(edit dst:mutbytes, index value enabled)
  if enabled then dst[index] = value
```

An `else` on the next line can also take one statement or an indented
block. In `else invoke load index result else missing`, the second `else`
selects the invocation's refusal edge. The expression
`if test then a else b` selects a value. An explicit invocation such as
`if active then invoke load index result else missing` takes its own
refusal edge.

## Propagate a refusal or clean up first

In [`host`](propagate.vive), the ordinary expression `return work(mode)` sends
refusal to the active `on fail return 99` handler. Inside `work`, a standalone
`?` after a fallible instruction propagates refusal. An `else` edge can send
control to a cleanup label first.

```vive
proc work in mode:word result?:word ok = result err =
  locals owned:owner
  call acquire mode owned ?
  call retain owned mode else cleanup
  owner.load result owned 0 else cleanup
  drop owned
  return ok
cleanup:
  drop owned
  return err
end
```

If `acquire` refuses, it has produced no owner, so the caller can return immediately. Once acquisition succeeds, `owned` must be transferred or discharged on every ordinary exit. `retain` leaves the owner live even when it refuses, so its failure jumps to `cleanup`. Any argument promised on the error exit must still be live there. The elaborator checks `?` as an ordinary failure edge to `return err`, and the success edge still needs a valid successor. A fault follows the fault path.

Replacing `else cleanup` on `owner.load` with `?` leaves the owner live.
The checker reports `'owned' must be vacant when procedure 'work' propagates refusal`
at the load. It also identifies the responsible operation when an ordinary
expression propagates refusal.

From the repository root, build the interpreter with `./dev build vive` and run the checked fixture.

<!-- vive:run -->
```sh
core/.lake/build/bin/vive run core/tests/integration/source_forms/propagate.vive host 1
core/.lake/build/bin/vive run core/tests/integration/source_forms/propagate.vive host 3
```

```text
{"status":"ok","result":17}
{"status":"ok","result":99}
```

Mode 1 reads the value 17 from the owner. Mode 3 acquires the owner and takes the cleanup edge. Mode 0 also leaves `work` on its error edge via the earlier `?`. The public `host` handles both refusals by returning 99. Mode 2 faults inside `acquire`, so the interpreter reports a source location and exits with code 1. See the [outcome contract](../../../spec/SPEC.md#operations-and-outcome-edges).

## Word masks

`or dst a b` combines the bits of two unsigned 64-bit words. When both inputs fit in 32 bits, so does the result. The [word mask fixture](word_or.vive) uses the same checked operation in Reference, C and a Rust caller. Its runner checks overlapping masks and bit 63.

## Choose a focused runner

From the repository root, run `./dev check source --test core/tests/integration/source_forms/NAME.py` to build that client's prerequisites and run it. Each script creates its own temporary inputs or build products.

| Change | Runner and observation |
| --- | --- |
| Additive exit declarations | [check.py](check.py) reads two results on success, takes a clean refusal and checks invalid names or missing initialization. |
| Propagated refusals | [propagate.py](propagate.py) follows owner transfer, cleanup, native faults and a long chain of guards. |
| Calling a procedure with separate output sets | The [logical callers](logical_calls.py) read tuple or partial results inside the caller before crossing the C ABI. |
| Generics and loans across the Surface–Core boundary | [frame_places.py](frame_places.py) checks split outputs, owner transfer and borrow origins across calls and packages. The [unwind fixture](frame_places/unwind.vive) checks disposal order before and after Core export on success, refusal and fault. |
| Hexadecimal literals | [hex.py](hex.py) exercises masks, maximum-word arithmetic and invalid literals. |
| Bitwise union | [word_or.py](word_or.py) compares Reference with compiled C and its Rust binding. |

The same source suite includes [integer ranges](../integers/README.md), [objects](../objects/README.md), [typed views](../object_views/README.md), [allocators](../allocators/README.md), [C providers](../object_providers/README.md), [callbacks](../foreign_callback/README.md) and [plugin interfaces](../open_interface/README.md). For a generated corpus, use the [differential suite](../differential/README.md).

### Framed procedures

Run `./dev check source --match frame_places` to replay the [framed clients](frame_places/) together. Use `--match frame_places/ownership.py` for loan and refusal cases, or `--match frame_places/declarations.py` for fields and generated statements. Each group replays its scalar cases through Reference and C.

Only [inputs](frame_places/inputs.py) and [transfers](frame_places/transfers.py) require the proof reader. [Exports](frame_places/exports.py) uses the Surface compiler and [package calls](frame_places/package.py) uses the package driver.

### Logical calls

`./dev check source --match logical_calls` runs the [clients](logical_calls/) in parallel. Select `logical_calls/native_` for the groups that need only `nativeC` and a C compiler. The other groups also check `sourceFramed` coverage. The [declaration tests](logical_calls/declarations.py) inspect Surface signatures.

For example, build and run the [window tests](logical_calls/windows.py), then repeat just the returned-window case with the same tools.

```sh
./dev check source --match logical_calls/windows.py
python3 core/tests/integration/source_forms/logical_calls.py -k returned_windows
```
