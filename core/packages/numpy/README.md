# NumPy arrays

The optional `numpy` package owns references to ndarrays. It uses the
[CPython package](../cpython/README.md) and requires the NumPy 2.x headers
when compiling these workers. Include `numpy.get_include()` in the host
compiler’s search path. On CMake projects, request the `NumPy` component
of `FindPython3` and link `Python3::NumPy`. An isolated wheel build also
needs NumPy in its build requirements. Other Vive packages can be used
without NumPy.

```toml
[dependencies]
numpy = { sdk = true }
cpython = { sdk = true }

[native]
trust = ["numpy@1/numpy.vive", "cpython@1/objects.vive"]
headers = { "numpy@1/numpy.vive" = "packages/numpy/numpy.h", "cpython@1/objects.vive" = "packages/cpython/objects.h" }
```

The callback example selects `py_call` directly, so its manifest also lists
`cpython` as a dependency.

## Keep an array through a callback

```vive
import numpy (numpy_exact)
import cpython (py_call)

pub fn inspect(value callback:word) -> count writable:word
  using array := numpy_exact<u32>(value)?
  reply := py_call(callback array.owner.handle)?
  drop reply
  let address:word
  address count writable = array.layout()?
```

Keep the GIL through conversion, callbacks and disposal. An owner
`PyNDArray<T>` supports signed and unsigned 8-, 16-, 32- and 64-bit
integers and `f32` and `f64`. The borrowed Python handle is
`array.owner.handle`.

| Call | Result |
| --- | --- |
| `numpy_exact<T>(value)?` | Requires a C-contiguous ndarray with an equivalent native dtype. It shares the payload and can create a base-class view of a subclass. A mismatch refuses without a Python exception. |
| `numpy_convert<T>(value)?` | Uses NumPy’s ordinary conversion to the requested dtype and C layout. It may allocate or call Python. |
| `numpy_convert<T>(value, contiguous: 0)?` | Accepts strided arrays and keeps the default safe casting rule. |
| `numpy_convert<T>(value, force: 1)?` | Permits unsafe casts and keeps the default C layout. Supply both options in declaration order with `force: 1, contiguous: 0`. |
| `numpy_empty<T>(count)?` | Allocates an uninitialized one-dimensional array. Fill it before publishing. |
| `array.ndim()?` | Returns the current number of dimensions. |
| `array.backing()?` | Rechecks the dtype. Returns the borrowed base (or zero), address, element count and whether the array is contiguous in C or Fortran order. |
| `array.layout()?` | Rechecks C layout and dtype. Returns the current address, element count and writable flag. |
| `numpy_detach(move array)?` | Transfers one new Python reference, for example as a module result. |

An array reference keeps the Python object alive. It does not prevent
changes to the array’s flags, dtype, shape or allocation. Resolve the
layout after conversions, callbacks and disposal of their results.
Here `drop reply` releases the callback result before the layout check.
Releasing the last reference can run Python code that changes the array.
Before granting a
[native region](../../design/packages.md), the provider must check write
permission and separation of conflicting ranges, enforce any alignment
required by the consumer and keep the storage stable throughout use.
Distinct array handles can share storage. A strided array’s element
count alone does not describe its physical range.

## Publish native storage

A trusted Surface provider can return a one-dimensional view. Add
`"numpy@1/views.vive"` to `native.trust` and map that origin to
`"packages/numpy/numpy.h"` in `native.headers`.

```vive
import numpy (numpy_detach, numpy_exact, numpy_view)

pub fn share(source:word):word
  using array := numpy_exact<u32>(source)?
  address count writable := array.layout()?
  return numpy_detach(numpy_view<u32>(address count array.owner.handle 1)?)?
```

`numpy_view<T>(address count base readonly)?` returns a `PyNDArray<T>`
over `count` elements. A nonzero `readonly` clears the result’s write
flag. With zero, an ndarray base supplies the write flag and other
bases default to writable. The [example](../../../python/numpy_smoke.py)
assumes the base allocation stays in place. Other aliases can still
change the data.
Conversion, publication and disposal run with the GIL held. Grant
`views.vive` only when the host can vouch for the supplied addresses,
owners and element counts.

A provider that already holds a live ndarray can call
`numpy_layout(owner)?` from `views.vive` to read its address, element
count and write flag. The caller must establish the dtype and strides
required for its access, retain the array and control layout changes
until that access ends.

A trusted C host can call `vive_numpy_view(kind, rank, shape, strides,
data, base)` from `packages/numpy/numpy.h`. For example, an owner can
keep a block of unsigned bytes alive.

```c
npy_intp count = size;
PyObject *array = vive_numpy_view(NPY_UINT8, 1, &count, NULL, data, owner);
```

Non-null data requires a borrowed Python base, such as a capsule that
releases the allocation. The provider guarantees the allocation covers
the whole strided range until its final release. Strides are in bytes.
A null strides pointer selects C order. The result has a new reference
and inherits write permission from an array base. Other bases default
to writable. NumPy can collapse a chain of array bases to the original
owner. A null data pointer requests new storage without attaching a base.

The [optional smoke test](../../../python/numpy_smoke.py) loads the library
with `ctypes.PyDLL` so the [Python bindings](../../../python/README.md#build-a-library)
hold the GIL and propagate Python exceptions. After `numpy_detach`,
`take_array` acquires a Python reference before releasing the one
transferred by Vive. Run the example from the checkout root with the
installed SDK, NumPy and matching Python development headers.

```sh
python -I python/numpy_smoke.py
```
