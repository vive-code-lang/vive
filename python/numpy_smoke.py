"""Exercise the optional NumPy package in an installed SDK."""
import ctypes as c
import os
from pathlib import Path
import subprocess
import sys
import sysconfig
import tempfile
import weakref

import numpy as np
import vive


with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    (work / "vive.toml").write_text('''
[package]
name = "arrays"
version = "1"
sources = ["arrays.vive"]
[dependencies]
numpy = { sdk = true }
[native]
trust = ["numpy@1/numpy.vive", "numpy@1/views.vive", "cpython@1/objects.vive"]
[native.headers]
"numpy@1/numpy.vive" = "packages/numpy/numpy.h"
"numpy@1/views.vive" = "packages/numpy/numpy.h"
"cpython@1/objects.vive" = "packages/cpython/objects.h"
[[exports]]
procedures = "inspect convert empty strided share"
''')
    (work / "arrays.vive").write_text('''
places: word
fn inspect value callback -> address count writable
  using array := numpy_exact<u32>(value)?
  using reply := py_call(callback array.owner.handle)?
  address count writable = array.layout()?

fn share source =>
  using array := numpy_exact<u32>(source)?
  address count writable = array.layout()?
  numpy_detach(numpy_view<u32>(address count array.owner.handle 1)?)?

fn strided value -> rank base address count dense
  using array := numpy_convert<u32>(value 0 0)?
  n = array.ndim()?
  base address count dense = array.backing()?
  rank = n
fn empty count => numpy_detach(numpy_empty<u32>(count)?)?
fn convert value =>
  numpy_detach(numpy_convert<f32>(value 1)?)?
''')
    (work / "view.c").write_text('''
#include "packages/numpy/numpy.h"
PyObject *reverse(void *end, PyObject *owner) {
    npy_intp count = 4, step = -4;
    return vive_numpy_view(NPY_UINT32, 1, &count, &step, end, owner);
}
''')
    out = work / "out"
    report = vive.export_package(work, out, cache=work / "cache")
    flags = ["-undefined", "dynamic_lookup"] if sys.platform == "darwin" else []
    lib = work / "test.so"
    subprocess.run([os.getenv("CC", "cc"), "-shared", "-fPIC", *flags,
                    "-I", sysconfig.get_path("include"), "-I", np.get_include(),
                    "-I", out, "-I", out / "runtime", "-I", vive.runtime,
                    *(out / name for name in report["units"]), work / "view.c", "-o", lib],
                   check=True)
    host = c.PyDLL(str(lib))
    word = c.c_uint64
    host.vive_inspect.argtypes = [word, word, *([c.POINTER(word)] * 3)]
    host.vive_inspect.restype = c.c_bool
    a = np.arange(4, dtype=np.uint32)
    info = [word() for _ in range(3)]

    def inspect(array, fn):
        return host.vive_inspect(id(array), id(fn), *map(c.byref, info))

    assert inspect(a, lambda x: x.setflags(write=False))
    assert [i.value for i in info] == [a.ctypes.data, 4, 0]
    assert not inspect(a[::2], lambda x: None)
    assert not inspect(a, lambda x: setattr(x, "dtype", np.uint16))

    host.vive_convert.argtypes = [word, c.POINTER(word)]
    host.vive_convert.restype = c.c_bool
    result = word()
    assert host.vive_convert(id(a), c.byref(result))
    converted = c.cast(result.value, c.py_object).value
    c.pythonapi.Py_DecRef(c.c_void_p(result.value))
    np.testing.assert_array_equal(converted, a.astype(np.float32))

    host.vive_empty.argtypes = [word, c.POINTER(word)]
    host.vive_empty.restype = c.c_bool
    try:
        host.vive_empty(1 << 63, c.byref(result))
    except ValueError:
        pass
    else:
        raise AssertionError("invalid dimension accepted")

    host.vive_strided.argtypes = [word, *([c.POINTER(word)] * 5)]
    host.vive_strided.restype = c.c_bool
    original = np.arange(6, dtype=np.uint32)
    for grid in (original[::2], original.reshape(2, 3).T):
        result = [word() for _ in range(5)]
        assert host.vive_strided(id(grid), *map(c.byref, result))
        assert [x.value for x in result] == [grid.ndim, id(original), grid.ctypes.data,
                                             grid.size, grid.flags.f_contiguous]

    host.vive_share.argtypes = [word, c.POINTER(word)]
    host.vive_share.restype = c.c_bool
    data = np.arange(3, dtype=np.uint32)
    ref = weakref.ref(data)
    raw = word()
    assert host.vive_share(id(data), c.byref(raw))
    shared = c.cast(raw.value, c.py_object).value
    c.pythonapi.Py_DecRef(c.c_void_p(raw.value))
    assert shared.base is data and not shared.flags.writeable
    data[1] = 7
    del data
    assert shared[1] == 7 and ref() is not None
    del shared
    assert ref() is None

    host.reverse.argtypes = [c.c_void_p, c.py_object]
    host.reverse.restype = c.py_object
    owner = np.arange(4, dtype=np.uint32)
    ref = weakref.ref(owner)
    view = host.reverse(owner.ctypes.data + 12, owner)
    del owner
    assert ref() is view.base
    view[1] = 55
    assert ref()[2] == 55
    del view
    assert ref() is None
