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
from vive.ffi import Bindings


with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    (work / "vive.toml").write_text('''
[package]
language = "1"
name = "arrays"
version = "1"
sources = ["arrays.vive"]
[dependencies]
numpy = { sdk = true }
cpython = { sdk = true }
[native]
signatures = "arrays_api"
trust = ["numpy@1/numpy.vive", "numpy@1/views.vive", "cpython@1/objects.vive"]
[native.headers]
"numpy@1/numpy.vive" = "packages/numpy/numpy.h"
"numpy@1/views.vive" = "packages/numpy/numpy.h"
"cpython@1/objects.vive" = "packages/cpython/objects.h"
[[exports]]
procedures = "inspect convert empty strided share"
''')
    (work / "arrays.vive").write_text('''
import cpython (py_call)
import numpy (numpy_convert, numpy_detach, numpy_empty, numpy_exact, numpy_view)
places: word
pub fn inspect value callback -> address count writable
  using array := numpy_exact<u32>(value)?
  reply := py_call(callback array.owner.handle)?
  drop reply
  address count writable = array.layout()?

pub fn share(source):word
  using array := numpy_exact<u32>(source)?
  address count writable := array.layout()?
  return numpy_detach(numpy_view<u32>(address count array.owner.handle 1)?)?

pub fn strided value -> rank base address count dense
  using array := numpy_convert<u32>(value, contiguous: 0)?
  n := array.ndim()?
  base address count dense = array.backing()?
  rank = n

pub fn empty count => numpy_detach(numpy_empty<u32>(count)?)?
pub fn convert value => numpy_detach(numpy_convert<f32>(value, force: 1)?)?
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
    api = Bindings(host, "arrays_api")
    word = c.c_uint64
    visit = api.bind("vive_inspect")
    a = np.arange(4, dtype=np.uint32)
    info = [word() for _ in range(3)]

    def inspect(array, fn):
        return visit(id(array), id(fn), *map(c.byref, info))

    def take_array(symbol, source):
        raw = word()
        assert api.bind(symbol)(id(source), c.byref(raw))
        array = c.cast(raw.value, c.py_object).value
        c.pythonapi.Py_DecRef(c.c_void_p(raw.value))
        return array

    def freeze_on_release(array):
        reply = np.empty(0)
        weakref.finalize(reply, array.setflags, write=False)
        return reply

    assert inspect(a, freeze_on_release)
    assert [i.value for i in info] == [a.ctypes.data, 4, 0]
    assert not inspect(a[::2], lambda x: None)
    assert not inspect(a, lambda x: setattr(x, "dtype", np.uint16))

    floats = np.linspace(0, 1, 7)
    for source in (floats[::2], floats.astype(np.float32)[::2]):
        converted = take_array("vive_convert", source)
        assert converted.flags.c_contiguous
        np.testing.assert_array_equal(converted, source.astype(np.float32), strict=True)

    with np.testing.assert_raises(ValueError):
        api.bind("vive_empty")(1 << 63, c.byref(word()))

    strided = api.bind("vive_strided")
    result = [word() for _ in range(5)]
    with np.testing.assert_raises(TypeError):
        strided(id(floats), *map(c.byref, result))
    original = np.arange(6, dtype=np.uint32)
    for grid in (original[::2], original.reshape(2, 3).T):
        assert strided(id(grid), *map(c.byref, result))
        assert [x.value for x in result] == [grid.ndim, id(original), grid.ctypes.data,
                                             grid.size, grid.flags.f_contiguous]

    data = np.arange(3, dtype=np.uint32)
    ref = weakref.ref(data)
    shared = take_array("vive_share", data)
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
