// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <Python.h>
#include <stdint.h>
#include <stdbool.h>
#include "ieee_control.h"

#ifdef __cplusplus
extern "C" {
#endif

// Link each generated extension to its own classes, even when another
// extension was loaded with global symbol visibility.
#if defined(__GNUC__)
#define VIVE_PY_LOCAL __attribute__((visibility("hidden")))
#else
#define VIVE_PY_LOCAL
#endif
struct vv_slot_state;
VIVE_PY_LOCAL const struct vv_slot_state *vive_cpython_borrow(PyObject *, uint64_t);
VIVE_PY_LOCAL bool vive_cpython_project(PyObject *, uint64_t, uint64_t *);
VIVE_PY_LOCAL PyObject *vive_cpython_make(PyObject *, uint64_t, uint64_t);

VIVE_PY_LOCAL bool vive_cpython_set_global(PyObject *, uint64_t, PyObject *);
VIVE_PY_LOCAL PyObject *vive_cpython_global(PyObject *, uint64_t);
VIVE_PY_LOCAL PyObject *vive_cpython_bind(PyObject *, uint64_t);
#undef VIVE_PY_LOCAL

static inline void vive_cpython_store(PyObject *row, size_t index, PyObject *item) {
  PySequence_Fast_ITEMS(row)[index] = item;
}

static inline PyObject **vive_cpython_items(PyObject *row, size_t start) {
  return PySequence_Fast_ITEMS(row) + start;
}

static inline void vive_cpython_install(void *items, size_t index, PyObject *item) {
  ((PyObject **)items)[index] = item;
}

static inline PyObject *vive_cpython_bool(uint64_t flag) {
  if (flag) Py_RETURN_TRUE;
  Py_RETURN_FALSE;
}

#define vive_cpython_overflow() PyExc_OverflowError
#define vive_cpython_type_error() PyExc_TypeError

static inline void vive_cpython_fetch_error(PyObject **kind, PyObject **value, PyObject **trace) {
  PyErr_Fetch(kind, value, trace);
#if PY_VERSION_HEX < 0x030C0000
  if (*kind) PyErr_NormalizeException(kind, value, trace);
#endif
}

static inline void vive_cpython_release(uint64_t ptr) {
  PyObject *item = (PyObject *)(uintptr_t)ptr;
  if (!item) return;
  /* Under the GIL only the last release can run a finalizer. */
  if (Py_REFCNT(item) != 1) {
    Py_DECREF(item);
    return;
  }
  vv_ieee_control saved = vv_ieee_save();
  Py_DECREF(item);
  vv_ieee_restore(saved);
}

#ifdef __cplusplus
}
#endif
