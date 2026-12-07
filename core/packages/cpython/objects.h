// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <Python.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

static inline void vive_cpython_store(PyObject *row, size_t index, PyObject *item) {
  PySequence_Fast_ITEMS(row)[index] = item;
}

static inline void vive_cpython_release(uint64_t ptr) {
  Py_XDECREF((PyObject *)(uintptr_t)ptr);
}

#ifdef __cplusplus
}
#endif
