// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <Python.h>
#include <stdbool.h>
#include <stdint.h>

// The visitor borrows the descriptor and both axes until it returns.
static inline bool vive_cpython_with_buffer(
    bool (*visit)(void *, const int64_t *, size_t, const int64_t *, size_t,
                  uint64_t, uint64_t, uint64_t, uint64_t),
    void *state, uint64_t object, uint64_t format) {
    Py_buffer view;
    int flags = PyBUF_STRIDES | (format ? PyBUF_FORMAT : 0);
    if (PyObject_GetBuffer((PyObject *)(uintptr_t)object, &view, flags)) return false;
    size_t dims = view.shape ? view.ndim : 0;
    size_t steps = view.strides ? view.ndim : 0;
#if defined(__linux__) && SIZEOF_SIZE_T == 8
    const int64_t *shape = view.shape, *strides = view.strides;
#else
    int64_t shape[PyBUF_MAX_NDIM], strides[PyBUF_MAX_NDIM];
    for (size_t i = 0; i < dims; i++) shape[i] = view.shape[i];
    for (size_t i = 0; i < steps; i++) strides[i] = view.strides[i];
#endif
    bool ok = visit(state, shape, dims, strides, steps, (uintptr_t)view.buf,
                    view.itemsize, view.len, (uintptr_t)&view);
    PyBuffer_Release(&view);
    return ok;
}
