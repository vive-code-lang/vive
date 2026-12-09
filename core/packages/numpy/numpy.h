// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <Python.h>
#include <stdint.h>
#include <stdbool.h>
#include <numpy/arrayobject.h>
#include <numpy/npy_2_compat.h>

#define vive_numpy_u8() NPY_UINT8
#define vive_numpy_i8() NPY_INT8
#define vive_numpy_u16() NPY_UINT16
#define vive_numpy_i16() NPY_INT16
#define vive_numpy_u32() NPY_UINT32
#define vive_numpy_i32() NPY_INT32
#define vive_numpy_u64() NPY_UINT64
#define vive_numpy_i64() NPY_INT64
#define vive_numpy_f32() NPY_FLOAT32
#define vive_numpy_f64() NPY_FLOAT64

// A mismatch with the exact input type refuses without a Python exception.
static inline PyObject *vive_numpy_convert(PyObject *source, int kind, int exact,
                                            int force, int contiguous) {
    if (PyArray_ImportNumPyAPI() < 0) return NULL;
    PyArray_Descr *dtype = PyArray_DescrFromType(kind);
    if (!dtype) return NULL;
    int flags = contiguous ? NPY_ARRAY_C_CONTIGUOUS : 0;
    if (exact) {
        PyArrayObject *array = (PyArrayObject *)source;
        if (!PyArray_Check(source) || !PyArray_CHKFLAGS(array, flags) ||
            !PyArray_EquivTypes(PyArray_DESCR(array), dtype)) {
            Py_DECREF(dtype);
            return NULL;
        }
    }
    if (force) flags |= NPY_ARRAY_FORCECAST;
    return PyArray_FromAny(source, dtype, 0, 0, flags | NPY_ARRAY_ENSUREARRAY, NULL);
}

// A new array owns its storage. For an external allocation the host
// supplies a borrowed base that keeps every addressed byte alive.
static inline PyObject *vive_numpy_view(int kind, int rank, const npy_intp *shape,
                                        const npy_intp *strides, void *data, PyObject *base) {
    if (PyArray_ImportNumPyAPI() < 0) return NULL;
    int flags = 0;
    if (data) {
        if (!base) {
            PyErr_SetString(PyExc_ValueError, "external array requires an owner");
            return NULL;
        }
        flags = PyArray_Check(base)
            ? PyArray_FLAGS((PyArrayObject *)base) & ~NPY_ARRAY_OWNDATA : NPY_ARRAY_WRITEABLE;
    }
    PyArray_Descr *dtype = PyArray_DescrFromType(kind);
    if (!dtype) return NULL;
    PyObject *array = PyArray_NewFromDescr(&PyArray_Type, dtype, rank,
                                          shape, strides, data, flags, NULL);
    if (array && data &&
        PyArray_SetBaseObject((PyArrayObject *)array, Py_NewRef(base)) < 0) {
        Py_DECREF(array);
        return NULL;
    }
    return array;
}

// Keep the exception from an import hook when publishing a native view.
static inline PyObject *vive_numpy_external(int kind, uint64_t address, uint64_t count,
                                             uint64_t base, uint64_t readonly) {
    if (!PyArray_API && _import_array() < 0) return NULL;
    npy_intp n = count <= NPY_MAX_INTP ? (npy_intp)count : -1;
    PyObject *array = vive_numpy_view(kind, 1, &n, NULL, (void *)(uintptr_t)address,
                                       (PyObject *)(uintptr_t)base);
    if (array && readonly) PyArray_CLEARFLAGS((PyArrayObject *)array, NPY_ARRAY_WRITEABLE);
    return array;
}

static inline PyObject *vive_numpy_new(int kind, uint64_t size) {
    npy_intp count = size <= NPY_MAX_INTP ? (npy_intp)size : -1;
    return vive_numpy_view(kind, 1, &count, NULL, NULL, NULL);
}

// The caller retains this ndarray and controls concurrent layout changes.
static inline bool vive_numpy_layout(uint64_t owner, uint64_t *address,
                                     uint64_t *count, uint64_t *writable) {
    PyArrayObject *array = (PyArrayObject *)(uintptr_t)owner;
    *address = (uintptr_t)PyArray_DATA(array);
    uint64_t length = 1;
    for (int i = 0; i < PyArray_NDIM(array); ++i) length *= PyArray_DIM(array, i);
    *count = length;
    *writable = PyArray_ISWRITEABLE(array);
    return true;
}

// Resolve the current layout after any callbacks.
static inline bool vive_numpy_checked_layout(uint64_t owner, uint64_t kind, uint64_t contiguous,
                                             uint64_t *address, uint64_t *count,
                                             uint64_t *writable) {
    if (PyArray_ImportNumPyAPI() < 0) return false;
    PyArrayObject *array = (PyArrayObject *)(uintptr_t)owner;
    if ((contiguous && !PyArray_IS_C_CONTIGUOUS(array)) || !PyArray_ISNOTSWAPPED(array) ||
        !PyArray_EquivTypenums(PyArray_TYPE(array), kind)) return false;
    return vive_numpy_layout(owner, address, count, writable);
}
