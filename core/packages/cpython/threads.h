// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <Python.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

static inline void vive_cpython_restore_thread(uint64_t state) {
  PyEval_RestoreThread((PyThreadState *)(uintptr_t)state);
}

static inline void vive_cpython_release_gil(uint64_t state) {
  PyGILState_Release((PyGILState_STATE)state);
}

#ifdef __cplusplus
}
#endif
