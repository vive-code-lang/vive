/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#pragma once
#include <errno.h>
#include <stdint.h>
#include <stdio.h>

static inline FILE *vv_open_binary(const char *path) { return fopen(path, "rb"); }
static inline int vv_file_end(FILE *file) { return fseek(file, 0, SEEK_END); }
static inline int vv_file_start(FILE *file) { return fseek(file, 0, SEEK_SET); }
static inline int vv_last_errno(void) { return errno; }
static inline int vv_absent(int code) { return code == ENOENT; }

#ifdef __cplusplus
extern "C" {
#endif
static inline void vv_stream_drop(uint64_t handle) { (void)fclose((FILE *)(uintptr_t)handle); }
#ifdef __cplusplus
}
#endif
