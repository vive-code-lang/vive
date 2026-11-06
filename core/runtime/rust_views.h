// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The target Rust compiler supplies these offsets for the exact standard-library types.
#pragma once
#include "vive_core.h"
#include <string.h>

#ifdef VIVE_RUST_STRING_DATA
typedef struct { _Alignas(VIVE_RUST_STRING_ALIGN) unsigned char bytes[VIVE_RUST_STRING_SIZE]; } vv_rust_string_storage;
static inline vv_bytes vv_rust_string(const unsigned char *p) {
    vv_bytes view;
    memcpy(&view.data, p + VIVE_RUST_STRING_DATA, sizeof view.data);
    memcpy(&view.len, p + VIVE_RUST_STRING_LEN, sizeof view.len);
    return view;
}
#endif

#ifdef VIVE_RUST_STRINGS_DATA
typedef struct { _Alignas(VIVE_RUST_STRINGS_ALIGN) unsigned char bytes[VIVE_RUST_STRINGS_SIZE]; } vv_rust_strings_storage;
static inline vv_slice vv_rust_strings(const unsigned char *p) {
    vv_slice view;
    memcpy(&view.data, p + VIVE_RUST_STRINGS_DATA, sizeof view.data);
    memcpy(&view.len, p + VIVE_RUST_STRINGS_LEN, sizeof view.len);
    return view;
}
#endif
