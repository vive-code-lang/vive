// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <stdint.h>

static inline uint64_t relative_page(uint64_t page, uint64_t origin) {
    return page - origin;
}
