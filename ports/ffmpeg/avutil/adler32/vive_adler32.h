/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_adler32_update(const uint8_t *src, size_t size, uint64_t seed,
                         uint64_t *checksum);
