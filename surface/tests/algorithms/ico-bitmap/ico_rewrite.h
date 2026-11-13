// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ico_rewrite(uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
extern unsigned vive_ico_calls, vive_ico_rejected, vive_ico_traps;
