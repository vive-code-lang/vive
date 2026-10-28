/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stddef.h>
void *observations_realloc(void *, size_t);
#define VV_REALLOC observations_realloc
