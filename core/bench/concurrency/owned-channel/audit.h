/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stddef.h>
void *audit_realloc(void *, size_t);
void audit_free(void *);
#define VV_REALLOC audit_realloc
#define VV_FREE audit_free
