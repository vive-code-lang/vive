/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_LINEAR_RESULTS_PROVIDER_H
#define VIVE_LINEAR_RESULTS_PROVIDER_H
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

void *lr_vector_grow(void *, size_t);
#define VV_REALLOC lr_vector_grow
#endif
