/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_SERVICE_VALUES_H
#define VIVE_SERVICE_VALUES_H

#include "runtime.h"
#define VV_MALLOC(n) (vive_heap_enabled() ? malloc(n) : NULL)
#define VV_CALLOC(n,s) (vive_heap_enabled() ? calloc(n,s) : NULL)
#define VV_REALLOC(p,n) (vive_heap_enabled() ? realloc(p,n) : NULL)
#if VIVE_OBSERVE
#define VV_OBSERVE_OWNERS 1
#endif
#include "frame-values.h"

#endif
