/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_SERVICE_H
#define VIVE_SERVICE_H

#include "runtime.h"
#define VV_MALLOC(n) (vv_rt_heap_enabled() ? malloc(n) : NULL)
#define VV_CALLOC(n,s) (vv_rt_heap_enabled() ? calloc(n,s) : NULL)
#define VV_REALLOC(p,n) (vv_rt_heap_enabled() ? realloc(p,n) : NULL)
#if VIVE_OBSERVE
#define VV_OBSERVE_OWNERS 1
#endif
#include "vive_frame.h"

#endif
