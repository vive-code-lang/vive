#ifndef VIVE_OCTET_OBSERVER_H
#define VIVE_OCTET_OBSERVER_H
#include <stdlib.h>
void *octet_alloc(void *old, size_t size);
void octet_free(void *p);
#define VV_REALLOC octet_alloc
#define VV_FREE octet_free
#include "vive_core.h"
#ifdef OBSERVE_SLICES
bool octet_open(vv_slice *, const void *, size_t, uint64_t, uint64_t, size_t);
#define vv_slice_open octet_open
#endif
#endif
