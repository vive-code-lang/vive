#ifndef VIVE_TREE_ITER_TRACE_H
#define VIVE_TREE_ITER_TRACE_H
#include <stddef.h>
void *tree_malloc(size_t);
void *tree_calloc(size_t, size_t);
void *tree_realloc(void *, size_t);
void tree_free(void *);
#define VV_MALLOC tree_malloc
#define VV_CALLOC tree_calloc
#define VV_REALLOC tree_realloc
#define VV_FREE tree_free
#endif
