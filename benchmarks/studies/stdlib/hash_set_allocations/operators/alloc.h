#include <stddef.h>
void *observed_malloc(size_t);
void *observed_calloc(size_t, size_t);
void *observed_realloc(void *, size_t);
void observed_free(void *);
#define VV_MALLOC observed_malloc
#define VV_CALLOC observed_calloc
#define VV_REALLOC observed_realloc
#define VV_FREE observed_free
