#include <stdlib.h>
void *count_malloc(size_t);
void *count_calloc(size_t, size_t);
void *count_realloc(void *, size_t);
#define VV_MALLOC count_malloc
#define VV_CALLOC count_calloc
#define VV_REALLOC count_realloc
#define VV_COMPACT_SLOT_METADATA 1
#define VV_OVERWRITE_ALLOC(n,s) count_malloc((n)*(s))
