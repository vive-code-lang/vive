#include <stddef.h>
void *da_alloc(size_t);
void da_free(void *);
#define VV_MALLOC da_alloc
#define VV_FREE da_free
