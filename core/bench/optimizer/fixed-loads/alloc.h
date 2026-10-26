#include <stddef.h>
void *test_malloc(size_t);
void *test_calloc(size_t, size_t);
void test_free(void *);
#define VV_MALLOC test_malloc
#define VV_CALLOC test_calloc
#define VV_FREE test_free
