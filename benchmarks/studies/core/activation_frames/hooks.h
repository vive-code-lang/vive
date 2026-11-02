#include <stddef.h>
void *data_resize(void *, size_t);
void data_free(void *);
#define VV_REALLOC data_resize
#define VV_FREE data_free
