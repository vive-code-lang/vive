#include <stddef.h>

void *__wrap_malloc(size_t size) {
    return NULL;
}

void *__wrap_realloc(void *ptr, size_t size) {
    return NULL;
}
