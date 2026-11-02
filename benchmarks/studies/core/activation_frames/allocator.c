#include <stdint.h>
#include <stdlib.h>

#ifdef COUNT_ALLOC
uint64_t acquired, released;
#endif
void *data_resize(void *old, size_t bytes) {
    void *result=realloc(old,bytes);
#ifdef COUNT_ALLOC
    if (result) ++acquired;
#endif
    return result;
}
void data_free(void *p) {
#ifdef COUNT_ALLOC
    ++released;
#endif
    free(p);
}
