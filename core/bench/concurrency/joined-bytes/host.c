#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

bool vive_paint_split(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_read_split(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
int __real_pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);

static unsigned starts;
static bool deny;
int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*start)(void *), void *data) {
    ++starts;
    return deny ? EAGAIN : __real_pthread_create(thread, attr, start, data);
}

int main(void) {
    uint8_t data[] = {0, 0, 0, 0, 0};
    assert(vive_paint_split(data, 5, 2, 17, 33));
    assert(!memcmp(data, (uint8_t[]){17, 17, 33, 33, 33}, 5) && starts == 1);
    assert(!vive_paint_split(data, 5, 2, 9, 256));
    assert(!memcmp(data, (uint8_t[]){9, 9, 33, 33, 33}, 5) && starts == 2);
    assert(!vive_paint_split(data, 5, 6, 7, 8) && starts == 2);
    assert(vive_read_split(data, 2, data + 2, 3, 9, 33) && starts == 3);
    assert(!vive_read_split(data, 3, data + 2, 3, 9, 33) && starts == 3);
    deny = true;
    assert(!vive_paint_split(data, 5, 2, 7, 8) && starts == 4);
    assert(!memcmp(data, (uint8_t[]){9, 9, 33, 33, 33}, 5));
}
