#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

bool vive_paint_split(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_read_split(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_read_shared(const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_joined_tail(const uint8_t *, size_t, const uint8_t *, size_t,
                      const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_read_word_pair(const uint64_t *, size_t, const uint64_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_read_and_paint(const uint64_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_joined_vector(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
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
    const uint8_t records[] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14};
    uint64_t code, last;
    assert(vive_joined_tail(data, 2, data + 2, 3, records, 12, 9, 33, 12, &code, &last));
    assert(code == 3 && last == UINT64_C(0x0c0b0a09) && starts == 4);
    assert(vive_joined_tail(data, 2, data + 2, 3, records, 14, 9, 34, 18, &code, &last));
    assert(code == 1 && last == UINT64_C(0x0d0e) && starts == 5);
    deny = true;
    assert(!vive_paint_split(data, 5, 2, 7, 8) && starts == 6);
    assert(!memcmp(data, (uint8_t[]){9, 9, 33, 33, 33}, 5));
    assert(vive_joined_tail(data, 2, data + 2, 3, records, 14, 9, 33, 18, &code, &last));
    assert(code == 255 && last == UINT64_C(0x0d0e) && starts == 7);

    uint64_t words[] = {17, 33, 41};
    assert(vive_read_word_pair(words, 2, words + 1, 2, 17, 33, &code) && code == 255 && starts == 8);
    deny = false;
    assert(vive_read_word_pair(words, 2, words + 1, 2, 17, 33, &code) && code == 3);
    assert(vive_read_word_pair(words, 1, words, 1, 99, 17, &code) && code == 2);
    assert(vive_read_word_pair(words, 1, NULL, 0, 17, 0, &code) && code == 1);
    assert(vive_read_word_pair(NULL, 0, NULL, 0, 0, 0, &code) && code == 0 && starts == 12);
    assert(vive_read_and_paint(words, 1, data, 1, 17, 53) && data[0] == 53 && starts == 13);
    assert(!vive_read_and_paint(words, 1, (uint8_t *)words + 7, 1, 17, 77));
    assert(words[0] == 17 && starts == 13);

    assert(vive_joined_vector(17, 33, 0, 17, 17, &code) && code == 3);
    assert(vive_joined_vector(17, 33, 1, 17, 17, &code) && code == 1);
    assert(vive_joined_vector(17, 33, 1, 33, 33, &code) && code == 2);
    assert(vive_joined_vector(17, 33, 0, 33, 33, &code) && code == 0 && starts == 17);
    assert(!vive_joined_vector(17, 33, 2, 17, 17, &code) && starts == 17);
    deny = true;
    assert(vive_joined_vector(17, 33, 0, 17, 17, &code) && code == 255 && starts == 18);

    deny = false;
    assert(vive_read_shared(records, sizeof records, 1, 1));
    assert(!vive_read_shared(records, sizeof records, 1, 2));
    assert(!vive_read_shared(NULL, 0, 1, 1));
}
