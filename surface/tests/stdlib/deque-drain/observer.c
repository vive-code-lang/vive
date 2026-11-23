/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *original;
static size_t requested_bytes;
static unsigned attempts, releases, null_frees;
static int denied_attempt;

static void *observe_allocate(size_t bytes) {
    assert(attempts == 0 && original == NULL);
    unsigned attempt = attempts++;
    requested_bytes = bytes;
    if (denied_attempt >= 0 && attempt == (unsigned)denied_attempt) return NULL;
    original = malloc(bytes);
    assert(original != NULL);
    memset(original, 0xa5, bytes);
    return original;
}

static void *observe_zero(size_t count, size_t width) {
    assert(width == 0 || count <= SIZE_MAX / width);
    size_t bytes = count * width;
    void *result = observe_allocate(bytes);
    if (result != NULL) memset(result, 0, bytes);
    return result;
}

static void *observe_resize(void *previous, size_t bytes) {
    assert(previous == NULL);
    return observe_allocate(bytes);
}

static void observe_free(void *pointer) {
    if (pointer == NULL) {
        ++null_frees;
        return;
    }
    assert(pointer == original);
    ++releases;
    original = NULL;
    free(pointer);
}

#define VV_MALLOC observe_allocate
#define VV_CALLOC observe_zero
#define VV_REALLOC observe_resize
#define VV_FREE observe_free
#include "unit.c"

int main(void) {
    uint64_t mode, first, second, third, fourth;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &mode, &first, &second, &third, &fourth, &denied_attempt) == 6) {
        assert(original == NULL);
        attempts = releases = null_frees = 0;
        requested_bytes = 0;
        uint64_t words[] = {987654321, 987654322, 987654323, 987654324};
        bool returned = vive_deque_drain(mode, first, second, third, fourth,
                                        words, words + 1, words + 2, words + 3);
        printf("{\"returned\":%s,\"words\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64
               "],\"attempts\":%u,\"requested_bytes\":%zu,\"releases\":%u,"
               "\"null_frees\":%u,\"live_blocks\":%u}\n",
               returned ? "true" : "false", words[0], words[1], words[2], words[3],
               attempts, requested_bytes, releases, null_frees, (unsigned)(original != NULL));
    }
    return ferror(stdin) || ferror(stdout);
}
