#include <assert.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>

bool vive_detach(uint64_t depth, uint64_t at, uint64_t *out);

bool vive_wrapped(uint64_t value, uint64_t *out);
bool vive_dispose_depth(uint64_t depth, uint64_t *out);
bool vive_drain_depth(uint64_t depth, uint64_t *out);
bool vive_dispose_forest(uint64_t count, uint64_t *out);

static void *deep_tree(void *unused) {
    (void)unused;
    const uint64_t depth = 32768;
    uint64_t a, b;
    assert(vive_dispose_depth(depth, &a));
    assert(vive_drain_depth(depth, &b));
    assert(a == depth && b == depth);
    return NULL;
}

int main(void) {
    pthread_attr_t attr;
    pthread_t child;
    assert(pthread_attr_init(&attr) == 0);
    assert(pthread_attr_setstacksize(&attr, 128 * 1024) == 0);
    assert(pthread_create(&child, &attr, deep_tree, NULL) == 0);
    assert(pthread_attr_destroy(&attr) == 0);
    assert(pthread_join(child, NULL) == 0);
    uint64_t groups;
    assert(vive_dispose_forest(3, &groups) && groups == 3);
    uint64_t wrapped = 0;
    assert(vive_wrapped(UINT64_MAX, &wrapped) && wrapped == UINT64_MAX);
    const uint64_t depths[] = {0, 1, 2, 5, 17, 48};
    const uint64_t slots[] = {0, 1, 2, 3, UINT64_MAX};
    for (unsigned i = 0; i < sizeof depths / sizeof *depths; ++i) {
        for (unsigned j = 0; j < sizeof slots / sizeof *slots; ++j) {
            uint64_t out = UINT64_MAX;
            bool occupied = depths[i] && slots[j] == 2;
            assert(vive_detach(depths[i], slots[j], &out) == occupied);
            assert(out == (occupied ? depths[i] - 1 : UINT64_MAX));
        }
    }
    return 0;
}
