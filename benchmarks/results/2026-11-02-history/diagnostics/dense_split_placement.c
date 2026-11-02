// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Exercise unmodified Mach-O kernels on one buffer and stack per placement.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { words = 257 };

#ifdef DENSE_INTERPOSE
static void *selected;
static unsigned allocations, releases;

void dense_select(void *buffer) {
    selected = buffer;
    allocations = releases = 0;
}

void dense_counts(unsigned *acquired, unsigned *released) {
    *acquired = allocations;
    *released = releases;
    selected = NULL;
}

static void *dense_malloc(size_t size) {
    if (selected && size == words * sizeof(uint64_t)) {
        ++allocations;
        return selected;
    }
    return malloc(size);
}

static void dense_free(void *ptr) {
    if (selected && ptr == selected) ++releases;
    else free(ptr);
}

__attribute__((used, section("__DATA,__interpose")))
static const struct { const void *replacement, *original; } interposed[] = {
    {(const void *)dense_malloc, (const void *)malloc},
    {(const void *)dense_free, (const void *)free},
};

#else
#include <dlfcn.h>
#include <inttypes.h>
#include <string.h>

typedef bool (*kernel)(uint64_t, uint64_t, uint64_t *);
typedef void (*select_fn)(void *);
typedef void (*counts_fn)(unsigned *, unsigned *);
static uint32_t state;

static void shuffle(unsigned *order, unsigned count) {
    for (unsigned i = count - 1; i; --i) {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        unsigned j = state % (i + 1);
        unsigned item = order[i];
        order[i] = order[j];
        order[j] = item;
    }
}

static void *symbol(void *library, const char *name) {
    void *result = dlsym(library, name);
    if (!result) { fprintf(stderr, "%s\n", dlerror()); exit(1); }
    return result;
}

static void check(kernel work) {
    uint64_t digest;
    if (!work(words, 3, &digest) || digest != UINT64_C(3404203879467375240)) {
        fputs("dense split result mismatch\n", stderr);
        exit(1);
    }
}

int main(int argc, char **argv) {
    if (argc != 10) return 2;
    state = (uint32_t)strtoul(argv[1], NULL, 10);
    unsigned blocks = (unsigned)strtoul(argv[2], NULL, 10);
    unsigned calls = (unsigned)strtoul(argv[3], NULL, 10);
    select_fn select_buffer = symbol(RTLD_DEFAULT, "dense_select");
    counts_fn counts = symbol(RTLD_DEFAULT, "dense_counts");
    const char *labels[] = {"before", "after", "post_layout_before", "post_layout_after",
                            "pre_layout_before", "pre_layout_after", "same_address"};
    kernel arms[7];
    unsigned load_order[] = {0, 1, 2, 3, 4, 5};
    shuffle(load_order, 6);
    for (unsigned i = 0; i < 6; ++i) {
        unsigned arm = load_order[i];
        void *lib = dlopen(argv[4 + arm], RTLD_NOW | RTLD_LOCAL);
        if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 1; }
        arms[arm] = symbol(lib, "vive_bench_std_slice_split_word");
    }
    arms[6] = arms[2];
    const unsigned offsets[] = {0, 8, 24, 40, 56, 72, 104, 120, 256, 1024, 4088, 8192};
    enum { placements = sizeof(offsets) / sizeof(offsets[0]) };
    unsigned order[placements];
    for (unsigned i = 0; i < placements; ++i) order[i] = i;
    shuffle(order, placements);
    uint8_t *arena;
    if (posix_memalign((void **)&arena, 16384, 32768)) return 1;
    memset(arena, 0, 32768);
    uint8_t stack_anchor;
    for (unsigned i = 0; i < placements; ++i) {
        unsigned offset = offsets[order[i]];
        for (unsigned block = 0; block < blocks; ++block) {
            unsigned schedule[] = {0, 1, 2, 3, 4, 5, 6};
            shuffle(schedule, 7);
            for (unsigned slot = 0; slot < 7; ++slot) {
                unsigned arm = schedule[slot];
                kernel work = arms[arm];
                uint64_t elapsed;
                unsigned acquired, released;
                select_buffer(arena + offset);
                for (unsigned j = 0; j < 64; ++j) check(work);
                if (!work(UINT64_MAX, 1, &elapsed)) return 1;
                for (unsigned j = 0; j < calls; ++j) check(work);
                if (!work(UINT64_MAX, 0, &elapsed) || !elapsed) return 1;
                counts(&acquired, &released);
                if (acquired != 64 + calls || released != acquired) {
                    fprintf(stderr, "buffer placement failed: %u allocations, %u releases\n", acquired, released);
                    return 1;
                }
                printf("%u\t%u\t%u\t%s\t%" PRIxPTR "\t%" PRIxPTR "\t%" PRIxPTR
                       "\t%" PRIu64 "\t%u\t%u\n", offset, block, slot, labels[arm],
                       (uintptr_t)work, (uintptr_t)(arena + offset), (uintptr_t)&stack_anchor,
                       elapsed, calls, acquired);
            }
        }
    }
    free(arena);
    return 0;
}
#endif
