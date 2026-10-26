#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int fail_resize;
static void *resize(void *old, size_t n) {
    return fail_resize ? NULL : realloc(old, n);
}
#define VV_REALLOC resize
#include "values.h"

static size_t histories;
static void check(int good, const char *what, unsigned cap, unsigned mask, unsigned cut) {
    if (!good) {
        fprintf(stderr, "%s cap=%u mask=%u cut=%u\n", what, cap, mask, cut);
        exit(1);
    }
}

static void inspect(const vv_slots *s, unsigned cap, unsigned mask, unsigned cut,
                    const uint64_t *values) {
    check(s->cap == cap && s->len == (size_t)__builtin_popcount(mask), "shape", cap, mask, cut);
    for (unsigned i = 0; i <= cap + 1; ++i) {
        int expected = i < cap && (mask >> i & 1);
        check(vv_slots_has(s, i) == expected &&
              vv_slots_vacant(s, i) == (i < cap && !expected), "occupancy", cap, mask, cut);
        if (expected)
            check(((uint64_t *)s->data)[i] == values[i], "value", cap, mask, cut);
    }
    check(!vv_slots_has(s, UINT64_MAX) && !vv_slots_vacant(s, UINT64_MAX),
          "max bound", cap, mask, cut);
    ++histories;
}

static void transitions(const vv_slots *orig, unsigned mask, unsigned cut, const uint64_t *values) {
    unsigned cap = (unsigned)orig->cap;
    for (unsigned from = 0; from <= cap; ++from) {
        for (unsigned to = 0; to <= cap; ++to) {
            uint64_t cells[16] = {0}, expected[16];
            unsigned char flags[16];
            vv_slots s = *orig;
            s.data = cells;
            s.used = flags;
            memcpy(expected, values, sizeof expected);
            for (unsigned i = 0; i < cap; ++i) {
                if (mask >> i & 1) cells[i] = values[i];
                flags[i] = (mask >> i) & 1;
            }
            unsigned after = mask;
            if (from == cap && vv_slots_vacant(&s, to)) {
                cells[to] = expected[to] = 109;
                vv_slots_occupy(&s, to);
                after |= 1u << to;
            } else if (to == cap && vv_slots_has(&s, from)) {
                vv_slots_vacate(&s, from);
                after &= ~(1u << from);
            } else if (vv_slots_has(&s, from) && vv_slots_vacant(&s, to)) {
                cells[to] = expected[to] = cells[from];
                vv_slots_occupy(&s, to);
                vv_slots_vacate(&s, from);
                after = (after & ~(1u << from)) | (1u << to);
            }
            inspect(&s, cap, after, cut, expected);
        }
    }
}

int main(void) {
    for (unsigned cap = 0; cap <= 8; ++cap)
        for (unsigned mask = 0; mask < 1u << cap; ++mask)
            for (unsigned cut = 0; cut < (cap ? cap : 1); ++cut) {
                vv_slots s;
                check(vv_slots_init(&s, cap, sizeof(uint64_t)), "init", cap, mask, cut);
                uint64_t values[16] = {0};
                for (unsigned j = 0; j < cap; ++j) {
                    unsigned i = (j + cut) % cap;
                    if (!(mask >> i & 1)) continue;
                    check(vv_slots_vacant(&s, i), "put", cap, mask, cut);
                    ((uint64_t *)s.data)[i] = values[i] = 37 + i;
                    vv_slots_occupy(&s, i);
                }
                inspect(&s, cap, mask, cut, values);
                transitions(&s, mask, cut, values);
                void *data = s.data;
                unsigned char *used = s.used;
                size_t first = s.first;
                fail_resize = 1;
                check(!vv_slots_reserve(&s, cap + 3, sizeof(uint64_t)) &&
                      s.data == data && s.used == used && s.first == first,
                      "refusal", cap, mask, cut);
                inspect(&s, cap, mask, cut, values);
                fail_resize = 0;
                check(vv_slots_reserve(&s, cap + 3, sizeof(uint64_t)), "growth", cap, mask, cut);
                inspect(&s, cap + 3, mask, cut, values);
                transitions(&s, mask, cut, values);
                vv_slots_free(&s);
            }
    printf("%zu independent occupancy, payload and bound checks passed\n", histories);
}
