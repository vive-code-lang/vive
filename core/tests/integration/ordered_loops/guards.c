/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_core.h"
#include <stdio.h>

struct trip {
    uint64_t start, limit;
    bool down;
    uint64_t step;
    bool negative;
    uint64_t phase;
    enum vv_loop_relation relation;
    bool post, finite;
    uint64_t count;
};

struct span {
    uint64_t count, extent, width, base;
    bool negative_scale;
    uint64_t scale;
    bool negative_offset;
    uint64_t offset;
    bool down;
    uint64_t step;
    bool fits;
};

#include "queries.h"

int main(void) {
    for (size_t i = 0; i < sizeof trips / sizeof trips[0]; ++i) {
        const struct trip *t = &trips[i];
        uint64_t count = 0;
        bool finite = vv_rt_loop_count(t->start, t->limit, t->down, t->step,
                                       t->negative, t->phase, t->relation, t->post, &count);
        if (finite != t->finite || (finite && count != t->count)) {
            fprintf(stderr, "trip %zu returned finite=%d, count=%llu\n",
                    i, finite, (unsigned long long)count);
            return 1;
        }
    }
    for (size_t i = 0; i < sizeof spans / sizeof spans[0]; ++i) {
        const struct span *s = &spans[i];
        bool fits = vv_rt_loop_span(s->count, s->extent, s->width, s->base,
                                    s->negative_scale, s->scale, s->negative_offset,
                                    s->offset, s->down, s->step);
        if (fits != s->fits) {
            fprintf(stderr, "span %zu returned fits=%d\n", i, fits);
            return 1;
        }
    }
}
