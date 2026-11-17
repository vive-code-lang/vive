/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"

/* Inject each failure at the allocation boundary in the registered source.
 * FFFrameSync continues to use its real allocator. */
static int fail_at, attempts, allocated, freed;

static void *observed_alloc(size_t count, size_t size)
{
    if (++attempts == fail_at)
        return NULL;
    void *p = av_calloc(count, size);
    allocated += p != NULL;
    return p;
}

static void observed_free(void *pointer)
{
    void *p;
    memcpy(&p, pointer, sizeof(p));
    freed += p != NULL;
    av_freep(pointer);
}

#define av_calloc observed_alloc
#define av_freep observed_free
#ifndef REGISTERED_IDENTITY_SOURCE
#define REGISTERED_IDENTITY_SOURCE "libavfilter/vf_identity.c"
#endif
#include REGISTERED_IDENTITY_SOURCE

int main(void)
{
    for (int m = 0; m < 2; m++) {
        for (int n = 0; n <= 5; n++) {
            AVFilterGraph graph = {.nb_threads = 4};
            IdentityContext priv = {0};
            AVFilterContext ctx = {.graph = &graph, .priv = &priv,
                                   .filter = m ? &ff_vf_msad.p : &ff_vf_identity.p};
            AVFilterLink main = {.dst = &ctx, .w = 37, .h = 13, .format = AV_PIX_FMT_YUVA420P10};
            AVFilterLink ref = main;
            AVFilterLink *links[] = {&main, &ref};
            ctx.inputs = links;
            attempts = allocated = freed = 0;
            fail_at = n;
            int rc = config_input_ref(&ref);
            uninit(&ctx);
            printf("%s fail_at=%d rc=%d attempts=%d allocated=%d freed=%d\n",
                   ctx.filter->name, n, rc, attempts, allocated, freed);
            if (rc != (n ? AVERROR(ENOMEM) : 0) || attempts != (n ? n : 5) || allocated != freed)
                return 1;
        }
    }
    return 0;
}
