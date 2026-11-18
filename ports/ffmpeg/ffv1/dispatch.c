/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ffv1_rice_vive.h"

/* Diagnostic relink only. The release object has no trace or fault control. */
static atomic_uint_fast64_t enc[20], dec[20];
static const char *refuse;

static void report(void)
{
    for (unsigned bits=1; bits<=19; ++bits) {
        uint64_t put = atomic_load(&enc[bits]), get = atomic_load(&dec[bits]);
        if (put || get)
            fprintf(stderr, "FFV1_RICE %u %llu %llu\n",bits,(unsigned long long)put,(unsigned long long)get);
    }
}

__attribute__((constructor)) static void start(void)
{
    refuse = getenv("VIVE_FFV1_RICE_REFUSE");
    atexit(report);
}

bool ffv1_actual_put(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffv1_actual_get(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

bool vive_ffv1_rice_put(uint64_t v, uint64_t b, uint64_t s, uint64_t cap,
                        uint64_t *wire, uint64_t *len, uint64_t *next)
{
    atomic_fetch_add(&enc[b],1);
    if (refuse && !strcmp(refuse,"put"))
        return false;
    return ffv1_actual_put(v,b,s,cap,wire,len,next);
}

bool vive_ffv1_packet_rice_get(const uint8_t *src, size_t bytes, uint64_t pos, uint64_t stop, uint64_t b, uint64_t s,
                        uint64_t *v, uint64_t *used, uint64_t *next)
{
    atomic_fetch_add(&dec[b],1);
    if (refuse && !strcmp(refuse,"get"))
        return false;
    return ffv1_actual_get(src,bytes,pos,stop,b,s,v,used,next);
}
