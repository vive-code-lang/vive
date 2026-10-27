/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included before parse_options in the FFmpeg command tools. */
#include "ffcli.h"

typedef struct FFCLIFlat {
    void *ctx;
    char **argv;
    const OptionDef *options;
    int (*operand)(void *, const char *);
} FFCLIFlat;

bool ffcli_flat_head(uint64_t host, uint64_t i, uint64_t *a, uint64_t *b, uint64_t *c)
{
    const FFCLIFlat *h = (void *)(uintptr_t)host;
    const unsigned char *s = (const unsigned char *)h->argv[i];
    *a = s[0];
    *b = *a ? s[1] : 0;
    *c = *b ? s[2] : 0;
    return true;
}

bool ffcli_flat_option(uint64_t host, uint64_t i, uint64_t *used, uint64_t *why)
{
    const FFCLIFlat *h = (void *)(uintptr_t)host;
    int ret = parse_option(h->ctx, h->argv[i] + 1, h->argv[i + 1], h->options);
    if (ret < 0) {
        *why = -(int64_t)ret;
        return false;
    }
    *used = ret;
    return true;
}

bool ffcli_flat_operand(uint64_t host, uint64_t i, uint64_t *why)
{
    const FFCLIFlat *h = (void *)(uintptr_t)host;
    int ret = h->operand ? h->operand(h->ctx, h->argv[i]) : 0;
    if (ret < 0)
        *why = -(int64_t)ret;
    return ret >= 0;
}
