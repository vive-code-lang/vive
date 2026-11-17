/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libswscale/swscale.h"

typedef struct Allocation {
    void *pointer;
    size_t ordinal;
} Allocation;

static Allocation *blocks;
static size_t count, capacity, attempts, reject;

static int request(char kind, size_t n, size_t bytes)
{
    attempts++;
    printf("%c %zu %zu %zu\n", kind, attempts, n, bytes);
    return attempts == reject;
}

static void *track(void *pointer)
{
    if (pointer) {
        if (count == capacity) {
            capacity = capacity ? 2 * capacity : 16;
            blocks = realloc(blocks, capacity * sizeof(*blocks));
            if (!blocks) abort();
        }
        blocks[count++] = (Allocation){pointer, attempts};
    }
    return pointer;
}

void *sws_case_malloc(size_t bytes) { return request('M', 1, bytes) ? NULL : track(av_malloc(bytes)); }
void *sws_case_mallocz(size_t bytes) { return request('Z', 1, bytes) ? NULL : track(av_mallocz(bytes)); }
void *sws_case_calloc(size_t n, size_t bytes) { return request('C', n, bytes) ? NULL : track(av_calloc(n, bytes)); }

void sws_case_freep(void *address)
{
    void *value;
    memcpy(&value, address, sizeof(value));
    size_t id = 0;
    for (size_t i = 0; i < count; i++) {
        if (blocks[i].pointer == value) {
            id = blocks[i].ordinal;
            blocks[i] = blocks[--count];
            break;
        }
    }
    printf("F %d %zu\n", value != NULL, id);
    av_freep(address);
}

static size_t trial(enum AVPixelFormat in, enum AVPixelFormat out, size_t fault)
{
    attempts = 0;
    reject = fault;
    printf("case %d %d %zu\n", in, out, fault);
    SwsContext *ctx = sws_getContext(11, 5, in, 18, 9, out, SWS_BICUBIC, NULL, NULL, NULL);
    int accepted = ctx != NULL;
    sws_freeContext(ctx);
    printf("result %d %zu %zu\n", accepted, attempts, count);
    if (count) abort();
    return attempts;
}

int main(void)
{
    const enum AVPixelFormat formats[][2] = {
        {AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY8},
        {AV_PIX_FMT_RGB24, AV_PIX_FMT_YUV420P},
        {AV_PIX_FMT_YUVA420P10LE, AV_PIX_FMT_RGBA64BE},
        {AV_PIX_FMT_RGBAF16LE, AV_PIX_FMT_YUV444P16LE},
    };
    av_log_set_level(AV_LOG_QUIET);
    for (size_t i = 0; i < sizeof(formats) / sizeof(*formats); i++) {
        size_t n = trial(formats[i][0], formats[i][1], 0);
        for (size_t k = 1; k <= n; k++) trial(formats[i][0], formats[i][1], k);
    }
    free(blocks);
    return ferror(stdout) != 0;
}
