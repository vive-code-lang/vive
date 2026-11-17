/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <math.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/intfloat.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libswscale/swscale.h"

typedef struct Alloc {
    void *ptr;
    struct Alloc *next;
} Alloc;
static Alloc *live;
static int calls, fail;
static FILE *logs;

void *swv_fault_malloc(size_t n)
{
    if (++calls == fail) return NULL;
    void *p = av_malloc(n);
    if (p) {
        Alloc *item = malloc(sizeof(*item));
        if (!item) abort();
        *item = (Alloc){p, live};
        live = item;
    }
    return p;
}

void swv_fault_free(void *p)
{
    if (!p) return;
    Alloc **ref = &live;
    while (*ref && (*ref)->ptr != p) ref = &(*ref)->next;
    if (!*ref) abort();
    Alloc *old = *ref;
    *ref = old->next;
    free(old);
    av_free(p);
}

void swv_fault_freep(void *ptr)
{
    void *p, *empty = NULL;
    memcpy(&p, ptr, sizeof(p));
    memcpy(ptr, &empty, sizeof(empty));
    swv_fault_free(p);
}

static void capture(void *ctx, int level, const char *fmt, va_list ap)
{
    if (!logs || level > AV_LOG_DEBUG) return;
    fwrite(&level, sizeof(level), 1, logs);
    vfprintf(logs, fmt, ap);
    fputc(0, logs);
}

static void vector(FILE *f, SwsVector *v)
{
    int len = v ? v->length : -1;
    fwrite(&len, sizeof(len), 1, f);
    if (v && len > 0) fwrite(v->coeff, sizeof(*v->coeff), len, f);
}

static uint64_t sample(int i, int pattern)
{
    static const uint64_t words[] = {
        0, 0x8000000000000000ULL, 0x3ff0000000000000ULL, 0xbfe0000000000000ULL,
        0x4004000000000000ULL, 1, 0xbff199999999999aULL, 0x4000000000000000ULL
    };
    if (pattern == 1) return 0;
    if (pattern == 2) return i & 1 ? 0xbff0000000000000ULL : 0x3ff0000000000000ULL;
    if (pattern == 3 && i % 5 == 0) return 0x7ff800000000127aULL;
    if (pattern == 4 && i % 7 == 0) return 0xfff0000000000000ULL;
    if (pattern == 5 && i % 3 == 0) return 0x7ff0000000002345ULL;
    return words[i % (sizeof(words) / sizeof(*words))];
}

#ifndef SWV_FAULT_BUILD
/* Install the returned filter in a normal public scaling context. */
static void picture(FILE *out, SwsFilter *filter)
{
    FILE *saved = logs;
    logs = NULL;
    uint8_t input[3][1024], result[3][1024];
    for (int p = 0; p < 3; p++)
        for (size_t i = 0; i < sizeof(input[p]); i++)
            input[p][i] = (i * 157 + (i >> 3) * 31 + p * 53) & 255;
    memset(result, 0xcd, sizeof(result));
    const uint8_t *src[4] = {input[0], input[1], input[2], NULL};
    uint8_t *dst[4] = {result[0], result[1], result[2], NULL};
    const int stride[4] = {64, 32, 32, 0};
    SwsContext *c = sws_getContext(16, 12, AV_PIX_FMT_YUV420P, 11, 9, AV_PIX_FMT_YUV422P,
                                  SWS_BICUBIC, filter, NULL, NULL);
    int rows = c ? sws_scale(c, src, stride, 0, 12, dst, stride) : -1;
    fwrite(&rows, sizeof(rows), 1, out);
    if (rows > 0)
        for (int p = 0; p < 3; p++)
            for (int y = 0; y < rows; y++)
                fwrite(dst[p] + y * stride[p], 1, p ? 6 : 11, out);
    sws_freeContext(c);
    logs = saved;
}
#endif

int main(void)
{
    char kind;
    int n, pattern, verbose;
    uint64_t bits[6];
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(capture);
    while (scanf(" %c%d%d%d%d", &kind, &n, &pattern, &verbose, &fail) == 5) {
        for (int i = 0; i < 6; i++)
            if (scanf("%" SCNx64, &bits[i]) != 1) return 2;
        char *record = NULL, *log = NULL;
        size_t bytes = 0, log_bytes = 0;
        FILE *out = open_memstream(&record, &bytes);
        logs = open_memstream(&log, &log_bytes);
        if (!out || !logs) abort();
        calls = 0;
        if (kind == 'd') {
            SwsFilter *f = sws_getDefaultFilter(av_int2double(bits[0]), av_int2double(bits[1]),
                         av_int2double(bits[2]), av_int2double(bits[3]), av_int2double(bits[4]),
                         av_int2double(bits[5]), verbose);
            if (f) {
                vector(out, f->lumH); vector(out, f->lumV);
                vector(out, f->chrH); vector(out, f->chrV);
#ifndef SWV_FAULT_BUILD
                picture(out, f);
#endif
            } else vector(out, NULL);
            sws_freeFilter(f);
        } else {
            SwsVector *v = kind == 'g' ? sws_getGaussianVec(av_int2double(bits[0]), av_int2double(bits[1]))
                                       : sws_allocVec(n);
            if (v && kind != 'g') {
                for (int i = 0; i < v->length; i++)
                    v->coeff[i] = av_int2double(kind == 'w' ? bits[1] : sample(i, pattern));
                if (kind == 's' || kind == 'w') sws_scaleVec(v, av_int2double(bits[0]));
                if (kind == 'n') sws_normalizeVec(v, av_int2double(bits[0]));
            }
            vector(out, v);
            sws_freeVec(v);
        }
        if (live) abort();
        fclose(logs);
        if (log_bytes) fwrite(log, 1, log_bytes, out);
        fclose(out);
        uint64_t length = bytes + sizeof(calls);
        fwrite(&length, sizeof(length), 1, stdout);
        fwrite(&calls, sizeof(calls), 1, stdout);
        fwrite(record, 1, bytes, stdout);
        free(record);
        free(log);
        fflush(stdout);
    }
    return 0;
}
