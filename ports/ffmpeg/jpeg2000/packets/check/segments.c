/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/jpeg2000dec.h"
#include "libavutil/log.h"
#include "libavutil/avassert.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define HT_PLHD_OFF 0
#define HT_MIXED 128

typedef struct Trace {
    char log[4096];
    int log_size;
    int allocations, fail_allocation;
    int passes, increment, reads;
    int widths[100];
} Trace;

static Trace *trace;
static Jpeg2000Cblk *current;
static uint32_t seed = 1123431;

static uint32_t random32(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static int stock_bits(Jpeg2000DecoderContext *s, int n);

static int get_bits(Jpeg2000DecoderContext *s, int n)
{
    trace->widths[trace->reads++] = n;
    return stock_bits(s, n);
}

static int getnpasses(Jpeg2000DecoderContext *s) { return trace->passes; }
static int getlblockinc(Jpeg2000DecoderContext *s) { return trace->increment; }

static void record_log(void *ctx, int level, const char *fmt, ...)
{
    va_list input;
    va_start(input, fmt);
    trace->log_size += vsnprintf(trace->log + trace->log_size,
                                 sizeof(trace->log) - trace->log_size, fmt, input);
    va_end(input);
}

static void *fault_calloc(size_t count, size_t size)
{
    if (++trace->allocations == trace->fail_allocation)
        return NULL;
    return calloc(count, size);
}

static void *fault_realloc(void *old, size_t size)
{
    if (++trace->allocations == trace->fail_allocation)
        return NULL;
    size_t previous = current->data_allocated;
    int resizing_data = old == current->data;
    uint8_t *result = realloc(old, size);
    if (result && resizing_data && size > previous)
        memset(result + previous, 0xa5, size - previous);
    return result;
}

static void release_pointer(void *ptr)
{
    void **ref = ptr;
    free(*ref);
    *ref = NULL;
}

#define av_log record_log
#define avpriv_request_sample(ctx, ...) record_log(ctx, 0, __VA_ARGS__)
#define av_calloc fault_calloc
#define av_realloc fault_realloc
#define av_realloc_array(p, n, k) fault_realloc(p, (n) * (k))
#define av_free free
#define av_freep release_pointer

#include "stock_segments.inc"
#include "j2kp_segment_adapter.h"

typedef struct Case {
    Jpeg2000DecoderContext s;
    Jpeg2000Cblk b;
    Trace trace;
    int status;
} Case;

static void compare(int index, const Case *a, const Case *b, int payload)
{
    const Jpeg2000Cblk *x = &a->b, *y = &b->b;
    int same = a->status == b->status &&
               a->trace.allocations == b->trace.allocations &&
               a->trace.reads == b->trace.reads &&
               !memcmp(a->trace.widths, b->trace.widths, a->trace.reads * sizeof(int)) &&
               !strcmp(a->trace.log, b->trace.log) &&
               bytestream2_tell(&a->s.g) == bytestream2_tell(&b->s.g) &&
               a->s.bit_index == b->s.bit_index &&
               x->npasses == y->npasses && x->lblock == y->lblock &&
               x->modes == y->modes && x->ht_plhd == y->ht_plhd &&
               x->length == y->length && x->nb_terminations == y->nb_terminations &&
               x->nb_terminationsinc == y->nb_terminationsinc &&
               x->nb_lengthinc == y->nb_lengthinc && x->data_allocated == y->data_allocated &&
               !memcmp(x->pass_lengths, y->pass_lengths, sizeof(x->pass_lengths)) &&
               !!x->lengthinc == !!y->lengthinc &&
               (!x->lengthinc || !memcmp(x->lengthinc, y->lengthinc,
                                         x->nb_lengthinc * sizeof(*x->lengthinc)));
    if (same && payload)
        same = !memcmp(x->data, y->data, x->data_allocated) &&
               !memcmp(x->data_start, y->data_start, (x->nb_terminations + 1) * sizeof(int));
    if (!same) {
        fprintf(stderr, "case %d %s: status %d/%d, passes %d/%d, lengths %d/%d, "
                "reads %d/%d, diagnostics <%s>/<%s>\n",
                index, payload ? "payload" : "header", a->status, b->status,
                x->npasses, y->npasses, x->nb_lengthinc, y->nb_lengthinc,
                a->trace.reads, b->trace.reads, a->trace.log, b->trace.log);
        exit(1);
    }
}

int main(void)
{
    static const int styles[] = { 0, 1, 4, 5, 64, 192, 193, 196, 197 };
    static const int fills[] = { 0, 255, 0x40, 0x80, 3, 1, -1 };
    static uint8_t bytes[1024], media[65536];
    int passed = 0, alloc_errors = 0, refusals = 0, payload_errors = 0;
    int ht = 0, mixed = 0, diagnostics = 0;

    for (size_t i = 0; i < sizeof(media); i++)
        media[i] = random32();
    for (int t = 0; t < 32000; t++) {
        int fill = fills[t % 7];
        for (size_t i = 0; i < sizeof(bytes); i++)
            bytes[i] = fill < 0 ? random32() : fill;
        int style = styles[(t / 7) % 9], passes = random32() % 32, added = 1 + random32() % 24;
        int capacity = t % 9 == 0 ? 1024 : 0, lblock = 3 + random32() % 6, increment = random32() % 5;
        int placeholder = (style & 64) && t % 4, terms = random32() % 4;
        int fail = t % 5 == 0 ? 1 + random32() % 4 : 0;
        if (t % 103 == 0) added = 110;
        if (t % 107 == 0) increment = 24;
        if (t % 129 == 0) added = -23;
        if (t % 137 == 0) increment = -23;

        Jpeg2000CodingStyle coding = { .cblk_style = style };
        Case cases[2] = { 0 };
        for (int k = 0; k < 2; k++) {
            Case *c = &cases[k];
            current = &c->b;
            trace = &c->trace;
            trace->passes = added;
            trace->increment = increment;
            trace->fail_allocation = fail;
            c->s.bit_index = t % 8 + 1;
            bytestream2_init(&c->s.g, bytes, sizeof(bytes));
            c->b = (Jpeg2000Cblk) {
                .npasses = passes, .lblock = lblock, .modes = style, .ht_plhd = placeholder,
                .nb_terminations = terms, .pass_lengths = { 9, 7 }, .nb_terminationsinc = 2,
                .lengthinc = calloc(2, sizeof(uint16_t)), .nb_lengthinc = 2,
                .data_start = calloc(terms + 1, sizeof(int)), .data_allocated = capacity,
                .data = capacity ? malloc(capacity) : NULL,
            };
            c->status = k ? j2kp_segments(&c->s, current, &coding) : stock_segments(&c->s, current, &coding);
        }
        compare(t, &cases[0], &cases[1], 0);
        if (!cases[0].status) {
            int available = t % 4 == 0 ? random32() % 8 : sizeof(media);
            int length = t % 53 == 0 ? 65534 : random32() % 32;
            size_t init_size = FFMAX(length + 5, cases[0].b.data_allocated);
            for (int k = 0; k < 2; k++) {
                Case *c = &cases[k];
                trace = &c->trace;
                current = &c->b;
                current->length = length;
                current->data = realloc(current->data, init_size);
                current->data_allocated = init_size;
                memset(current->data, 0x5a, init_size);
                bytestream2_init(&c->s.g, media, available);
                c->status = k ? j2kp_payload(&c->s, current) : stock_payload(&c->s, current);
            }
            compare(t, &cases[0], &cases[1], 1);
            payload_errors += cases[0].status != 0;
            passed++;
        } else if (cases[0].status == AVERROR(ENOMEM)) {
            alloc_errors++;
        } else {
            refusals++;
        }
        ht += (style & 64) != 0;
        mixed += (style & 128) != 0;
        diagnostics += cases[0].trace.log_size != 0;
        for (int k = 0; k < 2; k++) {
            free(cases[k].b.lengthinc);
            free(cases[k].b.data);
            free(cases[k].b.data_start);
        }
    }
    printf("32000 codeblock comparisons, %d headers accepted and payloads compared, "
           "%d payload refusals, %d header allocation failures, %d other header refusals, "
           "%d HT, %d mixed, %d with diagnostics\n",
           passed, payload_errors, alloc_errors, refusals, ht, mixed, diagnostics);
}
