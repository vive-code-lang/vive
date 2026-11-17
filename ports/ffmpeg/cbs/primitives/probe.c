/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <stdarg.h>
#include <string.h>
#ifdef PROBE_FORMAT
#include "libavformat/cbs.h"
#endif
#include "libavcodec/cbs_internal.h"
#include "libavutil/log.h"

static CodedBitstreamContext ctx;
static const int indices[] = { 2, -13, INT_MAX };
static const char path[] = "array[x].member[y][literal]";
static char events[2048];
static size_t used;
static GetBitContext *live;
static uint32_t *target;

static void message(void *unused, int level, const char *fmt, va_list ap)
{
    int n = vsnprintf(events + used, sizeof(events) - used, fmt, ap);
    if (n < 0 || (size_t)n >= sizeof(events) - used)
        abort();
    used += n;
}

#if CBS_TRACE
static void read_trace(void *opaque, GetBitContext *start, int length, const char *name,
                       const int *subs, int64_t value)
{
    printf("R %d %u %d %d\n", get_bits_count(live), *target, get_bits_count(start), length);
    CBS_FUNC(trace_read_log)(opaque, start, length, name, subs, value);
}

static void write_trace(void *opaque, PutBitContext *pb, int length, const char *name,
                        const int *subs, int64_t value)
{
    printf("W %d %d\n", put_bits_count(pb), length);
    CBS_FUNC(trace_write_log)(opaque, pb, length, name, subs, value);
}
#endif

static void observation(int status, int position, uint32_t value)
{
    printf("S %d %d %u %zu\n", status, position, value, used);
    fwrite(events, 1, used, stdout);
    used = 0;
}

static void reads(void)
{
    uint8_t data[8 + AV_INPUT_BUFFER_PADDING_SIZE];
    for (int width = 1; width <= 32; ++width) {
        for (int pos = 0; pos < 8; ++pos) {
            for (int test = 0; test < 12; ++test) {
                GetBitContext gb;
                uint32_t result = 0xc0decafeU;
                int available = test < 3 ? width - 1 : width + (test & 1);
                for (int i = 0; i < sizeof(data); ++i)
                    data[i] = test < 6 ? 0xff : (test < 9 ? 0 : 39 * i + test * width);
                init_get_bits(&gb, data, pos + available);
                skip_bits_long(&gb, pos);
                live = &gb;
                target = &result;
                ctx.trace_enable = (pos + test) & 1;
                int status;
                switch (test % 3) {
                case 0:
                    status = CBS_FUNC(read_unsigned)(&ctx, &gb, width, path, indices, &result,
                                                     test & 2 ? 1 : 0, test & 4 ? 17 : UINT_MAX);
                    break;
                case 1:
                    status = CBS_FUNC(read_signed)(&ctx, &gb, width, path, indices, (int32_t *)&result,
                                                   test & 2 ? 0 : INT_MIN, test & 4 ? 7 : INT_MAX);
                    break;
                default:
                    status = CBS_FUNC(read_simple_unsigned)(&ctx, &gb, width, "simple[fixed]", &result);
                }
                observation(status, get_bits_count(&gb), result);
            }
        }
    }
}

#if CBS_WRITE
static void writes(void)
{
    for (int width = 1; width <= 32; ++width) {
        uint32_t mask = UINT_MAX >> (32 - width);
        uint32_t values[] = { 0, 1, mask, mask + 1, mask / 2, mask / 2 + 1, UINT_MAX, 0x80000000 };
        for (unsigned vi = 0; vi < FF_ARRAY_ELEMS(values); ++vi) {
            uint32_t value = values[vi];
            for (int mode = 0; mode < 3; ++mode) {
                for (int test = 0; test < 3; ++test) {
                    int room = width + test - 1, bytes = (room + 7) / 8;
                    uint8_t data[16];
                    memset(data, 0xa5, sizeof(data));
                    PutBitContext pb;
                    init_put_bits(&pb, data, bytes);
                    put_bits(&pb, 8 * bytes - room, 0);
                    ctx.trace_enable = (vi + mode + test) & 1;
                    int status;
                    if (mode == 0)
                        status = CBS_FUNC(write_unsigned)(&ctx, &pb, width, path, indices, value, 1, mask);
                    else if (mode == 1)
                        status = CBS_FUNC(write_signed)(&ctx, &pb, width, path, indices, (int32_t)value,
                                                       -(int32_t)(mask / 2) - 1, (int32_t)(mask / 2));
                    else
                        status = CBS_FUNC(write_simple_unsigned)(&ctx, &pb, width, "simple[fixed]", value);
                    observation(status, put_bits_count(&pb), value);
                    flush_put_bits(&pb);
                    fwrite(data, 1, sizeof(data), stdout);
                }
            }
        }
    }
}
#endif

#if CBS_TRACE
static void lines(void)
{
    uint8_t data[64 + AV_INPUT_BUFFER_PADDING_SIZE];
    const int sub[] = { 2, INT_MIN, -1 };
    const char *paths[] = { "single", "array[i][j][fixed]",
                            "an_extremely_long_indexed_syntax_element[i].inside_another_node[j]" };
    const int widths[] = { 0, 1, 7, 31, 58, 59, 60, 61, 254, 255 };
    for (int i = 0; i < sizeof(data); ++i)
        data[i] = 47 * i + 0xa1;
    for (unsigned n = 0; n < FF_ARRAY_ELEMS(widths); ++n) {
        for (unsigned k = 0; k < FF_ARRAY_ELEMS(paths); ++k) {
            uint8_t output[sizeof(data)];
            GetBitContext gb;
            PutBitContext pb;
            int width = widths[n];
            init_get_bits(&gb, data, k == 0 ? 13 : 400);
            skip_bits_long(&gb, 6);
            CBS_FUNC(trace_read_log)(&ctx, &gb, width, paths[k], k ? sub : NULL, INT_MIN);
            observation(0, get_bits_count(&gb), width);
            memset(output, 0xa5, sizeof(output));
            init_put_bits(&pb, output, sizeof(output));
            for (int i = 0; i < 40; ++i)
                put_bits(&pb, 8, data[i]);
            put_bits(&pb, 5, 19);
            CBS_FUNC(trace_write_log)(&ctx, &pb, width, paths[k], k ? sub : NULL, UINT_MAX);
            observation(0, put_bits_count(&pb), width);
            fwrite(output, 1, sizeof(output), stdout);
        }
    }
}
#endif

int main(void)
{
    av_log_set_callback(message);
    ctx.trace_context = &ctx;
    ctx.trace_level = AV_LOG_INFO;
#if CBS_TRACE
    ctx.trace_read_callback = read_trace;
    ctx.trace_write_callback = write_trace;
#endif
    reads();
#if CBS_WRITE
    writes();
#endif
#if CBS_TRACE
    lines();
#endif
    return ferror(stdout);
}
