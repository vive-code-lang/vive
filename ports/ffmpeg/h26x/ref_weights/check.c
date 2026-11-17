/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/internal.h"
#include "libavcodec/get_bits.h"
#include "libavcodec/golomb.h"
#include "libavcodec/h264_parse.h"
#include "libavcodec/mpegutils.h"

#define ff_h264_pred_weight_table checked_weights
#include "ref_weights_adapter.h"
#undef ff_h264_pred_weight_table

typedef struct {
    int status, end, lists, refs[2];
    H264PredWeightTable weights;
    char log[8192];
} Observation;

static char *messages;
static size_t used;
static unsigned seed = 0x472901cf;

static unsigned draw(void)
{
    return seed = seed * 1664525 + 1013904223;
}

static void capture(void *ctx, int level, const char *format, va_list args)
{
    int n = vsnprintf(messages + used, sizeof(((Observation *)0)->log) - used, format, args);
    if (n > 0)
        used = FFMIN(used + n, sizeof(((Observation *)0)->log) - 1);
}

static void observe(Observation *o, int checked, int table, GetBitContext gb,
                    const PPS *pps, const SPS *sps, int kind, int structure,
                    const int count[2])
{
    memset(o, 0x96, sizeof(*o));
    messages = o->log;
    messages[used = 0] = 0;
    if (table) {
        o->status = (checked ? checked_weights : ff_h264_pred_weight_table)(
            &gb, sps, count, kind, &o->weights, structure, NULL);
    } else {
        o->status = (checked ? avc_ref_counts : ff_h264_parse_ref_count)(
            &o->lists, o->refs, &gb, pps, kind, structure, NULL);
    }
    o->end = get_bits_count(&gb);
}

int main(void)
{
    av_log_set_callback(capture);
    unsigned failed_counts = 0, failed_weights = 0;
    for (int i = 0; i < 25000; i++) {
        const unsigned flags = draw();
        uint8_t data[1024 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        const int size = draw() >> 21;
        GetBitContext gb;
        for (int j = 0; j < (size + 7) / 8; j++)
            data[j] = draw() >> 24;
        if (init_get_bits(&gb, data, size) < 0)
            return 1;
        skip_bits_long(&gb, FFMIN(size, (flags >> 13) & 7));
        const int kind = 1 + (i % 3), structure = 1 + ((i / 3) % 3);
        const unsigned max = structure == PICT_FRAME ? 16 : 32;
        const int count[2] = { (flags >> 5) % (max + 1), (flags >> 11) % (max + 1) };
        PPS pps = { .ref_count = { (flags >> 20) & 63, (flags >> 26) & 63 } };
        SPS sps = { .chroma_format_idc = flags & 3 };
        for (int table = 0; table < 2; table++) {
            Observation stock, port;
            observe(&stock, 0, table, gb, &pps, &sps, kind, structure, count);
            observe(&port, 1, table, gb, &pps, &sps, kind, structure, count);
            if (memcmp(&stock, &port, sizeof(stock))) {
                fprintf(stderr, "case %d, %s: stock %d at %d, Surface %d at %d\n%s\n%s\n",
                        i, table ? "weights" : "counts", stock.status, stock.end,
                        port.status, port.end, stock.log, port.log);
                for (unsigned j = 0; j < sizeof(stock); j++)
                    if (((unsigned char *)&stock)[j] != ((unsigned char *)&port)[j]) {
                        fprintf(stderr, "first differing byte %u\n", j);
                        break;
                    }
                return 1;
            }
            if (stock.status < 0) {
                if (table)
                    failed_weights++;
                else
                    failed_counts++;
            }
        }
    }
    printf("25000 counts (%u errors) and 25000 weight tables (%u errors) matched "
           "stock fields, bytes, cursor and diagnostics\n", failed_counts, failed_weights);
    return 0;
}
