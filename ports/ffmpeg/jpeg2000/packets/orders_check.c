/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise both schedulers with FFmpeg's tile layout and the same packet
 * callback. Compare every packet, diagnostic, error and byte cursor. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/jpeg2000dec.h"
#include "libavutil/log.h"

typedef struct {
    char (*events)[144];
    size_t count, capacity;
    int packets, fail_at;
} Trace;

static Trace *trace;

static void record(const char *fmt, ...)
{
    va_list args;
    if (trace->count == trace->capacity) {
        trace->capacity = 2 * trace->capacity + 32;
        trace->events = realloc(trace->events, trace->capacity * sizeof(*trace->events));
        if (!trace->events)
            abort();
    }
    va_start(args, fmt);
    vsnprintf(trace->events[trace->count++], sizeof(*trace->events), fmt, args);
    va_end(args);
}

static void record_log(void *unused, int level, const char *fmt, ...)
{
    char message[92];
    va_list args;
    va_start(args, fmt);
    vsnprintf(message, sizeof(message), fmt, args);
    va_end(args);
    record("log %d %s", level, message);
}

static void record_request(void *unused, const char *fmt, ...)
{
    char message[92];
    va_list args;
    va_start(args, fmt);
    vsnprintf(message, sizeof(message), fmt, args);
    va_end(args);
    record("sample %s", message);
}

static int jpeg2000_decode_packet(Jpeg2000DecoderContext *s, Jpeg2000Tile *tile, int *part,
                                  const Jpeg2000CodingStyle *style, Jpeg2000ResLevel *level,
                                  int precinct, int layer, const uint8_t *exp, int guards)
{
    int c = style - tile->codsty;
    int r = level - tile->comp[c].reslevel;
    record("packet %d %d %d %d %d %d %d %d", c, r, precinct, layer,
           (int)(exp - tile->qntsty[c].expn), guards, *part, s->bit_index);
    *part = (*part + 1) % 32;
    return ++trace->packets == trace->fail_at ? -27811 : 0;
}

#define av_log record_log
#define avpriv_request_sample record_request
#define jpeg2000_decode_packets stock_decode_packets
#include "stock_scheduler.inc"
#undef jpeg2000_decode_packets
#include "j2kp_orders_adapter.h"

static unsigned random32(void)
{
    static uint32_t state = 0x1234567;
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static void setup_tile(Jpeg2000DecoderContext *s, Jpeg2000Tile *tile,
                       Jpeg2000Component comps[4], Jpeg2000ResLevel levels[4][8], int test)
{
    tile->comp = comps;
    s->ncomponents = 1 + random32() % 4;
    tile->coord[0][0] = random32() % 12;
    tile->coord[1][0] = random32() % 12;
    tile->coord[0][1] = tile->coord[0][0] + 1 + random32() % 30;
    tile->coord[1][1] = tile->coord[1][0] + 1 + random32() % 29;
    int layers = 1 + random32() % 4;

    for (int c = 0; c < s->ncomponents; c++) {
        int n = 1 + random32() % 5;
        tile->codsty[c].nreslevels = n;
        tile->codsty[c].nlayers = layers;
        s->cdx[c] = 1 << (random32() % 3);
        s->cdy[c] = 1 << (random32() % 3);
        comps[c].coord_o[0][0] = ff_jpeg2000_ceildiv(tile->coord[0][0], s->cdx[c]);
        comps[c].coord_o[1][0] = ff_jpeg2000_ceildiv(tile->coord[1][0], s->cdy[c]);
        tile->qntsty[c].nguardbits = random32() % 8;
        comps[c].reslevel = levels[c];
        for (int r = 0; r < n; r++) {
            Jpeg2000ResLevel *level = &levels[c][r];
            level->log2_prec_width = random32() % 5;
            level->log2_prec_height = random32() % 5;
            level->num_precincts_x = 1 + random32() % 4;
            level->num_precincts_y = 1 + random32() % 3;
            if (test % 17 == 0)
                level->log2_prec_width = 31;
        }
    }
    if (test % 29 == 0)
        s->cdx[0] = 0;
}

static void setup_pocs(Jpeg2000Tile *tile, int components, int order, int explicit_poc)
{
    tile->codsty[0].prog_order = order;
    tile->poc.nb_poc = explicit_poc ? 1 + random32() % 4 : 0;
    for (int i = 0; i < tile->poc.nb_poc; i++) {
        Jpeg2000POCEntry *e = &tile->poc.poc[i];
        e->Ppoc = order;
        e->CSpoc = random32() % components;
        e->RSpoc = random32() % 4;
        e->CEpoc = random32() % 7;
        e->REpoc = random32() % 7;
        e->LYEpoc = random32() % 7;
    }
}

int main(void)
{
    unsigned long packets = 0, cases = 0, messages = 0, errors = 0;
    uint8_t stream[13] = {0};
    Trace traces[2] = {0};

    for (int test = 0; test < 1000; test++) {
        Jpeg2000DecoderContext s = {0};
        Jpeg2000Tile tile = {0};
        Jpeg2000Component comps[4] = {0};
        Jpeg2000ResLevel levels[4][8] = {0};
        setup_tile(&s, &tile, comps, levels, test);
        for (int order = 0; order <= 5; order++) {
            /* The SIZ reader rejects zero separation; only RPCL and PCRL
             * independently handle it. CPRL assumes it already passed. */
            if (!s.cdx[0] && order == JPEG2000_PGOD_CPRL)
                continue;
            for (int explicit_poc = 0; explicit_poc < 2; explicit_poc++) {
                int rc[2], offset[2];
                setup_pocs(&tile, s.ncomponents, order, explicit_poc);
                for (int ported = 0; ported <= 1; ported++) {
                    trace = &traces[ported];
                    trace->count = trace->packets = 0;
                    trace->fail_at = test % 4 == 0 ? 1 + test % 7 : -1;
                    bytestream2_init(&s.g, stream, sizeof(stream));
                    s.bit_index = 1;
                    rc[ported] = (ported ? jpeg2000_decode_packets : stock_decode_packets)(&s, &tile);
                    offset[ported] = bytestream2_tell(&s.g);
                }
                if (rc[0] != rc[1] || offset[0] != offset[1] || traces[0].count != traces[1].count) {
                    fprintf(stderr, "case %d order %d POC %d: status %d/%d offset %d/%d events %zu/%zu\n",
                            test, order, explicit_poc, rc[0], rc[1], offset[0], offset[1],
                            traces[0].count, traces[1].count);
                    return 1;
                }
                for (size_t n = 0; n < traces[0].count; n++) {
                    if (strcmp(traces[0].events[n], traces[1].events[n])) {
                        fprintf(stderr, "case %d order %d POC %d event %zu: %s != %s\n",
                                test, order, explicit_poc, n, traces[0].events[n], traces[1].events[n]);
                        return 1;
                    }
                }
                cases++;
                packets += trace->packets;
                messages += trace->count - trace->packets;
                errors += rc[0] < 0;
            }
        }
    }
    printf("%lu walks matched, %lu packets, %lu diagnostics, %lu error returns and matching EOC byte offsets.\n",
           cases, packets, messages, errors);
    free(traces[0].events);
    free(traces[1].events);
    return 0;
}
