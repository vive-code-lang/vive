/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef TEST_CAVLC
#include "libavcodec/h264_cavlc.c"
#include "avc_cavlc_intra_adapter.h"
typedef unsigned IntraType;
#else
#include "libavcodec/h264_cabac.c"
#include "avc_cabac_intra_prediction_adapter.h"
typedef int IntraType;
#endif

/* The runner extracts this branch from the configured pinned release. */
static int stock_intra(const H264Context *h, H264SliceContext *sl,
                       IntraType *type, int dct8x8_allowed, int decode_chroma)
{
    IntraType mb_type = *type;
    int mb_xy = sl->mb_xy;
#include "original_intra_branch.inc"
    *type = mb_type;
    return 0;
invalid:
    *type = mb_type;
    return -1;
}

static struct Sample {
    H264Context h;
    H264SliceContext sl;
    int8_t history[12];
    uint8_t chroma[7];
} samples[2];

typedef struct Observation {
    char message[128];
    int level, low, range, cursor, luma, chroma;
    uint8_t signalled, history[12], cache[40];
} Observation;

static unsigned side;
static struct {
    Observation data[34];
    int count;
} events[2];

static uint32_t state = 1187;
static uint32_t random_word(void)
{
    state = state * 1664525u + 1013904223u;
    return state >> 8;
}

static void observe(void *ctx, int level, const char *format, va_list args)
{
    struct Sample *s = &samples[side];
    if (events[side].count == 34) abort();
    Observation *e = &events[side].data[events[side].count++];
    vsnprintf(e->message,sizeof(e->message),format,args);
    e->level = level;
#ifdef TEST_CAVLC
    e->cursor = get_bits_count(&s->sl.gb);
#else
    e->low = s->sl.cabac.low;
    e->range = s->sl.cabac.range;
    e->cursor = s->sl.cabac.bytestream - s->sl.cabac.bytestream_start;
#endif
    e->luma = s->sl.intra16x16_pred_mode;
    e->chroma = s->sl.chroma_pred_mode;
    e->signalled = s->chroma[s->sl.mb_xy];
    memcpy(e->history,s->history,sizeof(e->history));
    memcpy(e->cache,s->sl.intra4x4_pred_mode_cache,sizeof(e->cache));
}

int main(void)
{
    static uint32_t mb2br[7] = {0,0,0,2};
    static AVCodecContext codec;
    static SPS sps;
    unsigned small = 0, large = 0, sixteen = 0, errors = 0, observed = 0;
    static const uint16_t edges[] = {0, 0xffff, 0x8000, 0x8080, 0xa020, 0x80, 0x8020, 0x2000};
    unsigned positions = 0;
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(observe);

    for (unsigned sample = 0; sample < 32000; sample++) {
        uint8_t data[128+AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        const int bytes = sample % 13 == 0 ? 4 : 128;
        for (int i = 0; i < bytes; i++) data[i] = random_word();
        data[0] &= 63;
#ifdef TEST_CAVLC
        GetBitContext gb;
        int bits = sample % 9 ? 8*bytes - (int)(sample%7) : (int)(sample%19);
        if (init_get_bits(&gb,data,bits) < 0) abort();
        skip_bits_long(&gb, sample % 8);
#else
        CABACContext cabac;
        if (ff_init_cabac_decoder(&cabac,data,bytes) < 0) abort();
#endif
        uint8_t contexts[sizeof(samples[0].sl.cabac_state)], border[40];
        for (size_t i=0;i<sizeof(contexts);i++) contexts[i] = random_word() % 126;
        for (size_t i=0;i<sizeof(border);i++) border[i] = random_word() % 11 - 2;
        int four = sample % 3 != 0, allowed = sample & 1, chroma = sample % 7 != 0;
        int initial = four ? MB_TYPE_INTRA4x4 : MB_TYPE_INTRA16x16;
        int level = sample % 17 == 0 ? -1 : (sample / 19) % 4;
        unsigned signs = random_word(), top = edges[random_word()%8], left = edges[random_word()%8];
        int chroma_left = random_word() % 4, chroma_top = random_word() % 4;
        int rc[2];
        IntraType type[2] = {initial, initial};
        sps.chroma_format_idc = chroma ? 1 + sample % 2 : (sample & 1 ? 0 : 3);
        memset(events,0,sizeof(events));
        for (side=0; side<2; side++) {
            struct Sample *s = &samples[side];
            s->h.avctx = &codec;
            s->h.ps.sps = &sps;
            s->h.mb2br_xy = mb2br;
            s->h.chroma_pred_mode_table = s->chroma;
            memset(s->history,37,sizeof(s->history));
            memset(s->chroma,79,sizeof(s->chroma));
            s->chroma[1] = chroma_left;
            s->chroma[2] = chroma_top;
#ifdef TEST_CAVLC
            s->sl.gb = gb;
#else
            s->sl.cabac = cabac;
#endif
            memcpy(s->sl.cabac_state,contexts,sizeof(contexts));
            memcpy(s->sl.intra4x4_pred_mode_cache,border,sizeof(border));
            s->sl.intra4x4_pred_mode = s->history;
            s->sl.intra16x16_pred_mode = level;
            s->sl.chroma_pred_mode = 55;
            s->sl.mb_xy = 3;
            s->sl.left_type[LTOP] = signs & 1;
            s->sl.top_type = signs & 2;
            s->sl.left_mb_xy[LTOP] = 1;
            s->sl.top_mb_xy = 2;
            s->sl.top_samples_available = top;
            s->sl.left_samples_available = left;
            s->sl.neighbor_transform_size = (signs >> 2) % 3;
            if (!side)
                rc[side] = stock_intra(&s->h,&s->sl,&type[side],allowed,chroma);
            else {
#ifdef TEST_CAVLC
                rc[side] = ff_vive_cavlc_intra(&s->h,&s->sl,&type[side],allowed);
#else
                rc[side] = ff_vive_avc_intra_prediction(&s->h,&s->sl,&type[side],allowed,chroma);
#endif
            }
        }
        H264SliceContext *a=&samples[0].sl, *b=&samples[1].sl;
#ifdef TEST_CAVLC
        int pos0 = get_bits_count(&a->gb), pos1 = get_bits_count(&b->gb);
#else
        int pos0 = a->cabac.bytestream-data, pos1 = b->cabac.bytestream-data;
#endif
        if (rc[0]!=rc[1] || type[0]!=type[1] || a->intra16x16_pred_mode!=b->intra16x16_pred_mode ||
            a->chroma_pred_mode!=b->chroma_pred_mode || a->cabac.low!=b->cabac.low ||
            a->cabac.range!=b->cabac.range || pos0!=pos1 ||
            memcmp(a->cabac_state,b->cabac_state,sizeof(a->cabac_state)) ||
            memcmp(a->intra4x4_pred_mode_cache,b->intra4x4_pred_mode_cache,sizeof(border)) ||
            memcmp(samples[0].history,samples[1].history,sizeof(samples[0].history)) ||
            memcmp(samples[0].chroma,samples[1].chroma,sizeof(samples[0].chroma)) ||
            memcmp(&events[0],&events[1],sizeof(events[0]))) {
            fprintf(stderr,"intra case %u: return %d/%d type %x/%x cursor %d/%d traces %d/%d\n",
                    sample,rc[0],rc[1],type[0],type[1],pos0,pos1,
                    events[0].count, events[1].count);
            for (int j=0;j<events[0].count && j<events[1].count;j++)
                if(memcmp(&events[0].data[j],&events[1].data[j],sizeof(Observation))) {
                    fprintf(stderr,"event %d: %s / %s\n",j,events[0].data[j].message,events[1].data[j].message);
                    break;
                }
            return 1;
        }
        if (!four) sixteen++; else if (IS_8x8DCT(type[0])) large++; else small++;
        errors += rc[0] < 0;
        observed += events[0].count;
        positions += pos0 != 0;
    }
    printf("Matched %u 4x4, %u 8x8 and %u 16x16 macroblocks, %u refusals, %u nonzero cursors and %u trace/error snapshots.\n",
           small,large,sixteen,errors,positions,observed);
}
