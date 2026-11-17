/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define USE_FIXED 1
#include "config_components.h"
#include "aacdec.h"
#include "aacdec_tab.h"
#include "aacdec_usac.h"
#include "libavcodec/aac.h"
#include "libavcodec/aac_defines.h"
#include "libavcodec/aactab.h"
#include "libavutil/intfloat.h"
#include "libavutil/refstruct.h"
#include "libavutil/mem.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Inputs {
    int fixed, rate, channels, extra, explode, parse_status, map_status, applied_channels, fail_tx;
} Inputs;
typedef struct Event {
    int op, a, b, c;
    uint32_t value;
} Event;
typedef struct State {
    int result, bound, rate, channels, sampling, config, ps, sbr, new_channels, tx_mask;
    uint32_t seed;
} State;
typedef struct Observation {
    Event events[64];
    int count;
    State state;
} Observation;
static const Inputs *input;
static Observation *out;
static AACDecContext *current;
static int tx_index;
static unsigned calls, faults;

static void event(int op, int a, int b, int c, uint32_t value)
{
    av_assert0(out->count < FF_ARRAY_ELEMS(out->events));
    out->events[out->count++] = (Event){ op, a, b, c, value };
}

static int parse(AACDecContext *ac, AVCodecContext *avctx, OutputConfiguration *oc,
                 const uint8_t *extra, int64_t bits, int sync)
{
    av_assert0(ac == current && ac->avctx == avctx && oc == &ac->oc[1] && extra == avctx->extradata);
    event('P', avctx->sample_rate, sync, bits, 0);
    return input->parse_status;
}

static int default_map(AACDecContext *ac, AVCodecContext *avctx, uint8_t (*map)[3], int *tags, int cfg)
{
    av_assert0(ac == current && avctx == ac->avctx);
    *tags = 1;
    map[0][0] = cfg;
    event('M', cfg, 0, 0, 0);
    return input->map_status;
}

static int apply_map(AACDecContext *ac, uint8_t (*map)[3], int tags, int kind, int new_frame)
{
    av_assert0(ac == current && tags == 1);
    event('A', map[0][0], kind, new_frame, 0);
    if (input->applied_channels)
        ac->avctx->ch_layout.nb_channels = input->applied_channels;
    return -73; /* Caller must preserve stock's ignored result. */
}

static int tx_init(AVTXContext **ctx, av_tx_fn *fn, enum AVTXType type,
                   int inverse, int length, const void *scale, uint64_t flags)
{
    int i = tx_index++;
    av_assert0(!flags && !*ctx && !*fn);
    event('T', type, inverse, length, av_float2int(*(const float *)scale));
    if (i == input->fail_tx)
        return -100 - i;
    *ctx = (AVTXContext *)(uintptr_t)(i + 1);
    return 0;
}

static void tx_uninit(AVTXContext **ctx)
{
    event('U', (uintptr_t)*ctx, 0, 0, 0);
    *ctx = NULL;
}

static void close_sbr(ChannelElement *che)
{
    event('S', che->ch[0].saved[0], 0, 0, 0);
    che->ch[0].saved[0] = -1;
}

static void dispose(void *raw)
{
    void **p = raw;
    event('F', !!*p, 0, 0, 0);
    av_freep(raw);
}

static void drop(void *raw)
{
    void **p = raw;
    event('D', !!*p, 0, 0, 0);
    av_refstruct_unref(raw);
}

static void close_layout(AVChannelLayout *layout)
{
    event('L', layout->nb_channels, 0, 0, 0);
    av_channel_layout_uninit(layout);
}

static int reset_usac(AACDecContext *ac, OutputConfiguration *oc)
{
    av_assert0(oc == &ac->oc[1]);
    for (int t = 0; t < 4; t++)
        for (int i = 0; i < MAX_ELEM_ID; i++) {
            ChannelElement *c = ac->che[t][i];
            if (c)
                for (int j = 0; j < 2; j++)
                    for (int k = 0; k < FF_ARRAY_ELEMS(c->ch[j].saved); k++)
                        av_assert0(c->ch[j].saved[k] == 0);
        }
    event('R', 0, 0, 0, 0);
    return 0;
}

#define ff_aacdec_common_init_once() event('I', 0, 0, 0, 0)
#define ff_aac_usac_reset_state reset_usac
#define decode_audio_specific_config parse
#define ff_aac_set_default_channel_config default_map
#define ff_aac_output_configure apply_map
#define av_tx_init tx_init
#define av_tx_uninit tx_uninit
#define av_refstruct_unref drop
#define av_channel_layout_uninit close_layout
#define av_freep dispose
#define av_log(avctx, level, msg, ...) event('E', level, 0, 0, 0)
#include "original.inc"
#include "lifecycle_adapter.h"

static const size_t offsets[] = {
    offsetof(AACDecContext, mdct96), offsetof(AACDecContext, mdct120), offsetof(AACDecContext, mdct128),
    offsetof(AACDecContext, mdct480), offsetof(AACDecContext, mdct512), offsetof(AACDecContext, mdct768),
    offsetof(AACDecContext, mdct960), offsetof(AACDecContext, mdct1024), offsetof(AACDecContext, mdct_ltp)
};

static void startup(AACDecContext *ac, Inputs *which, Observation *capture, int candidate)
{
    AVCodecContext av = {0};
    MPEG4AudioConfig *m = &ac->oc[1].m4ac;
    static uint8_t extra[8];
    *capture = (Observation){0};
    out = capture;
    input = which;
    current = ac;
    tx_index = 0;
    av.sample_rate = which->rate;
    av.ch_layout.nb_channels = which->channels;
    av.extradata_size = which->extra;
    av.extradata = extra;
    av.err_recognition = which->explode ? AV_EF_EXPLODE : 0;
    av.priv_data = ac;
    ac->avctx = NULL;
    ac->is_fixed = which->fixed;
    ac->random_state = 24;
    *m = (MPEG4AudioConfig){.sample_rate=123, .channels=97, .sbr=4, .ps=3, .chan_config=5};
    int result = candidate ? ff_aac_decode_init(&av) : stock_init(&av);
    int mask = 0;
    for (int i = 0; i < FF_ARRAY_ELEMS(offsets); i++) {
        AVTXContext *tx = *(AVTXContext **)((uint8_t *)ac + offsets[i]);
        mask |= !!tx << i;
    }
    capture->state = (State){result, ac->avctx == &av, m->sample_rate, m->channels,
        m->sampling_index, m->chan_config, m->ps, m->sbr, av.ch_layout.nb_channels,
        mask, ac->random_state};
    if (candidate)
        decode_close(&av);
    else
        stock_close(&av);
}

static void check(AACDecContext *ac, Inputs i)
{
    Observation stock, candidate;
    startup(ac, &i, &stock, 0);
    startup(ac, &i, &candidate, 1);
    if (memcmp(&stock, &candidate, sizeof(stock))) {
        fprintf(stderr,"rate=%d fixed=%d channels=%d extra=%d fail=%d events=%d/%d status=%d/%d\n",
                i.rate, i.fixed, i.channels, i.extra, i.fail_tx, stock.count,candidate.count,
                stock.state.result,candidate.state.result);
        abort();
    }
    calls++;
    faults += stock.state.result <= -100 && stock.state.result >= -108;
}

static void exercise_flush_close(AACDecContext *ac, Observation *capture, int candidate)
{
    AVCodecContext av = { .priv_data = ac };
    *capture = (Observation){0};
    out = capture;
    ac->proc.sbr_ctx_close = close_sbr;
    for (int t = 0; t < 4; t++) {
        ChannelElement *c = ac->che[t][(t * 7 + 5) % MAX_ELEM_ID] = av_mallocz(sizeof(*c));
        for (int j = 0; j < 2; j++)
            memset(c->ch[j].saved, 42, sizeof(c->ch[j].saved));
    }
    for (int i = 0; i < 2; i++) {
        ac->oc[i].usac.nb_elems = i + 2;
        ac->oc[i].ch_layout.nb_channels = 11 + i;
        for (int j = 0; j < i + 2; j++)
            ac->oc[i].usac.elems[j].ext.pl_buf = av_refstruct_allocz(1);
    }
    if (candidate)
        flush(&av);
    else
        stock_flush(&av);
    for (int t=0; t<4; t++) {
        ChannelElement *c = ac->che[t][(t*7+5)%MAX_ELEM_ID];
        c->ch[0].saved[0] = t + 1;
    }
    if (candidate)
        decode_close(&av);
    else
        stock_close(&av);
}

int main(void)
{
    AACDecContext *ac = av_mallocz(sizeof(*ac));
    for (int fixed=0; fixed < 2; fixed++) {
        for (int fail=-1; fail < 9; fail++)
            check(ac,(Inputs){.fixed=fixed,.rate=48000,.channels=2,.fail_tx=fail});
        for (int i=0; i < 80; i++)
            check(ac,(Inputs){.fixed=fixed,.rate=i%2 ? 92017 : 91999,.channels=i,.fail_tx=-1});
        const int rates[] = {-1,0,9390,9391,11501,11502,37566,75133,96000,96001};
        for (int i=0; i < FF_ARRAY_ELEMS(rates); i++)
            check(ac,(Inputs){.fixed=fixed,.rate=rates[i],.channels=7,.fail_tx=-1});
        for (int e=0; e<2; e++) {
            check(ac,(Inputs){.fixed=fixed,.rate=0,.channels=2,.map_status=-19,.explode=e,.fail_tx=-1});
            check(ac,(Inputs){.fixed=fixed,.rate=16000,.channels=2,.applied_channels=66,.explode=e,.fail_tx=-1});
            check(ac,(Inputs){.fixed=fixed,.rate=16000,.channels=2,.extra=7,.parse_status=e ? -7 : 41,.fail_tx=-1});
        }
    }
    Observation stock, candidate;
    exercise_flush_close(ac,&stock,0);
    exercise_flush_close(ac,&candidate,1);
    av_assert0(!memcmp(&stock,&candidate,sizeof(stock)));
    av_free(ac);
    printf("%u startup and cleanup histories matched, including %u transform allocation faults; "
           "all nine transform scales, overlap resets, USAC payload references and close order matched\n", calls, faults);
}
