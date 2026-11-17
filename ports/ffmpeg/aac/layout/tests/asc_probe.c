/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "config_components.h"
#include "libavcodec/aac/aacdec.h"
#include "libavcodec/aac/aacdec_usac.h"
#include "libavcodec/get_bits.h"
#include "libavutil/internal.h"
#include "libavutil/bprint.h"

/* Distinguish a refusal after the layout is committed from a header refusal
 * that rolls back the MPEG-4 configuration without advancing the cursor. */
static int layout_fault;
static int observe_output(AACDecContext *ac, uint8_t map[MAX_ELEM_ID*4][3],
                          int tags, enum OCStatus status, int new_frame)
{
    int ret = ff_aac_output_configure(ac, map, tags, status, new_frame);
    return ret < 0 ? ret : layout_fault ? AVERROR(ENOMEM) : ret;
}
#define ff_aac_output_configure observe_output
#include "pinned_asc.inc"
#define decode_ga_specific_config checked_ga
#define decode_eld_specific_config checked_eld
#define decode_audio_specific_config_gb checked_asc
#define decode_audio_specific_config checked_buffer
#include "../asc_adapter.h"
#undef decode_ga_specific_config
#undef decode_eld_specific_config
#undef decode_audio_specific_config_gb
#undef decode_audio_specific_config
#undef ff_aac_output_configure

typedef struct Observation {
    int status, pos;
    AVBPrint log;
} Observation;

static Observation *current;

static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    if (current && level <= AV_LOG_INFO) {
        av_bprintf(&current->log, "%d:", level);
        av_vbprintf(&current->log, fmt, args);
    }
}

static int same_layout(const AVChannelLayout *a, const AVChannelLayout *b)
{
    return a->order == b->order && a->nb_channels == b->nb_channels &&
           (!a->nb_channels || !av_channel_layout_compare(a, b));
}

static int same_state(AVCodecContext *a, AVCodecContext *b)
{
    AACDecContext *x = a->priv_data, *y = b->priv_data;
    OutputConfiguration *p = &x->oc[1], *q = &y->oc[1];
    if (a->sample_rate != b->sample_rate || x->warned_960_sbr != y->warned_960_sbr ||
        x->warned_71_wide != y->warned_71_wide || p->status != q->status || a->profile != b->profile ||
        p->usac.nb_elems != q->usac.nb_elems || p->usac.core_frame_len != q->usac.core_frame_len ||
        !same_layout(&a->ch_layout, &b->ch_layout) || !same_layout(&p->ch_layout, &q->ch_layout) ||
        memcmp(&p->m4ac, &q->m4ac, sizeof(p->m4ac)) || p->layout_map_tags != q->layout_map_tags ||
        memcmp(p->layout_map, q->layout_map, p->layout_map_tags * sizeof(*p->layout_map)))
        return 0;
    for (int t = 0; t < FF_ARRAY_ELEMS(x->che); t++)
        for (int i = 0; i < FF_ARRAY_ELEMS(x->che[t]); i++)
            if (!!x->che[t][i] != !!y->che[t][i] || !!x->tag_che_map[t][i] != !!y->tag_che_map[t][i])
                return 0;
    return 1;
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder_by_name("aac");
    AVCodecContext *ctx[2];
    unsigned cases = 0, accepted = 0, logged = 0, faults = 0, nonterminal = 0, usac = 0;
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(capture);
    for (int i = 0; i < 2; i++) {
        ctx[i] = avcodec_alloc_context3(codec);
        if (!ctx[i] || avcodec_open2(ctx[i], codec, NULL) < 0)
            return 1;
    }

    int32_t p[13];
    while (fread(p, sizeof(p), 1, stdin) == 1) {
        int path = p[0], live = p[1], align = p[3], type = p[4], chan = p[5], start = p[9];
        int64_t size = p[10] == -2 ? (int64_t)INT_MAX + 1 : p[10];
        uint8_t *data = av_mallocz(p[11] + AV_INPUT_BUFFER_PADDING_SIZE);
        Observation seen[2] = { 0 };
        if (!data || fread(data, 1, p[11], stdin) != p[11])
            return 1;
        layout_fault = p[12];
        for (int i = 0; i < 2; i++) {
            AACDecContext *decoder = ctx[i]->priv_data, *ac = live ? decoder : NULL;
            OutputConfiguration *oc = &decoder->oc[1];
            MPEG4AudioConfig *m = &oc->m4ac;
            *m = (MPEG4AudioConfig){ .object_type = type, .chan_config = chan, .sampling_index = p[6],
                                     .sample_rate = 44100, .sbr = p[7], .ps = p[8],
                                     .frame_length_short = 17, .ext_sample_rate = 991 };
            GetBitContext gb;
            current = &seen[i];
            av_bprint_init(&current->log, 0, AV_BPRINT_SIZE_UNLIMITED);
            if (path == 3) {
                seen[i].status = (i ? checked_buffer : decode_audio_specific_config)(
                    ac, ctx[i], oc, data, size, p[2]);
            } else {
                if (init_get_bits(&gb, data, size) < 0)
                    return 1;
                skip_bits_long(&gb, start);
                if (path == 0)
                    seen[i].status = (i ? checked_ga : decode_ga_specific_config)(ac, ctx[i], &gb, align, m, chan);
                else if (path == 1)
                    seen[i].status = (i ? checked_eld : decode_eld_specific_config)(ac, ctx[i], &gb, m, chan);
                else
                    seen[i].status = (i ? checked_asc : decode_audio_specific_config_gb)(ac, ctx[i], oc, &gb, align, p[2]);
                seen[i].pos = get_bits_count(&gb);
            }
            current = NULL;
        }
        if (seen[0].status != seen[1].status || seen[0].pos != seen[1].pos ||
            strcmp(seen[0].log.str, seen[1].log.str) || !same_state(ctx[0], ctx[1])) {
            fprintf(stderr, "case %u path %d AOT %d channel %d status %d/%d cursor %d/%d\n%s\n%s\n",
                    cases, path, type, chan, seen[0].status, seen[1].status, seen[0].pos,
                    seen[1].pos, seen[0].log.str, seen[1].log.str);
            return 1;
        }
        cases++;
        accepted += seen[0].status >= 0;
        faults += seen[0].status == AVERROR(ENOMEM);
        logged += seen[0].log.len > 0;
        usac += path >= 2 && type == AOT_USAC && seen[0].status >= 0;
        nonterminal += seen[0].status < 0 && seen[0].pos > start;
        for (int i = 0; i < 2; i++)
            av_bprint_finalize(&seen[i].log, NULL);
        av_free(data);
    }
    for (int i = 0; i < 2; i++)
        avcodec_free_context(&ctx[i]);
    printf("reader=%s: %u ASC histories, %u accepted (%u USAC), %u refused, %u post-layout ENOMEM, "
           "%u with diagnostics, %u errors after cursor advanced\n",
           UNCHECKED_BITSTREAM_READER ? "unchecked" : "checked", cases, accepted, usac, cases - accepted,
           faults, logged, nonterminal);
    return ferror(stdin) || !cases;
}
