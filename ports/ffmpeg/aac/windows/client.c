/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavcodec/aac/aacdec.h"
#include "libavutil/mem.h"

static void seed(void *dst, size_t count, int fixed, uint32_t *state)
{
    for (size_t i = 0; i < count; i++) {
        *state = *state * 1664525u + 1013904223u;
        int32_t integer = (int32_t)(*state & 0x3ffffff) - 0x2000000;
        float sample = (float)integer / 16777216.0f;
        memcpy((uint8_t *)dst + 4 * i, fixed ? (void *)&integer : (void *)&sample, 4);
    }
}

static int exercise(int fixed)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(fixed ? "aac_fixed" : "aac");
    AVCodecContext *avctx = avcodec_alloc_context3(codec);
    ChannelElement *ce = av_mallocz(sizeof(*ce));
    uint32_t *pcm = av_mallocz(2048 * sizeof(*pcm));
    if (!ce || !pcm || avcodec_open2(avctx, codec, NULL) < 0) return 2;
    AACDecContext *ac = avctx->priv_data;
    SingleChannelElement *ch = &ce->ch[0];
    ch->output = (float *)pcm;
    ce->ch[1].output = (float *)(pcm + 1024);
    const int lengths[] = { 1024, 960, 768, 512, 512, 480 };
    void (*run[])(AACDecContext *, SingleChannelElement *) = {
        ac->dsp.imdct_and_windowing, ac->dsp.imdct_and_windowing_960, ac->dsp.imdct_and_windowing_768,
        ac->dsp.imdct_and_windowing_ld, ac->dsp.imdct_and_windowing_eld, ac->dsp.imdct_and_windowing_eld };
    for (unsigned mode = 0; mode < sizeof(lengths) / sizeof(*lengths); mode++) {
        int n = lengths[mode];
        ac->oc[1].m4ac.frame_length_short = n == 480;
        for (unsigned config = 0; config < 64; config++) {
            uint32_t state = 317u * (mode + 1) + config;
            ch->ics.window_sequence[0] = config & 3;
            ch->ics.window_sequence[1] = (config >> 2) & 3;
            ch->ics.use_kb_window[0] = (config >> 4) & 1;
            ch->ics.use_kb_window[1] = (config >> 5) & 1;
            seed(ch->coeffs, sizeof(ch->coeffs) / 4, fixed, &state);
            seed(ch->saved, sizeof(ch->saved) / 4, fixed, &state);
            memset(ac->buf_mdct, 0, sizeof(ac->buf_mdct));
            memset(ac->temp, 0, sizeof(ac->temp));
            memset(pcm, 0, 1024 * sizeof(*pcm));
            run[mode](ac, ch);
            fwrite(pcm, sizeof(*pcm), n, stdout);
            fwrite(ch->coeffs, 1, sizeof(ch->coeffs), stdout);
            fwrite(ch->saved, 1, sizeof(ch->saved), stdout);
            fwrite(ac->buf_mdct, 1, sizeof(ac->buf_mdct), stdout);
        }
    }
    if (fixed) {
        static const int32_t values[] = { INT32_MIN, -16777217, -16777216, -16777215, -2, -1,
                                         0, 1, 1001, 16776958, 16776959, 16776960, INT32_MAX };
        for (int kind = 0; kind < 4; kind++) for (int ps = -1; ps <= 1; ps++) {
            int count = sizeof(values) / sizeof(*values);
            for (int i = 0; i < count; i++) {
                ch->output_fixed[i] = values[i];
                ce->ch[1].output_fixed[i] = values[count - i - 1];
            }
            ac->oc[1].m4ac.ps = ps;
            ac->dsp.clip_output(ac, ce, kind, count);
            fwrite(ch->output_fixed, sizeof(int32_t), count, stdout);
            fwrite(ce->ch[1].output_fixed, sizeof(int32_t), count, stdout);
        }
    }
    av_free(pcm); av_free(ce); avcodec_free_context(&avctx);
    return ferror(stdout);
}
int main(void) { return exercise(0) || exercise(1); }
