/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/codec_par.h"
#include "libavformat/mov_chan.h"
#include "libavformat/avformat.h"
#include "libavutil/channel_layout.h"
#include "libavutil/mem.h"

static void choose(const AVChannelLayout *layout, enum AVCodecID codec, int forbid)
{
    AVCodecParameters *par = avcodec_parameters_alloc();
    par->codec_id = codec;
    if (av_channel_layout_copy(&par->ch_layout, layout) < 0) abort();
    uint32_t tag = 0x55555555, mask = 0xaaaaaaaa, *desc = (void *)(uintptr_t)1;
    if (forbid) av_max_alloc(0);
    int status = ff_mov_get_channel_layout_tag(par, &tag, &mask, &desc);
    av_max_alloc(SIZE_MAX);
    printf("select %d %08"PRIx32" %08"PRIx32" %u", status, tag, mask, !!desc);
    if (desc && desc != (void *)(uintptr_t)1) {
        for (int i = 0; i < par->ch_layout.nb_channels; i++) printf(" %u", desc[i]);
        av_free(desc);
    }
    puts("");
    avcodec_parameters_free(&par);
}

/* Added to each corresponding movenc.c solely to exercise its original private atom callback. */
int ff_probe_qt_atom(AVFormatContext *s, AVIOContext *pb, AVCodecParameters *par, int mono, int center);

static void atom(const AVChannelLayout *layout, enum AVCodecID codec, int mono, int center, int forbid)
{
    AVFormatContext *s = avformat_alloc_context();
    AVCodecParameters *par = avcodec_parameters_alloc();
    AVIOContext *io = NULL;
    uint8_t *wire = NULL;
    par->codec_id = codec;
    if (av_channel_layout_copy(&par->ch_layout, layout) < 0 || avio_open_dyn_buf(&io) < 0) abort();
    avio_wb32(io, 0x12345678);
    if (forbid) av_max_alloc(0);
    int result = ff_probe_qt_atom(s, io, par, mono, center);
    av_max_alloc(SIZE_MAX);
    int64_t at = avio_tell(io);
    int size = avio_close_dyn_buf(io, &wire);
    printf("atom %d %d %d %d %d %"PRId64" ", codec, mono, center, forbid, result, at);
    for (int i = 0; i < size; i++) printf("%02x", wire[i]);
    puts("");
    av_free(wire);
    avcodec_parameters_free(&par);
    avformat_free_context(s);
}

static void run(const AVChannelLayout *layout)
{
    const enum AVCodecID ids[] = {
        AV_CODEC_ID_AAC, AV_CODEC_ID_AC3, AV_CODEC_ID_ALAC, AV_CODEC_ID_PCM_U8,
        AV_CODEC_ID_PCM_S8, AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_PCM_S16BE,
        AV_CODEC_ID_PCM_S24LE, AV_CODEC_ID_PCM_S24BE, AV_CODEC_ID_PCM_S32LE,
        AV_CODEC_ID_PCM_S32BE, AV_CODEC_ID_PCM_F32LE, AV_CODEC_ID_PCM_F32BE,
        AV_CODEC_ID_PCM_F64LE, AV_CODEC_ID_PCM_F64BE, AV_CODEC_ID_FLAC,
        AV_CODEC_ID_NONE,
    };
    for (unsigned i = 0; i < sizeof(ids) / sizeof(*ids); i++)
        for (int f = 0; f < 2; f++)
            choose(layout, ids[i], f);
    for (int forbid = 0; forbid < 2; forbid++) {
        atom(layout, AV_CODEC_ID_PCM_S16BE, 0, 0, forbid);
        atom(layout, AV_CODEC_ID_AAC, 0, 1, forbid);
        atom(layout, AV_CODEC_ID_ALAC, 1, 1, forbid);
        atom(layout, AV_CODEC_ID_FLAC, 0, -1, forbid);
    }
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    void *state = NULL;
    const AVChannelLayout *s;
    while ((s = av_channel_layout_standard(&state))) run(s);
    AVChannelLayout layout = {0};
    int channels[] = {AV_CHAN_FRONT_RIGHT, AV_CHAN_FRONT_LEFT, AV_CHAN_TOP_BACK_RIGHT,
                      AV_CHAN_WIDE_LEFT, AV_CHAN_WIDE_RIGHT, AV_CHAN_LOW_FREQUENCY_2,
                      AV_CHAN_STEREO_LEFT, AV_CHAN_STEREO_RIGHT, AV_CHAN_UNKNOWN, AV_CHAN_UNUSED};
    for (unsigned n = 1; n <= sizeof(channels)/sizeof(*channels); n++) {
        if (av_channel_layout_custom_init(&layout, n) < 0) abort();
        for (int i = 0; i < n; i++) layout.u.map[i].id = channels[i];
        run(&layout);
        av_channel_layout_uninit(&layout);
    }
    for (int n = 0; n <= 3; n++) {
        layout.order = AV_CHANNEL_ORDER_UNSPEC;
        layout.nb_channels = n;
        run(&layout);
    }
    return 0;
}
