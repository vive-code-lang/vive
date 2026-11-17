/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/riff.h"
#include "libavutil/channel_layout.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct Sink {
    uint8_t *wire;
    int at, capacity, fail;
    int quiet;
} Sink;

static int output(void *opaque, const uint8_t *src, int size)
{
    Sink *s = opaque;
    int take = size;
    if (s->fail >= 0)
        take = s->at >= s->fail ? AVERROR(EIO) : FFMIN(size, s->fail - s->at);
    if (!s->quiet) printf("write %d %d %d\n", s->at, size, take);
    if (take > 0) {
        if (take > s->capacity - s->at) abort();
        memcpy(s->wire + s->at, src, take);
        s->at += take;
    }
    return take;
}

static int diagnostic;
static void log_message(void *unused, int level, const char *fmt, va_list args)
{
    if (diagnostic) {
        printf("log %d ", level);
        vprintf(fmt, args);
    }
}

typedef struct Profile { enum AVCodecID codec; uint32_t tag; } Profile;
static const Profile profiles[] = {
    { AV_CODEC_ID_PCM_U8, 1 }, { AV_CODEC_ID_PCM_S16LE, 1 }, { AV_CODEC_ID_PCM_S24LE, 1 },
    { AV_CODEC_ID_PCM_S32LE, 1 }, { AV_CODEC_ID_PCM_F32LE, 3 }, { AV_CODEC_ID_PCM_F64LE, 3 },
    { AV_CODEC_ID_ATRAC3, 0x270 }, { AV_CODEC_ID_G723_1, 0x42 }, { AV_CODEC_ID_G728, 0x41 },
    { AV_CODEC_ID_MP2, 0x50 }, { AV_CODEC_ID_MP3, 0x55 }, { AV_CODEC_ID_GSM_MS, 0x31 },
    { AV_CODEC_ID_AC3, 0x2000 }, { AV_CODEC_ID_AAC, 0xff }, { AV_CODEC_ID_AAC, 0x1610 },
    { AV_CODEC_ID_ADPCM_IMA_WAV, 0x11 }, { AV_CODEC_ID_ADPCM_SWF, 0xfe },
    { AV_CODEC_ID_EAC3, 0x2000 }, { AV_CODEC_ID_DFPWM, 0xfffe }, { AV_CODEC_ID_WMAV2, 0x161 },
    { AV_CODEC_ID_NONE, 0x7777 }, { AV_CODEC_ID_PCM_S16LE, 0 }, { AV_CODEC_ID_PCM_S16LE, 0x10000 },
};

static void describe(Profile format, int mode, int extra, int fail, int custom, int proof)
{
    const int rates[] = {48000, 96000, 24000, 28000, 28001, 44100};
    const uint64_t masks[] = {4, 3, 0x3f, 0x40000, (UINT64_C(1)<<32)|3, 0};
    int cap = (int[]){31, 7, 2, 1, 48, 9}[mode];
    Sink s = { .wire = malloc(extra + 256), .capacity = extra + 256, .fail = fail, .quiet = proof };
    AVIOContext *pb = avio_alloc_context(av_malloc(cap), cap, 1, &s, NULL, output, NULL);
    AVFormatContext *ctx = avformat_alloc_context();
    AVCodecParameters *par = avcodec_parameters_alloc();
    par->codec_id = format.codec;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_tag = format.tag;
    par->sample_rate = custom ? 96000 : rates[mode];
    par->bits_per_coded_sample = (int[]){0, 12, 32, 8, 24, 16}[mode];
    par->bit_rate = (int64_t[]){0, 192000, 96000, -9, 7, 0x100000005}[mode];
    par->block_align = (int[]){0, 384, 256, 0, 0, 65}[mode];
    par->frame_size = (int[]){0, 960, 1152, 576, 160, 0}[mode];
    par->extradata_size = extra;
    if (extra) {
        par->extradata = av_mallocz(extra + AV_INPUT_BUFFER_PADDING_SIZE);
        for (int i = 0; i < extra; i++) par->extradata[i] = i * 13 + 17;
    }
    if (custom) {
        if (av_channel_layout_custom_init(&par->ch_layout, 2) < 0) abort();
        par->ch_layout.u.map[0].id = AV_CHAN_FRONT_RIGHT;
        par->ch_layout.u.map[1].id = AV_CHAN_FRONT_LEFT;
    } else if (masks[mode]) {
        av_channel_layout_from_mask(&par->ch_layout, masks[mode]);
    } else {
        par->ch_layout.nb_channels = 2;
    }
    ctx->strict_std_compliance = mode & 1 ? FF_COMPLIANCE_EXPERIMENTAL : FF_COMPLIANCE_NORMAL;
    int flags = custom ? mode >> 1 : mode % 4;
    pb->direct = mode & 1;
    printf("case %d %u %d %d %d %d\n", format.codec, format.tag, mode, extra, fail, custom);
    diagnostic = !proof;
    int result = ff_put_wav_header(ctx, pb, par, flags);
    diagnostic = 0;
    avio_flush(pb);
    /* If a future writer regresses, keep the offending pointer bits out of test output. */
    if (custom && (s.at < 24 || (!proof && AV_RL32(s.wire + 20) != 0)))
        abort();
    if (proof) {
        uint32_t mask = AV_RL32(s.wire + 20);
        int leak = (mode & 1) && !(flags & FF_PUT_WAV_HEADER_SKIP_CHANNELMASK);
        uint32_t expected = leak ? (uint32_t)(uintptr_t)par->ch_layout.u.map : 0;
        if (mask != expected) abort();
        printf("pristine-mask-observation %s\n", leak ? "low pointer bits" : "zero");
    } else {
        printf("result %d %"PRId64" %d %d ", result, avio_tell(pb), pb->error, s.at);
        for (int i = 0; i < s.at; i++) printf("%02x", s.wire[i]);
        puts("");
    }
    free(s.wire);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    avcodec_parameters_free(&par);
    avformat_free_context(ctx);
}

int main(int argc, char **argv)
{
    av_log_set_callback(log_message);
    if (argc > 1) {
        int proof = !strcmp(argv[1], "observe");
        for (int mode = 0; mode < 6; mode++)
            describe((Profile){AV_CODEC_ID_PCM_S24LE,1}, mode, 0, -1, 1, proof);
        return 0;
    }
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(profiles); i++)
        for (int mode = 0; mode < 6; mode++) {
            int extra = mode % 3 == 0 ? 0 : mode == 4 ? 21 : 4;
            describe(profiles[i], mode, extra, -1, 0, 0);
            describe(profiles[i], mode, extra, (int[]){2, 7, 15, 16, 23, 35}[mode], 0, 0);
        }
    for (int extra = 65535; extra <= 65537; extra++)
        describe((Profile){AV_CODEC_ID_WMAV2,0x161}, 1, extra, -1, 0, 0);
    return 0;
}
