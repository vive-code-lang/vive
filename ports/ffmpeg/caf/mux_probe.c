/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe the five registered callbacks through AVFormatContext and a real AVIOContext. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavutil/channel_layout.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

extern const FFOutputFormat ff_caf_muxer;

typedef struct Sink {
    uint8_t data[65536];
    int pos, length;
} Sink;

static int save(void *opaque, const uint8_t *bytes, int count)
{
    Sink *s = opaque;
    printf("W %d %d\n", s->pos, count);
    if (count > sizeof(s->data) - s->pos) abort();
    memcpy(s->data + s->pos, bytes, count);
    s->pos += count;
    if (s->length < s->pos) s->length = s->pos;
    return count;
}

static int64_t move(void *opaque, int64_t offset, int whence)
{
    Sink *s = opaque;
    if (whence == AVSEEK_SIZE) return s->length;
    int64_t pos = offset + (whence == SEEK_CUR ? s->pos : whence == SEEK_END ? s->length : 0);
    printf("S %"PRId64" %d\n", offset, whence);
    if (pos < 0 || pos > sizeof(s->data)) return AVERROR(EINVAL);
    return s->pos = pos;
}

static const enum AVCodecID formats[] = {
    AV_CODEC_ID_PCM_S8, AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_PCM_S16BE, AV_CODEC_ID_PCM_S24LE,
    AV_CODEC_ID_PCM_S24BE, AV_CODEC_ID_PCM_S32LE, AV_CODEC_ID_PCM_S32BE, AV_CODEC_ID_PCM_F32BE,
    AV_CODEC_ID_PCM_F32LE, AV_CODEC_ID_PCM_F64BE, AV_CODEC_ID_PCM_F64LE, AV_CODEC_ID_PCM_MULAW,
    AV_CODEC_ID_PCM_ALAW, AV_CODEC_ID_ADPCM_IMA_QT, AV_CODEC_ID_ADPCM_IMA_WAV, AV_CODEC_ID_ADPCM_MS,
    AV_CODEC_ID_MACE3, AV_CODEC_ID_MACE6, AV_CODEC_ID_AMR_NB, AV_CODEC_ID_GSM, AV_CODEC_ID_ILBC,
    AV_CODEC_ID_QCELP, AV_CODEC_ID_GSM_MS, AV_CODEC_ID_MP1, AV_CODEC_ID_MP2, AV_CODEC_ID_MP3,
    AV_CODEC_ID_AC3, AV_CODEC_ID_QDM2, AV_CODEC_ID_QDMC, AV_CODEC_ID_ALAC, AV_CODEC_ID_FLAC,
    AV_CODEC_ID_OPUS, AV_CODEC_ID_AAC, AV_CODEC_ID_VORBIS,
};

static void describe(int row, int mode)
{
    const enum AVCodecID codec = formats[row];
    int variable = mode == 2 || mode == 3;
    int can_seek = (mode & 1) == 0;
    AVFormatContext *f = NULL;
    AVPacket *pkt = av_packet_alloc();
    avformat_alloc_output_context2(&f, NULL, "caf", NULL);
    AVStream *st = avformat_new_stream(f, NULL);
    AVCodecParameters *p = st->codecpar;
    p->codec_type = AVMEDIA_TYPE_AUDIO;
    p->codec_id = codec;
    p->sample_rate = row & 1 ? 22050 : 48000;
    int channels = 1 + row % 5;
    if (row & 1)
        av_channel_layout_default(&p->ch_layout, channels);
    else
        p->ch_layout.nb_channels = channels;
    p->block_align = variable ? 0 : 256;
    p->frame_size = mode == 1 ? 0 : row % 2 ? 576 : 960;
    p->initial_padding = mode == 2 ? 11 : (row % 3 == 0 ? 4096 : 0);
    p->extradata_size = 19;
    p->extradata = av_mallocz(19 + AV_INPUT_BUFFER_PADDING_SIZE);
    for (int i = 0; i < 19; i++) p->extradata[i] = row * 5 + i;
    if (row % 4 != 0) {
        av_dict_set(&f->metadata, "Title", "a=b\nCAF", 0);
        av_dict_set(&f->metadata, "creation_time", "2026-11-17 01:02:03Z", 0);
        av_dict_set(&f->metadata, "empty", "", 0);
    }
    Sink s = {0};
    int bufsize = row & 1 ? 31 : 128;
    f->pb = avio_alloc_context(av_malloc(bufsize), bufsize, 1, &s, NULL, save, can_seek ? move : NULL);
    f->pb->direct = (row + mode) & 1;
    printf("case %d %d %d\n", row, mode, codec);
    int open = ff_caf_muxer.init(f);
    int head = ff_caf_muxer.write_header(f);
    printf("head %d %d %"PRId64"\n", open, head, avio_tell(f->pb));
    if (!head) {
        const int sizes[] = { 0, 1, 127, 128, 16384 };
        const int64_t ticks[] = { 0, -1, 0x12345678, 0x100000080, 129 };
        for (int i = 0; i < 5; i++) {
            av_new_packet(pkt, sizes[i]);
            for (int j = 0; j < pkt->size; j++) pkt->data[j] = i + j;
            pkt->duration = ticks[i];
            if (variable && i == 0) av_max_alloc(0);
            int r = ff_caf_muxer.write_packet(f, pkt);
            av_max_alloc(SIZE_MAX);
            printf("packet %d %d %"PRId64"\n", i, r, avio_tell(f->pb));
            if (r == AVERROR(ENOMEM)) {
                r = ff_caf_muxer.write_packet(f, pkt);
                printf("retry %d %"PRId64"\n", r, avio_tell(f->pb));
            }
            if (!r) st->nb_frames++;
            av_packet_unref(pkt);
        }
        int result = ff_caf_muxer.write_trailer(f);
        printf("trailer %d %"PRId64"\n", result, avio_tell(f->pb));
    }
    ff_caf_muxer.deinit(f);
    avio_flush(f->pb);
    printf("wire %d ", s.length);
    for (int i = 0; i < s.length; ++i) printf("%02x", s.data[i]);
    puts("");
    av_freep(&f->pb->buffer);
    avio_context_free(&f->pb);
    av_packet_free(&pkt);
    avformat_free_context(f);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < sizeof(formats) / sizeof(*formats); i++)
        for (int mode = 0; mode < 4; mode++)
            describe(i, mode);
    return 0;
}
