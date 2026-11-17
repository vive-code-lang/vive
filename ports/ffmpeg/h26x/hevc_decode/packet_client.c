/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/dovi_meta.h"
#include "libavutil/intreadwrite.h"

static int frames(AVCodecContext *c, AVFrame *f)
{
    int ret;
    while ((ret = avcodec_receive_frame(c, f)) == 0) {
        printf("F %d %d %d %d %d %" PRId64 " %" PRId64,
               f->width, f->height, f->format, f->pict_type, f->flags, f->pts, f->pkt_dts);
        for (unsigned i = 0; i < f->nb_side_data; i++) {
            const AVFrameSideData *sd = f->side_data[i];
            printf(" %u/%zu", (unsigned)sd->type, sd->size);
            if (sd->type == AV_FRAME_DATA_DOVI_RPU_BUFFER)
                for (size_t j = 0; j < sd->size; j++)
                    printf("%02x", sd->data[j]);
        }
        putchar('\n');
        av_frame_unref(f);
    }
    return ret;
}

/* Keep the client's packet boundaries, including deliberately duplicated
 * first slices and caller-provided extradata in the same packet. */
int main(int argc, char **argv)
{
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_HEVC);
    AVCodecContext *c = avcodec_alloc_context3(decoder);
    AVFrame *f = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    uint8_t record[12];
    unsigned index = 0;
    if (argc != 5 || !c || !f || !packet)
        return 1;
    c->skip_frame = atoi(argv[1]);
    c->err_recognition = atoi(argv[2]) ? AV_EF_EXPLODE : 0;
    c->thread_count = atoi(argv[3]);
    c->thread_type = FF_THREAD_FRAME;
    if (atoi(argv[4]))
        c->export_side_data |= AV_CODEC_EXPORT_DATA_FILM_GRAIN;
    av_log_set_level(AV_LOG_WARNING);
    if (avcodec_open2(c, decoder, NULL) < 0)
        return 2;
    while (fread(record, 1, sizeof(record), stdin) == sizeof(record)) {
        unsigned size = AV_RB32(record), extra = AV_RB32(record + 4), dovi = AV_RB32(record + 8);
        if (size == UINT32_MAX) {
            int status = avcodec_send_packet(c, NULL);
            printf("D %d\n", status);
            printf("R %d\n", frames(c, f));
            avcodec_flush_buffers(c);
            puts("flushed");
            continue;
        }
        if (av_new_packet(packet, size) < 0 || fread(packet->data, 1, size, stdin) != size)
            return 3;
        packet->pts = 3 * index + 7;
        packet->dts = 2 * index + 1;
        index++;
        if (extra) {
            uint8_t *ptr = av_packet_new_side_data(packet, AV_PKT_DATA_NEW_EXTRADATA, extra);
            if (!ptr || fread(ptr, 1, extra, stdin) != extra)
                return 4;
        }
        if (dovi) {
            size_t n = dovi == 1 ? 1 : sizeof(AVDOVIDecoderConfigurationRecord);
            uint8_t *ptr = av_packet_new_side_data(packet, AV_PKT_DATA_DOVI_CONF, n);
            if (!ptr)
                return 5;
            memset(ptr, 0, n);
            if (n > 1)
                ((AVDOVIDecoderConfigurationRecord *)ptr)->dv_profile = dovi;
        }
        int status = avcodec_send_packet(c, packet);
        printf("P %d\n", status);
        av_packet_unref(packet);
        printf("R %d\n", frames(c, f));
    }
    int status = avcodec_send_packet(c, NULL);
    printf("D %d\n", status);
    printf("R %d\n", frames(c, f));
    printf("R %d\n", frames(c, f));
    av_packet_free(&packet);
    av_frame_free(&f);
    avcodec_free_context(&c);
    return !!ferror(stdout);
}
