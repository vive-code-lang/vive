/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static AVStream *new_stream(AVFormatContext *s, enum AVCodecID id)
{
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) return NULL;
    AVCodecParameters *par = st->codecpar;
    par->codec_id = id;
    par->codec_type = id == AV_CODEC_ID_THEORA || id == AV_CODEC_ID_VP8 ? AVMEDIA_TYPE_VIDEO : AVMEDIA_TYPE_AUDIO;
    par->sample_rate = 48000;
    par->width = 160;
    par->height = 120;
    par->sample_aspect_ratio = (AVRational){1, 1};
    av_channel_layout_default(&par->ch_layout, 2);
    par->initial_padding = id == AV_CODEC_ID_OPUS ? 312 : 0;
    st->time_base = par->codec_type == AVMEDIA_TYPE_VIDEO ? (AVRational){1,25} : (AVRational){1,48000};
    int n = id == AV_CODEC_ID_FLAC ? 34 : id == AV_CODEC_ID_OPUS ? 19 :
            id == AV_CODEC_ID_SPEEX ? 80 : id == AV_CODEC_ID_THEORA ? 59 : id == AV_CODEC_ID_VORBIS ? 47 : 0;
    if (n) {
        uint8_t *p = par->extradata = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!p) return NULL;
        par->extradata_size = n;
        if (id == AV_CODEC_ID_OPUS) {
            memcpy(p, "OpusHead", 8); p[8] = 1; p[9] = 2;
            AV_WL16(p + 10, 312); AV_WL32(p + 12, 48000);
        } else if (id == AV_CODEC_ID_FLAC) {
            AV_WB16(p,16); AV_WB16(p+2,4096); AV_WB64(p+10,(UINT64_C(48000)<<44)|(UINT64_C(1)<<41)|(UINT64_C(15)<<36));
        } else if (id == AV_CODEC_ID_THEORA || id == AV_CODEC_ID_VORBIS) {
            int theora = id == AV_CODEC_ID_THEORA, first = theora ? 42 : 30;
            p[0] = 2; p[1] = first; p[2] = 7;
            p[3] = theora ? 0x80 : 1;
            memcpy(p+4, theora ? "theora" : "vorbis", 6);
            if (theora) {
                p[12] = 1; AV_WB32(p+25, 25); AV_WB32(p+29, 1);
                p[44] = 0x40;
            }
        }
    }
    return st;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    int mode = atoi(argv[1]);
    const enum AVCodecID kinds[] = {AV_CODEC_ID_FLAC, AV_CODEC_ID_OPUS, AV_CODEC_ID_VP8,
                                   AV_CODEC_ID_THEORA, AV_CODEC_ID_VORBIS, AV_CODEC_ID_SPEEX};
    AVFormatContext *s = NULL;
    if (avformat_alloc_output_context2(&s, NULL, "ogg", NULL) < 0 || avio_open_dyn_buf(&s->pb) < 0)
        return 3;
    av_log_set_level(AV_LOG_QUIET);
    s->flags |= AVFMT_FLAG_BITEXACT;
    av_opt_set_int(s->priv_data, "page_duration", mode % 2 ? 30000 : 0, 0);
    av_opt_set_int(s->priv_data, "oggpagesize", mode % 3 ? 0 : 4000, 0);
    int streams = mode == 6 ? 3 : 1;
    for (int i = 0; i < streams; ++i)
        if (!new_stream(s, kinds[mode == 6 ? i : mode == 7 ? 0 : mode])) return 4;
    int ret = avformat_write_header(s, NULL);
    if (ret < 0) return 5;
    const int sizes[] = {1, 0, 254, 255, 256, 510, 65024, 65025, 65026, 130050, 13, 7};
    int64_t clocks[3] = {0};
    for (int i = 0; i < 36; ++i) {
        int ix = i % streams, size = sizes[(i / streams) % 12];
        AVPacket *pkt = av_packet_alloc();
        if (!pkt || av_new_packet(pkt, size) < 0) return 6;
        for (int k = 0; k < size; ++k) pkt->data[k] = 53u*k + 31u*i;
        pkt->stream_index = ix;
        pkt->pts = pkt->dts = clocks[ix];
        int video = s->streams[ix]->codecpar->codec_type == AVMEDIA_TYPE_VIDEO;
        pkt->duration = video ? 1 : 960;
        clocks[ix] += pkt->duration * (i % 5 == 3 ? 3 : 1);
        pkt->flags = i % 9 == 0 ? AV_PKT_FLAG_KEY : 0;
        if (i == 0 || i == 18 || (mode == 7 && i == 26)) {
            const char valid[] = "TITLE\0updated\0";
            int bad = mode == 7 && i == 26;
            int n = bad ? 3 : (int)sizeof(valid)-1;
            uint8_t *side = av_packet_new_side_data(pkt, AV_PKT_DATA_STRINGS_METADATA, n);
            if (!side) return 7;
            memcpy(side, bad ? "bad" : valid, n);
        }
        ret = av_write_frame(s, pkt);
        printf("%d ", ret);
        av_packet_free(&pkt);
        if (i == 14)
            printf("flush:%d ", av_write_frame(s, NULL));
    }
    printf("end:%d\n", av_write_trailer(s));
    uint8_t *wire;
    int n = avio_close_dyn_buf(s->pb, &wire);
    s->pb = NULL;
    FILE *file = fopen(argv[2], "wb");
    if (n < 0 || !file || fwrite(wire, 1, n, file) != (size_t)n || fclose(file)) return 8;
    av_free(wire);
    avformat_free_context(s);
    return 0;
}
