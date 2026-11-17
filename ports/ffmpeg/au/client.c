/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/codec_desc.h"
#include "libavformat/avformat.h"
#include "libavutil/channel_layout.h"
#include "libavutil/error.h"

static int read_au(const char *path, int seek)
{
    AVFormatContext *s = NULL;
    AVPacket *p = av_packet_alloc();
    int ret = avformat_open_input(&s, path, av_find_input_format("au"), NULL);
    fprintf(stderr, "open %d\n", ret);
    if (ret < 0)
        goto done;
    AVStream *st = s->streams[0];
    AVCodecParameters *par = st->codecpar;
    fprintf(stderr, "stream %s %u %d %d %d %d %"PRId64" %"PRId64" %"PRId64" %d/%d\n",
            avcodec_get_name(par->codec_id), par->codec_tag, par->sample_rate, par->ch_layout.nb_channels,
            par->bits_per_coded_sample, par->block_align, par->bit_rate,
            st->start_time, st->duration, st->time_base.num, st->time_base.den);
    const int locations[] = {par->sample_rate / 5 + 3, 1, 0, par->sample_rate - 1, par->sample_rate + 19};
    for (int i = 0; !seek || i < 2 * (int)(sizeof(locations) / sizeof(*locations)); i++) {
        if (seek) {
            ret = av_seek_frame(s, 0, locations[i/2], i & 1 ? AVSEEK_FLAG_BACKWARD : 0);
            fprintf(stderr, "seek %d %d %d\n", locations[i/2], i & 1, ret);
            if (ret < 0)
                continue;
        }
        ret = av_read_frame(s, p);
        fprintf(stderr, "read %d", ret);
        if (ret >= 0) {
            fprintf(stderr, " %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d",
                    p->stream_index, p->pos, p->pts, p->dts, p->duration, p->size, p->flags);
            fwrite(p->data, 1, p->size, stdout);
            av_packet_unref(p);
        }
        fputc('\n', stderr);
        if (!seek && ret < 0)
            break;
    }
    ret = 0;
done:
    av_packet_free(&p);
    avformat_close_input(&s);
    return ret < 0;
}

static int write_au(const char *path, const char *input, const char *codec_name, int rate, int channels)
{
    const AVCodecDescriptor *codec = avcodec_descriptor_get_by_name(codec_name);
    AVFormatContext *s = NULL;
    AVPacket *packet = av_packet_alloc();
    FILE *src = fopen(input, "rb");
    int ret = avformat_alloc_output_context2(&s, NULL, "au", path);
    if (!src || !codec) {
        ret = AVERROR(EINVAL);
        goto done;
    }
    if (ret < 0)
        goto done;
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) {
        ret = AVERROR(ENOMEM);
        goto done;
    }
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = codec->id;
    st->codecpar->sample_rate = rate;
    av_channel_layout_default(&st->codecpar->ch_layout, channels);
    av_dict_set(&s->metadata, "artist", "public libavformat client", 0);
    av_dict_set(&s->metadata, "title", "AU", 0);
    ret = avio_open(&s->pb, path, AVIO_FLAG_WRITE);
    if (ret < 0 || (ret = avformat_write_header(s, NULL)) < 0)
        goto done;
    int64_t pts = 0;
    const int unit = channels * av_get_bits_per_sample(codec->id) / 8;
    while (1) {
        if ((ret = av_new_packet(packet, 127 * unit)) < 0)
            break;
        int n = fread(packet->data, 1, packet->size, src);
        if (!n) {
            av_packet_unref(packet);
            const char *end = getenv("AU_SPARSE_END");
            if (end) {
                int64_t last = strtoll(end, NULL, 10) - 1;
                if (avio_seek(s->pb, last, SEEK_SET) != last) {
                    ret = AVERROR(EIO);
                    break;
                }
                avio_w8(s->pb, 0);
            }
            ret = av_write_trailer(s);
            break;
        }
        av_shrink_packet(packet, n);
        packet->stream_index = 0;
        packet->pts = packet->dts = pts;
        packet->duration = n / unit;
        pts += packet->duration;
        if ((ret = av_interleaved_write_frame(s, packet)) < 0)
            break;
    }
done:
    if (src)
        fclose(src);
    if (s) {
        avio_closep(&s->pb);
        avformat_free_context(s);
    }
    av_packet_free(&packet);
    return ret < 0;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 3)
        return read_au(argv[2], !strcmp(argv[1], "seek"));
    if (argc == 7 && !strcmp(argv[1], "write"))
        return write_au(argv[2], argv[3], argv[4], atoi(argv[5]), atoi(argv[6]));
    return 2;
}
