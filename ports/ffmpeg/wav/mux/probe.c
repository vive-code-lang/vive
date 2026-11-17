/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _FILE_OFFSET_BITS 64
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavformat/demux.h"
#include "libavutil/mem.h"

typedef struct {
    FILE *file;
    AVFormatContext *format;
    AVIOContext *alternate;
    int in_trailer, switched, switch_in_bext;
    uint32_t window;
    int writes, seeks, fail_write, fail_seek;
    int64_t end;
} Sink;

static int write_data(void *opaque, const uint8_t *bytes, int len)
{
    Sink *sink = opaque;
    printf("write %"PRId64" %d", (int64_t)ftello(sink->file), len);
    if (++sink->writes == sink->fail_write) {
        puts(" EIO");
        return AVERROR(EIO);
    }
    putchar('\n');
    if (sink->switch_in_bext && !sink->switched) {
        for (int i = 0; i < len; i++) {
            sink->window = (sink->window << 8) | bytes[i];
            if (sink->window == UINT32_C(0x62657874)) {
                sink->format->pb = sink->alternate;
                sink->switched = 1;
                break;
            }
        }
    }
    if (fwrite(bytes, 1, len, sink->file) != len)
        return AVERROR(EIO);
    sink->end = FFMAX(sink->end, ftello(sink->file));
    return len;
}

static int64_t seek(void *opaque, int64_t pos, int whence)
{
    Sink *sink = opaque;
    if (whence == AVSEEK_SIZE)
        return sink->end;
    printf("seek %"PRId64" %d", pos, whence);
    if (++sink->seeks == sink->fail_seek) {
        puts(" EIO");
        return AVERROR(EIO);
    }
    putchar('\n');
    if (sink->alternate && sink->in_trailer && !sink->switched && whence == SEEK_SET && pos == 4) {
        sink->format->pb = sink->alternate;
        sink->switched = 1;
    }
    if (fseeko(sink->file, pos, whence))
        return AVERROR(EIO);
    return ftello(sink->file);
}

int main(int argc, char **argv)
{
    if (argc < 11)
        return 2;
    Sink sink = { .file = fopen(argv[1], "w+b"), .fail_write = atoi(argv[8]), .fail_seek = atoi(argv[9]) };
    int seekable = atoi(argv[4]), cap = atoi(argv[5]), packets = atoi(argv[10]);
    int64_t span = strtoll(argv[6], NULL, 10), last_pts = strtoll(argv[7], NULL, 10);
    AVFormatContext *s = NULL;
    if (!sink.file || avformat_alloc_output_context2(&s, NULL, "wav", NULL) < 0)
        return 1;
    AVIOContext *pb = avio_alloc_context(av_malloc(cap), cap, 1, &sink, NULL, write_data, seekable ? seek : NULL);
    AVStream *st = avformat_new_stream(s, NULL);
    AVPacket *pkt = av_packet_alloc();
    if (!pb || !st || !pkt)
        return 1;
    const char *variant = argc > 11 ? argv[11] : "";
    sink.switch_in_bext = !strcmp(variant, "bext-rebind");
    if (!strcmp(variant, "rebind") || sink.switch_in_bext) {
        sink.format = s;
        if (avio_open_dyn_buf(&sink.alternate) < 0)
            return 1;
    }
    s->pb = pb;
    s->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_BITEXACT;
    av_log_set_level(AV_LOG_ERROR);
    int alaw = !strcmp(argv[3], "alaw");
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = alaw ? AV_CODEC_ID_PCM_ALAW : AV_CODEC_ID_PCM_S16LE;
    st->codecpar->sample_rate = 8000;
    st->codecpar->block_align = alaw ? 1 : 2;
    st->codecpar->bits_per_coded_sample = st->codecpar->block_align * 8;
    av_channel_layout_default(&st->codecpar->ch_layout, 1);
    st->time_base = (AVRational){1, 8000};
    AVDictionary *opts = NULL;
    av_dict_set(&opts, "rf64", argv[2], 0);
    if (sink.switch_in_bext) {
        av_dict_set(&opts, "write_bext", "1", 0);
        av_dict_set(&s->metadata, "description", "broadcast reference", 0);
        av_dict_set(&s->metadata, "coding_history", "capture", 0);
    }
    if (!strcmp(variant, "chapters"))
        avpriv_new_chapter(s, 17, (AVRational){1, 8000}, 0, 5, "start");
    int ret;
    if (!strcmp(variant, "unsupported")) {
        st->codecpar->codec_tag = 0x10000;
        ret = ffofmt(s->oformat)->write_header(s);
    } else {
        ret = avformat_write_header(s, &opts);
    }
    av_dict_free(&opts);
    printf("header %d %"PRId64" error %d\n", ret, avio_tell(pb), pb->error);
    if (ret >= 0) {
        /* Move only the AVIO cursor, producing a real sparse output on disk. */
        int bytes = 3 * st->codecpar->block_align;
        if (span && avio_seek(pb, avio_tell(pb) + span - bytes * packets, SEEK_SET) < 0)
            return 1;
        for (int i = 0; i < packets; i++) {
            if (av_new_packet(pkt, bytes) < 0)
                return 1;
            for (int n = 0; n < bytes; n++)
                pkt->data[n] = i * 11 + n + 31;
            pkt->stream_index = st->index;
            pkt->pts = pkt->dts = i ? last_pts : 0;
            pkt->duration = 1;
            if (!strcmp(variant, "nopoints")) {
                pkt->pts = pkt->dts = AV_NOPTS_VALUE;
                ret = ffofmt(s->oformat)->write_packet(s, pkt);
            } else if (!strcmp(variant, "duration32")) {
                pkt->duration = INT64_C(4294967303);
                ret = ffofmt(s->oformat)->write_packet(s, pkt);
            } else {
                ret = av_write_frame(s, pkt);
            }
            printf("packet %d %"PRId64" error %d\n", ret, avio_tell(pb), pb->error);
            av_packet_unref(pkt);
            if (ret < 0)
                break;
        }
        sink.in_trailer = 1;
        ret = av_write_trailer(s);
        printf("trailer %d %"PRId64" error %d\n", ret, avio_tell(pb), pb->error);
    }
    avio_flush(pb);
    printf("final %"PRId64" error %d\n", sink.end, pb->error);
    if (sink.alternate) {
        uint8_t *extra = NULL;
        int bytes = avio_close_dyn_buf(sink.alternate, &extra);
        printf("rebound %d alternate %d\n", sink.switched, bytes);
        if (sink.switch_in_bext) {
            fputs("alternate bytes ", stdout);
            for (int i = 0; i < bytes; i++) printf("%02x", extra[i]);
            putchar('\n');
        }
        av_free(extra);
        s->pb = pb;
    }
    av_packet_free(&pkt);
    avformat_free_context(s);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    fclose(sink.file);
    return 0;
}
