/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/intreadwrite.h"

extern const FFInputFormat ff_mp3_demuxer;

static void probe(void)
{
    enum { limit = (1 << 20) + 99 };
    uint8_t *buf = calloc(limit + AVPROBE_PADDING_SIZE, 1);
    AVProbeData pd = { .filename = "candidate", .buf = buf };
    assert(buf);
    for (int padding = 0; padding <= 32; padding += 8) {
        for (int frames = 0; frames <= 210; frames = frames < 8 ? frames+1 : frames+40) {
            for (int cut = -4; cut <= 7; ++cut) {
                for (int emulated = 0; emulated <= 3; ++emulated) {
                    const int size = 417;
                    pd.buf_size = padding + frames * size + cut;
                    if (pd.buf_size < 0) continue;
                    memset(buf, 0, pd.buf_size + AVPROBE_PADDING_SIZE);
                    if (padding && !emulated && cut == 7) buf[0] = 0xa1;
                    for (int i = 0; i < frames; ++i) {
                        uint8_t *p = buf + padding + i*size;
                        AV_WB32(p, 0xfffb9000);
                        for (int k = 0; k < emulated; ++k)
                            AV_WB32(p + 10*k + 6, 0xfffb9000);
                    }
                    printf("%d\n", ff_mp3_demuxer.read_probe(&pd));
                }
            }
        }
    }
    for (int pad = 0; pad < 5; ++pad) {
        for (int flags = 0; flags < 4; ++flags) {
            for (int length = 0; length < 29; ++length) {
                memset(buf, 0, limit+AVPROBE_PADDING_SIZE);
                pd.buf_size = length < 26 ? length : (1 << 20) + length-27;
                memcpy(buf+pad, "ID3\004\000", 5);
                buf[pad+5] = (flags & 1) << 4;
                buf[pad+6] = flags & 2 ? 127 : 0;
                if (length > 10 && length % 3 == 0) buf[pad+8] = 0x80;
                printf("%d\n", ff_mp3_demuxer.read_probe(&pd));
            }
        }
    }
    free(buf);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 1) {
        probe();
        return 0;
    }
    assert(argc == 5);
    AVFormatContext *s = avformat_alloc_context();
    AVDictionary *opts = NULL;
    if (atoi(argv[2])) s->flags |= AVFMT_FLAG_FAST_SEEK;
    av_dict_set(&opts, "usetoc", argv[3], 0);
    int status = avformat_open_input(&s, argv[1], &ff_mp3_demuxer.p, &opts);
    av_dict_free(&opts);
    printf("open %d\n", status);
    if (status < 0) return 0;
    status = avformat_find_stream_info(s, NULL);
    int64_t duration = s->streams[0]->duration;
    printf("info %d %"PRId64"\n", status, duration);
    if (status == 0) {
        FILE *pcm = fopen(argv[4], "wb");
        AVPacket *pkt = av_packet_alloc();
        assert(pcm && pkt);
        int64_t stamps[] = { 0, duration/2, duration, -90000, duration+28672 };
        for (int i = 0; i < 5; ++i) for (int dir = 0; dir < 2; ++dir) {
            avformat_flush(s);
            int rc = ff_mp3_demuxer.read_seek(s, 0, stamps[i], dir ? AVSEEK_FLAG_BACKWARD : 0);
            int n = av_read_frame(s, pkt);
            printf("seek %d %"PRId64" %d %"PRId64" %"PRId64" %d\n", rc, avio_tell(s->pb), n, pkt->pos, pkt->pts, pkt->size);
            if (!n) assert(fwrite(pkt->data, 1, pkt->size, pcm) == (size_t)pkt->size);
            av_packet_unref(pkt);
        }
        av_packet_free(&pkt);
        assert(fclose(pcm) == 0);
    }
    avformat_close_input(&s);
    return 0;
}
