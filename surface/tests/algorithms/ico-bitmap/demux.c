// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <inttypes.h>
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavutil/error.h"

#ifdef VIVE_ICO
unsigned vive_ico_calls, vive_ico_rejected, vive_ico_traps;
#endif

static void streams(const AVFormatContext *s) {
    for (unsigned i = 0; i < s->nb_streams; ++i) {
        const AVCodecParameters *p = s->streams[i]->codecpar;
        printf("stream %u %s %d %d %d\n", i, avcodec_get_name(p->codec_id),
               p->width, p->height, p->bits_per_coded_sample);
    }
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    AVFormatContext *s = NULL;
    const AVInputFormat *ico = av_find_input_format("ico");
    if (!ico) return 2;
    int status = avformat_open_input(&s, argv[1], ico, NULL);
    printf("open %d\n", status);
    if (status >= 0) {
        streams(s);
        AVPacket *p = av_packet_alloc();
        if (!p) return 2;
        while ((status = av_read_frame(s, p)) >= 0) {
            printf("packet %d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d ",
                   p->stream_index, p->flags, p->size, p->pts, p->dts, p->duration,
                   p->pos, p->time_base.num, p->time_base.den);
            for (int i = 0; i < p->size; ++i) printf("%02x", p->data[i]);
            putchar('\n');
            av_packet_unref(p);
        }
        printf("end %d\n", status);
        streams(s);
        av_packet_free(&p);
        avformat_close_input(&s);
    }
#ifdef VIVE_ICO
    fprintf(stderr, "vive-ico %u %u %u\n", vive_ico_calls, vive_ico_rejected, vive_ico_traps);
#endif
    return ferror(stdout) ? 2 : 0;
}
