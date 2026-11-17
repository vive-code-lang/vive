/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    enum AVCodecID id = !strcmp(argv[1], "aac") ? AV_CODEC_ID_AAC : AV_CODEC_ID_AAC_LATM;
    AVCodecParserContext *parser = av_parser_init(id);
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    if (!parser || !codec) return 2;
    if (atoi(argv[2])) parser->flags |= PARSER_FLAG_COMPLETE_FRAMES;
    codec->codec_id = id;
    codec->codec_type = AVMEDIA_TYPE_AUDIO;

    char *line = NULL;
    size_t cap = 0;
    while (getline(&line, &cap, stdin) >= 0) {
        int64_t pts, dts, pos;
        int refuse, first;
        if (sscanf(line, "%"SCNd64" %"SCNd64" %"SCNd64" %d %n", &pts, &dts, &pos,
                   &refuse, &first) != 4) return 2;
        const char *hex = line + first;
        int n = strcspn(hex, "\r\n") / 2, consumed = 0;
        uint8_t *buf = n ? av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE) : NULL;
        if (n && !buf) return 2;
        for (int i = 0; i < n; i++) {
            unsigned octet;
            if (sscanf(hex + 2*i, "%2x", &octet) != 1) return 2;
            buf[i] = octet;
        }
        do {
            uint8_t *packet;
            int size;
            if (refuse) av_max_alloc(1);
            int used = av_parser_parse2(parser, codec, &packet, &size, buf ? buf + consumed : NULL,
                                        n - consumed, pts, dts, pos + consumed);
            if (refuse) av_max_alloc(SIZE_MAX);
            uintptr_t ptr = (uintptr_t)packet, start = (uintptr_t)buf;
            int alias = packet && buf && ptr >= start && ptr < start + n ? (int)(ptr - start) : packet ? -2 : -1;
            printf("read %d %d alias %d profile %d bitrate %"PRId64" key %d duration %d "
                   "offset %"PRId64" next %"PRId64" time %"PRId64" %"PRId64" %"PRId64" bytes ",
                   used, size, alias, codec->profile, codec->bit_rate, parser->key_frame,
                   parser->duration, parser->frame_offset, parser->next_frame_offset,
                   parser->pts, parser->dts, parser->pos);
            for (int i = 0; i < size; i++) printf("%02x",packet[i]);
            putchar('\n');
            if (used < 0 || (!used && !size)) break;
            consumed += used;
            pts = dts = AV_NOPTS_VALUE;
        } while (consumed < n);
        if (buf) memset(buf, 0xa5, n);
        av_free(buf);
    }
    free(line);
    av_parser_close(parser);
    avcodec_free_context(&codec);
    return 0;
}
